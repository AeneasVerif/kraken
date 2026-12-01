/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Bump.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Spec.Bump
public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Config.Base
import LeanQbe.T.Examples.Kissat.Spec.Heap
import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
import LeanQbe.T.Examples.Kissat.Spec.Bump.Base
import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Bump.BumpAnalyzedHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_rescale_scores_impl
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_rescale_scores
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_variable
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_score_increment
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_reassign_queue_stamps
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_move_to_front
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_sort_bump_queue
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_analyzed
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge, Callee Adapters & Certificate for `Proof.Bump.Cert` (`Proof.Bump.Shim`)

Bridges legacy `FullMem` / `FullM6HdrMem` contracts (`Proof.Bump.Spec`, `Proof.Tiers.Spec`,
`Proof.Heap.Spec`, `Proof.Float64.Spec`) to the small-footprint FrameCalc WP proofs in
`Proofs.Bump.*`, exports `bumpAnalyzed_false_legacy_le` and `bump_cert` (`0` legacy `Wp*` proofs).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Bump.Shim

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Bump
open LeanQbe.T.Examples.Kissat.Proofs.Bump
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure State, Length & `ScratchModifies` Helpers -/

private theorem bv_ofNat_toNat_lt {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem hdr_scalar_toNats {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    (toFullHdr c s).max_vars.toNat = c.max_vars ∧
    (toFullHdr c s).arena_cap.toNat = c.arena_cap ∧
    (toFullHdr c s).scratch_cap.toNat = c.scratch_cap ∧
    (toFullHdr c s).cur_vars.toNat = s.core.cur_vars ∧
    (toFullHdr c s).arena_len.toNat = s.core.arena_len ∧
    (toFullHdr c s).tmp_len.toNat = s.core.tmp_len ∧
    (toFullHdr c s).min_clr_len.toNat = s.core.min_clr_len := by
  have hmv := c.hmaxv; have hac := c.harena; have hsc := c.hscr
  have hc := hl.core_ok
  have h1 := hc.cur_vars_le; have h2 := hc.arena_len_le
  have h3 := hc.tmp_len_le; have h4 := hc.min_clr_len_le
  have hdb : dimacsBound = 2 ^ 28 := rfl
  refine ⟨bv_ofNat_toNat_lt (by omega), bv_ofNat_toNat_lt (by omega),
    bv_ofNat_toNat_lt (by omega), bv_ofNat_toNat_lt (by omega),
    bv_ofNat_toNat_lt (by omega), bv_ofNat_toNat_lt (by omega),
    bv_ofNat_toNat_lt (by omega)⟩

private def scrModTouch (f : ScratchField) : Bool :=
  f ∈ [.scinc, .q_first, .q_last, .q_cur_stamp, .q_search_idx, .q_search_stamp,
       .score, .heap, .pos, .q_prev, .q_next, .q_stamp]

private theorem toFullHdr_eq_of_bumpScratchModifies {c : FullCfg} {mod : List ScratchField}
    {s s' : FullState} (hco : CorePres s s') (hmod : ScratchModifies mod s s')
    (hsub : ∀ f ∈ mod, scrModTouch f = true) :
    ((((((toFullHdr c s).set_scinc s'.scratch.scinc).set_q_first s'.scratch.q_first).set_q_last
      s'.scratch.q_last).set_q_cur_stamp s'.scratch.q_cur_stamp).set_q_search_idx
        s'.scratch.q_search_idx).set_q_search_stamp s'.scratch.q_search_stamp =
      toFullHdr c s' := by
  have hn : ∀ f, scrModTouch f = false → s'.scratch.getField f = s.scratch.getField f := by
    intro f hf
    exact hmod f fun hm => by have := hsub f hm; rw [hf] at this; exact Bool.false_ne_true this
  have h_hl := hn .heap_len rfl; have h_rp := hn .rel_period rfl; have h_rl := hn .rel_limit rfl
  have h_rw := hn .rel_wait rfl; have h_ru := hn .rel_u rfl; have h_rv := hn .rel_v rfl
  have h_rt := hn .rel_trigger rfl; have h_cf := hn .conflicts rfl
  have h_ll := hn .learned_lits rfl
  have h_mr := hn .min_removed rfl; have h_dl := hn .delayed_len rfl; have h_st := hn .stable rfl
  have h_sw := hn .switched rfl; have h_mc := hn .mode_count rfl
  have h_mcl := hn .mode_confl_lim rfl; have h_mtl := hn .mode_tick_lim rfl
  have h_mst := hn .mode_saved_ticks rfl; have h_tk := hn .search_ticks rfl
  have h_ta := hn .target_assigned rfl; have h_ba := hn .best_assigned rfl
  have h_rpl := hn .rephase_limit rfl; have h_rph := hn .rephased rfl
  have h_rdl := hn .reduce_limit rfl; have h_rds := hn .reductions rfl
  have h_t1 := hn .tier1 rfl; have h_t2 := hn .tier2 rfl; have h_rs := hn .restarts rfl
  have h_rsl := hn .restart_limit rfl; have h_efb := hn .ema_fast_biased rfl
  have h_efe := hn .ema_fast_exp rfl; have h_esb := hn .ema_slow_biased rfl
  have h_ese := hn .ema_slow_exp rfl; have h_el := hn .extend_len rfl
  have h_rng := hn .rng_state rfl; have h_chl := hn .chrono_levels rfl
  have h_otfs := hn .otfs_cnt rfl; have h_es := hn .eager_sub_cnt rfl
  have h_pl := hn .probe_limit rfl; have h_prb := hn .probings rfl; have h_ell := hn .elim_limit rfl
  have h_elm := hn .eliminations rfl; have h_elb := hn .elim_bound rfl
  have h_it := hn .iterating rfl; have h_hbr := hn .hbr_cnt rfl; have h_tr := hn .trans_cnt rfl
  have h_viv := hn .viv_cnt rfl; have h_sub := hn .subst_cnt rfl; have h_cng := hn .cong_cnt rfl
  have h_swp := hn .sweep_cnt rfl; have h_bve := hn .bve_cnt rfl; have h_bce := hn .bce_cnt rfl
  have h_bva := hn .bva_cnt rfl; have h_wk := hn .walk_cnt_stat rfl
  have h_fsub := hn .fwd_sub_cnt rfl; have h_fstr := hn .fwd_str_cnt rfl
  have h_asz := hn .ant_sz rfl; have h_rsz := hn .res_sz rfl
  dsimp only [FullScratch.getField] at *
  have hc : s'.core = s.core := hco
  rcases s with ⟨kc, sc⟩; rcases s' with ⟨kc', sc'⟩; cases hc
  simp only [toFullHdr, FullHdr.set_scinc, FullHdr.set_q_first, FullHdr.set_q_last,
    FullHdr.set_q_cur_stamp, FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp, toKissatDimacs]
  congr 1 <;> first
    | rfl
    | exact congrArg (BitVec.ofNat 64) h_hl.symm | exact congrArg (BitVec.ofNat 64) h_dl.symm
    | exact congrArg (BitVec.ofNat 64) h_el.symm
    | exact h_rp.symm | exact h_rl.symm | exact h_rw.symm | exact h_ru.symm | exact h_rv.symm
    | exact h_rt.symm | exact h_cf.symm | exact h_ll.symm | exact h_mr.symm | exact h_st.symm
    | exact h_sw.symm | exact h_mc.symm | exact h_mcl.symm | exact h_mtl.symm | exact h_mst.symm
    | exact h_tk.symm | exact h_ta.symm | exact h_ba.symm | exact h_rpl.symm | exact h_rph.symm
    | exact h_rdl.symm | exact h_rds.symm | exact h_t1.symm | exact h_t2.symm | exact h_rs.symm
    | exact h_rsl.symm | exact h_efb.symm | exact h_efe.symm | exact h_esb.symm | exact h_ese.symm
    | exact h_rng.symm | exact h_chl.symm | exact h_otfs.symm | exact h_es.symm | exact h_pl.symm
    | exact h_prb.symm | exact h_ell.symm | exact h_elm.symm | exact h_elb.symm | exact h_it.symm
    | exact h_hbr.symm | exact h_tr.symm | exact h_viv.symm | exact h_sub.symm | exact h_cng.symm
    | exact h_swp.symm | exact h_bve.symm | exact h_bce.symm | exact h_bva.symm | exact h_wk.symm
    | exact h_fsub.symm | exact h_fstr.symm | exact h_asz.symm | exact h_rsz.symm

private def arrayFieldToScratch? : ArrayField → Option ScratchField
  | .walk_vals => some .walk_vals | .phases => some .phases
  | .phases_target => some .phases_target | .phases_best => some .phases_best
  | .walk_best => some .walk_best | .heap => some .heap | .pos => some .pos
  | .shrink_stk => some .shrink_stk | .q_prev => some .q_prev | .q_next => some .q_next
  | .q_stamp => some .q_stamp | .wsort => some .wsort | .work_stk1 => some .work_stk1
  | .work_stk2 => some .work_stk2 | .tarjan_mark => some .tarjan_mark
  | .tarjan_reach => some .tarjan_reach | .score => some .score | .sim_sig => some .sim_sig
  | .glue_used => some .glue_used | .last_learned => some .last_learned
  | .delayed => some .delayed | .red_refs => some .red_refs
  | .extend_stk => some .extend_stk | .scratch_buf => some .scratch_buf
  | _ => none

private theorem hole_of_scratchModifies {c : FullCfg} {as : List ArrayField}
    {mod : List ScratchField} {s s' : FullState}
    (hco : CorePres s s') (hmod : ScratchModifies mod s s')
    (hdisj : ArrayField.all.all (fun a =>
      a ∈ as || match arrayFieldToScratch? a with | some f => f ∉ mod | none => true) = true) :
    hole c s' as = hole c s as := by
  refine hole_congr fun a ha => ?_
  have ha_mem := ArrayField.mem_all a
  have h1 := List.all_eq_true.mp hdisj a ha_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  have hc : s'.core = s.core := hco
  rcases h1 with ha_in | hf_out
  · exact absurd ha_in ha
  · cases a <;> first
      | (dsimp only [ArrayField.get]; rw [hc])
      | exact hmod _ (by simpa [arrayFieldToScratch?] using hf_out)

private theorem toFullHdr_scratchModifies_scinc {c : FullCfg} {s s' : FullState}
    {mod : List ScratchField} (hco : CorePres s s') (hmod : ScratchModifies mod s s')
    (hsub : ∀ f, f ∈ mod → f = .score ∨ f = .scinc ∨ f = .heap ∨ f = .pos) :
    (toFullHdr c s).set_scinc s'.scratch.scinc = toFullHdr c s' := by
  have heq := toFullHdr_eq_of_bumpScratchModifies (c := c) hco hmod (fun f hm => by
    rcases hsub f hm with rfl | rfl | rfl | rfl <;> rfl)
  have hne := fun f (hf : f ≠ .score ∧ f ≠ .scinc ∧ f ≠ .heap ∧ f ≠ .pos) =>
    hmod f (fun hm => by rcases hsub _ hm with rfl | rfl | rfl | rfl <;> simp at hf)
  have h1 : s'.scratch.q_first = s.scratch.q_first := hne .q_first (by decide)
  have h2 : s'.scratch.q_last = s.scratch.q_last := hne .q_last (by decide)
  have h3 : s'.scratch.q_cur_stamp = s.scratch.q_cur_stamp := hne .q_cur_stamp (by decide)
  have h4 : s'.scratch.q_search_idx = s.scratch.q_search_idx := hne .q_search_idx (by decide)
  have h5 : s'.scratch.q_search_stamp = s.scratch.q_search_stamp := hne .q_search_stamp (by decide)
  rw [h1, h2, h3, h4, h5] at heq
  simpa only [toFullHdr, FullHdr.set_scinc, FullHdr.set_q_first, FullHdr.set_q_last,
    FullHdr.set_q_cur_stamp, FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp] using heq

private theorem toFullHdr_scratchModifies_score_scinc {c : FullCfg} {s s' : FullState}
    (hco : CorePres s s') (hmod : ScratchModifies [.score, .scinc] s s') :
    (toFullHdr c s).set_scinc s'.scratch.scinc = toFullHdr c s' :=
  toFullHdr_scratchModifies_scinc hco hmod
    (fun _ hm => by simp at hm; rcases hm with h | h <;> simp [h])

private theorem toFullHdr_scratchModifies_bv {c : FullCfg} {s s' : FullState}
    (hco : CorePres s s') (hmod : ScratchModifies [.score, .scinc, .heap, .pos] s s') :
    (toFullHdr c s).set_scinc s'.scratch.scinc = toFullHdr c s' :=
  toFullHdr_scratchModifies_scinc hco hmod (fun _ hm => by simp at hm; exact hm)

private theorem toFullHdr_scratchModifies_qren {c : FullCfg} {s s' : FullState}
    (hco : CorePres s s')
    (hmod : ScratchModifies [.q_stamp, .q_cur_stamp, .q_search_stamp] s s') :
    ((toFullHdr c s).set_q_cur_stamp s'.scratch.q_cur_stamp).set_q_search_stamp
      s'.scratch.q_search_stamp = toFullHdr c s' := by
  have heq := toFullHdr_eq_of_bumpScratchModifies (c := c) hco hmod (by simp [scrModTouch])
  have h0 : s'.scratch.scinc = s.scratch.scinc := hmod .scinc (by decide)
  have h1 : s'.scratch.q_first = s.scratch.q_first := hmod .q_first (by decide)
  have h2 : s'.scratch.q_last = s.scratch.q_last := hmod .q_last (by decide)
  have h4 : s'.scratch.q_search_idx = s.scratch.q_search_idx := hmod .q_search_idx (by decide)
  rw [h0, h1, h2, h4] at heq
  simpa only [toFullHdr, FullHdr.set_scinc, FullHdr.set_q_first, FullHdr.set_q_last,
    FullHdr.set_q_cur_stamp, FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp] using heq

private theorem toFullHdr_scratchModifies_mtf {c : FullCfg} {s s' : FullState}
    (hco : CorePres s s') (hmod : ScratchModifies Proof.Bump.Spec.queueFields s s') :
    queueHdrSet (toFullHdr c s) s'.scratch.q_first s'.scratch.q_last s'.scratch.q_cur_stamp
      s'.scratch.q_search_idx s'.scratch.q_search_stamp = toFullHdr c s' := by
  have heq := toFullHdr_eq_of_bumpScratchModifies (c := c) hco hmod
    (by simp [Proof.Bump.Spec.queueFields, scrModTouch])
  have h0 : s'.scratch.scinc = s.scratch.scinc := hmod .scinc (by decide)
  rw [h0] at heq
  simpa only [queueHdrSet, toFullHdr, FullHdr.set_scinc, FullHdr.set_q_first, FullHdr.set_q_last,
    FullHdr.set_q_cur_stamp, FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp] using heq

private theorem lengthsOk_of_corePres {c : FullCfg} {s s' : FullState}
    (hl : s.LengthsOk c) (hco : CorePres s s')
    (harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length) :
    s'.LengthsOk c := by
  have hc : s'.core = s.core := hco
  exact lengthsOk_of_arrays hl harr (by rw [hc]; exact Nat.le_refl _)
    (by rw [hc]; exact hl.core_ok.cur_vars_le) (by rw [hc]; exact hl.core_ok.arena_len_le)
    (by rw [hc]; exact hl.core_ok.wlen_le) (by rw [hc]; exact hl.core_ok.trail_end_le)
    (by rw [hc]; exact hl.core_ok.propagated_le) (by rw [hc]; exact hl.core_ok.tmp_len_le)
    (by rw [hc]; exact hl.core_ok.min_clr_len_le)

/-! ## 2. Leaf & Intra-Bump `.Le` Bridges -/

private theorem scoreOk_of_legacy {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    ScoreOk (toFullHdr c s) s.scratch.score := by
  have ⟨_, _, _, hcv, _, _, _⟩ := hdr_scalar_toNats hl
  have hlt := c.hmaxv; have hdb : dimacsBound = 2 ^ 28 := rfl
  exact
    { cur_vars_le := by rw [hcv, hl.scratch_ok.score_len]; exact hl.core_ok.cur_vars_le
      sc_lt := by rw [hl.scratch_ok.score_len]; omega }

public theorem rescaleSpec_le : Proof.Bump.Spec.rescaleSpec.Le Spec.Bump.rescaleScoresSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, _, hm, hQ⟩
  legacy_open [.score] at hm
  refine ⟨toFullHdr c s, s.scratch.score, hole c s [.score] ⋆ R,
    scoreOk_of_legacy hl, by simpa only [toFullHdr, sep_assoc] using hm,
    fun scinc' sc' m' hsc' hm' => ?_⟩
  let s' := { s with scratch := { s.scratch with scinc := scinc', score := sc' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_corePres hl rfl fun a => by
    cases a <;> first | rfl | exact hsc'
  have hmod : CorePres s s' ∧ ScratchModifies [.score, .scinc] s s' :=
    ⟨rfl, fun f hf => by cases f <;> first | exact absurd (by decide) hf | rfl⟩
  exact hQ () s' m' hl' hmod (by legacy_close [.score] (s := s') at hm')

public theorem bumpScoreIncrement_legacy_le :
    Proof.Bump.Spec.rescaleSpec.Le Spec.Bump.bumpScoreIncrementSpec :=
  rescaleSpec_le

private theorem bumpVarOk_of_legacy {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    BumpVarOk (toFullHdr c s) s.scratch.heap s.scratch.pos s.scratch.score := by
  have ⟨_, _, _, hcv, _, _, _⟩ := hdr_scalar_toNats hl
  have hlt := c.hmaxv; have hle := hl.core_ok.cur_vars_le; have hdb : dimacsBound = 2 ^ 28 := rfl
  exact
    { cur_vars_lt := by rw [hcv]; omega
      hp_len := by rw [hcv, hl.scratch_ok.heap_len_arr]; exact hle
      ps_len := by rw [hcv, hl.scratch_ok.pos_len]; exact hle
      sc_len := by rw [hcv, hl.scratch_ok.score_len]; exact hle
      sc_lt := by rw [hl.scratch_ok.score_len]; omega }

public theorem bumpVarSpec_le : Proof.Bump.Spec.bumpVarSpec.Le Spec.Bump.bumpVariableSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, _, hm, hQ⟩
  legacy_open [.heap, .pos, .score] at hm
  refine ⟨toFullHdr c s, s.scratch.heap, s.scratch.pos, s.scratch.score,
    hole c s [.heap, .pos, .score] ⋆ R, bumpVarOk_of_legacy hl,
    by simpa only [toFullHdr, sep_assoc] using hm, fun scinc' hp' ps' sc' m' hhp' hps' hsc' hm' =>
    ?_⟩
  let s' := { s with scratch := { s.scratch with
    scinc := scinc', heap := hp', pos := ps', score := sc' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_corePres hl rfl fun a => by
    cases a <;> first | rfl | exact hhp' | exact hps' | exact hsc'
  have hmod : CorePres s s' ∧ ScratchModifies [.score, .scinc, .heap, .pos] s s' :=
    ⟨rfl, fun f hf => by cases f <;> first | exact absurd (by decide) hf | rfl⟩
  exact hQ () s' m' hl' hmod (by legacy_close [.heap, .pos, .score] (s := s') at hm')

private theorem queueReassignOk_of_legacy {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    QueueReassignOk (toFullHdr c s) s.scratch.q_next s.scratch.q_stamp := by
  have ⟨_, _, _, hcv, _, _, _⟩ := hdr_scalar_toNats hl
  have hlt := c.hmaxv; have hdb : dimacsBound = 2 ^ 28 := rfl
  exact
    { cur_vars_le_qn := by rw [hcv, hl.scratch_ok.q_next_len]; exact hl.core_ok.cur_vars_le
      cur_vars_le_qs := by rw [hcv, hl.scratch_ok.q_stamp_len]; exact hl.core_ok.cur_vars_le
      qn_lt := by rw [hl.scratch_ok.q_next_len]; omega
      qs_lt := by rw [hl.scratch_ok.q_stamp_len]; omega }

public theorem queueRenumberSpec_le :
    Proof.Bump.Spec.queueRenumberSpec.Le Spec.Bump.reassignQueueStampsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, _, hm, hQ⟩
  legacy_open [.q_next, .q_stamp] at hm
  refine ⟨toFullHdr c s, s.scratch.q_next, s.scratch.q_stamp, hole c s [.q_next, .q_stamp] ⋆ R,
    queueReassignOk_of_legacy hl, by simpa only [toFullHdr, sep_assoc] using hm,
    fun qcs' qss' qs' m' hqs' hm' => ?_⟩
  let s' := { s with scratch := { s.scratch with
    q_stamp := qs', q_cur_stamp := qcs', q_search_stamp := qss' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_corePres hl rfl fun a => by
    cases a <;> first | rfl | exact hqs'
  have hmod : CorePres s s' ∧ ScratchModifies [.q_stamp, .q_cur_stamp, .q_search_stamp] s s' :=
    ⟨rfl, fun f hf => by cases f <;> first | exact absurd (by decide) hf | rfl⟩
  exact hQ () s' m' hl' hmod (by legacy_close [.q_next, .q_stamp] (s := s') at hm')

private theorem moveToFrontOk_of_legacy {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    MoveToFrontOk (toFullHdr c s) s.scratch.q_prev s.scratch.q_next s.scratch.q_stamp
      s.core.vals := by
  have ⟨_, _, _, hcv, _, _, _⟩ := hdr_scalar_toNats hl
  have hlt := c.hmaxv; have hdb : dimacsBound = 2 ^ 28 := rfl
  exact
    { cur_vars_le_qp := by rw [hcv, hl.scratch_ok.q_prev_len]; exact hl.core_ok.cur_vars_le
      cur_vars_le_qn := by rw [hcv, hl.scratch_ok.q_next_len]; exact hl.core_ok.cur_vars_le
      cur_vars_le_qs := by rw [hcv, hl.scratch_ok.q_stamp_len]; exact hl.core_ok.cur_vars_le
      cur_vars2_le_vals := by
        rw [hcv, hl.core_ok.vals_len]; exact Nat.mul_le_mul_left 2 hl.core_ok.cur_vars_le
      qp_lt := by rw [hl.scratch_ok.q_prev_len]; omega
      qn_lt := by rw [hl.scratch_ok.q_next_len]; omega
      qs_lt := by rw [hl.scratch_ok.q_stamp_len]; omega
      vals_lt := by rw [hl.core_ok.vals_len]; omega }

public theorem queueMtfSpec_le : Proof.Bump.Spec.queueMtfSpec.Le Spec.Bump.moveToFrontSpec := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, _, hm, hQ⟩
  legacy_open [.q_prev, .q_next, .q_stamp, .vals] at hm
  refine ⟨toFullHdr c s, s.scratch.q_prev, s.scratch.q_next, s.scratch.q_stamp, s.core.vals,
    hole c s [.q_prev, .q_next, .q_stamp, .vals] ⋆ R, moveToFrontOk_of_legacy hl,
    by simpa only [toFullHdr, sep_assoc] using hm,
    fun qp' qn' qs' qf' ql' qcs' qsi' qss' m' hqp' hqn' hqs' hm' => ?_⟩
  let s' := { s with scratch := { s.scratch with
    q_prev := qp', q_next := qn', q_stamp := qs',
    q_first := qf', q_last := ql', q_cur_stamp := qcs', q_search_idx := qsi',
    q_search_stamp := qss' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_corePres hl rfl fun a => by
    cases a <;> first | rfl | exact hqp' | exact hqn' | exact hqs'
  have hmod : CorePres s s' ∧ ScratchModifies Proof.Bump.Spec.queueFields s s' :=
    ⟨rfl, fun f hf => by cases f <;> first | exact absurd (by decide) hf | rfl⟩
  exact hQ () s' m' hl' hmod (by legacy_close [.q_prev, .q_next, .q_stamp, .vals] (s := s') at hm')

public theorem anaSiftSpec_le : Proof.Bump.Spec.anaSiftSpec.Le Spec.Bump.bumpQueueSiftSpec := by
  rintro ⟨qsPtr, anaPtr, cv, start, n, ⟨⟩⟩ m Q X ⟨⟨qs, ana⟩, R, hpre, hm, hQ⟩
  refine ⟨qs, ana, R, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2⟩, hm, ?_⟩
  intro ana' m' hpost hm'
  exact hQ () ana' m' ⟨hpost.len, hpost.perm, hpost.tail, hpost.cov⟩ hm'

private theorem sortBumpQueuePre_of_legacy {c : FullCfg} {s : FullState} {n : BitVec 64}
    (hl : s.LengthsOk c) (hn : n.toNat ≤ s.core.cur_vars)
    (hcov : ∀ k < n.toNat, (s.scratch.work_stk1[k]?.getD 0#32).toNat < s.core.cur_vars) :
    SortBumpQueuePre (toFullHdr c s) s.scratch.q_stamp s.scratch.work_stk1
      s.core.repr s.scratch.wsort s.scratch.scratch_buf n := by
  have ⟨_, _, hsc, hcv, _, _, _⟩ := hdr_scalar_toNats hl
  have hlt := c.hmaxv; have hsc_lt := c.hscr; have hdb : dimacsBound = 2 ^ 28 := rfl
  exact
    { n_le_cv := by rw [hcv]; exact hn
      cv_le_qs := by rw [hcv, hl.scratch_ok.q_stamp_len]; exact hl.core_ok.cur_vars_le
      n_le_ana := by rw [hl.scratch_ok.work_stk1_len]; have := hl.core_ok.cur_vars_le; omega
      n2_le_rp := by rw [hl.core_ok.repr_len]; have := hl.core_ok.cur_vars_le; omega
      rp_even := by rw [hl.core_ok.repr_len]; exact Nat.mul_mod_right 2 _
      n2_le_ws := by rw [hl.scratch_ok.wsort_len]; have := hl.core_ok.cur_vars_le; omega
      ws_even := by rw [hl.scratch_ok.wsort_len]; exact Nat.mul_mod_right 2 _
      scap_le_sb := by rw [hsc, hl.scratch_ok.scratch_buf_len]; exact Nat.le_refl _
      qs_lt := by rw [hl.scratch_ok.q_stamp_len]; omega
      ana_lt := by rw [hl.scratch_ok.work_stk1_len]; omega
      rp_lt := by rw [hl.core_ok.repr_len]; omega
      ws_lt := by rw [hl.scratch_ok.wsort_len]; omega
      sb_lt := by rw [hl.scratch_ok.scratch_buf_len]; omega
      n_lt32 := by have := hl.core_ok.cur_vars_le; omega
      cov := by rw [hcv]; exact hcov }

public theorem sortAnaQsSpec_le :
    Proof.Bump.Spec.sortAnaQsSpec.Le Spec.Bump.sortBumpQueueSpec := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, ⟨hn, hcov⟩, hm, hQ⟩
  legacy_open [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] at hm
  refine ⟨toFullHdr c s, s.scratch.q_stamp, s.scratch.work_stk1, s.core.repr, s.scratch.wsort,
    s.scratch.scratch_buf, hole c s [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] ⋆ R,
    sortBumpQueuePre_of_legacy hl hn hcov, by simpa only [toFullHdr, sep_assoc] using hm,
    fun ana' rp' ws' sb' m' hpost hm' => ?_⟩
  have ⟨_, _, _, hcv, _, _, _⟩ := hdr_scalar_toNats hl
  let s' : FullState :=
    { core := { s.core with repr := rp' }
      scratch := { s.scratch with work_stk1 := ana', wsort := ws', scratch_buf := sb' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_arrays hl (fun a => by
    cases a <;> first
      | rfl | exact hpost.rp_len | exact hpost.ana_len
      | exact hpost.ws_len | exact hpost.sb_len)
    (Nat.le_refl _) hl.core_ok.cur_vars_le hl.core_ok.arena_len_le hl.core_ok.wlen_le
    hl.core_ok.trail_end_le hl.core_ok.propagated_le hl.core_ok.tmp_len_le
    hl.core_ok.min_clr_len_le
  have hm'' : (FullMem c s' ⋆ R) m' := by
    legacy_close [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] (s := s') at hm'
  exact hQ () s' m' hl' ⟨rfl, hpost.perm, hpost.tail, by rw [← hcv]; exact hpost.cov⟩ hm''

/-! ## 3. Framed Intra-Bump & Leaf Callee Adapters -/

private def LegacyScoreP (hp0 : BitVec 64) (h : FullHdr) (sc : List (BitVec 64))
    (R_rem : Mem 64 → Prop) : Prop :=
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    hp0 = c.hdr ∧ h = toFullHdr c s ∧ s.LengthsOk c ∧ sc = s.scratch.score ∧
    R_rem = (hole c s [.score] ⋆ R)

private def LegacyBumpVarP (hp0 : BitVec 64) (h : FullHdr) (hpArr psArr : List (BitVec 32))
    (sc : List (BitVec 64)) (R_rem : Mem 64 → Prop) : Prop :=
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    hp0 = c.hdr ∧ h = toFullHdr c s ∧ s.LengthsOk c ∧ hpArr = s.scratch.heap ∧
    psArr = s.scratch.pos ∧ sc = s.scratch.score ∧ R_rem = (hole c s [.heap, .pos, .score] ⋆ R)

private def LegacyRenP (hp0 : BitVec 64) (h : FullHdr) (qn qs : List (BitVec 32))
    (R_rem : Mem 64 → Prop) : Prop :=
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    hp0 = c.hdr ∧ h = toFullHdr c s ∧ s.LengthsOk c ∧ qn = s.scratch.q_next ∧
    qs = s.scratch.q_stamp ∧ R_rem = (hole c s [.q_next, .q_stamp] ⋆ R)

private def LegacyMtfP (hp0 : BitVec 64) (h : FullHdr) (qp qn qs : List (BitVec 32))
    (vals : List (BitVec 8)) (R_rem : Mem 64 → Prop) : Prop :=
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    hp0 = c.hdr ∧ h = toFullHdr c s ∧ s.LengthsOk c ∧
    qp = s.scratch.q_prev ∧ qn = s.scratch.q_next ∧ qs = s.scratch.q_stamp ∧
    vals = s.core.vals ∧ R_rem = (hole c s [.q_prev, .q_next, .q_stamp, .vals] ⋆ R)

private def LegacySortP (hp0 : BitVec 64) (h : FullHdr) (qs ana rp ws sb : List (BitVec 32))
    (R_rem : Mem 64 → Prop) : Prop :=
  ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
    hp0 = c.hdr ∧ h = toFullHdr c s ∧ s.LengthsOk c ∧
    qs = s.scratch.q_stamp ∧ ana = s.scratch.work_stk1 ∧ rp = s.core.repr ∧
    ws = s.scratch.wsort ∧ sb = s.scratch.scratch_buf ∧
    R_rem = (hole c s [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] ⋆ R)

private theorem adapt_scoreCall (name : Sym) {Γ : Env}
    (hFn : Γ.Has name Proof.Bump.Spec.rescaleSpec) :
    Γ.Has name (BumpScoreCallSpecWith LegacyScoreP) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, sc, R_rem, _, ⟨c, s, R, rfl, rfl, hl, rfl, rfl⟩, hm, hQ⟩
  refine hFn (c.hdr, ()) m Q X ⟨c, s, (), R, rfl, hl, trivial,
    by legacy_close [.score] (s := s) at hm, fun () s' m' hl' ⟨hco, hmod⟩ hm' => ?_⟩
  legacy_open [.score] at hm'
  rw [← toFullHdr_scratchModifies_score_scinc hco hmod,
    hole_of_scratchModifies hco hmod (by decide)] at hm'
  exact hQ s'.scratch.scinc s'.scratch.score m'
    (hl'.scratch_ok.score_len.trans hl.scratch_ok.score_len.symm)
    (by simpa only [toFullHdr, sep_assoc] using hm')

private theorem legacy_rescale_wp {Γ : Env}
    (hImpl : Γ.Has "kissat_rescale_scores_impl" Proof.Bump.Spec.rescaleSpec) :
    ∀ a m Q X, Proof.Bump.Spec.rescaleSpec a m Q X →
      Func.wp Γ Src.Bump.kissat_rescale_scores_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, _, hm, hQ⟩
  legacy_open [.score] at hm
  refine kissat_rescale_scores_wp_framed Γ LegacyScoreP (adapt_scoreCall _ hImpl)
    (c.hdr, ()) m Q X ⟨toFullHdr c s, s.scratch.score, hole c s [.score] ⋆ R,
      scoreOk_of_legacy hl, ⟨c, s, R, rfl, rfl, hl, rfl, rfl⟩,
      by simpa only [toFullHdr, sep_assoc] using hm, fun scinc' sc' m' hsc' hm' => ?_⟩
  let s' := { s with scratch := { s.scratch with scinc := scinc', score := sc' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_corePres hl rfl fun a => by
    cases a <;> first | rfl | exact hsc'
  exact hQ () s' m' hl'
    ⟨rfl, fun f hf => by cases f <;> first | exact absurd (by decide) hf | rfl⟩
    (by legacy_close [.score] (s := s') at hm')

private theorem legacy_bumpScoreIncrement_wp {Γ : Env}
    (hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec)
    (hResc : Γ.Has "kissat_rescale_scores" Proof.Bump.Spec.rescaleSpec) :
    ∀ a m Q X, Proof.Bump.Spec.rescaleSpec a m Q X →
      Func.wp Γ Src.Bump.kissat_bump_score_increment_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, _, hm, hQ⟩
  legacy_open [.score] at hm
  refine kissat_bump_score_increment_wp_framed Γ LegacyScoreP
    (fun hp0 h sc R_rem v hP => by
      rcases hP with ⟨c0, s0, R0, rfl, rfl, hl0, rfl, rfl⟩
      let s1 := { s0 with scratch := { s0.scratch with scinc := v } }
      exact ⟨c0, s1, R0, rfl, rfl, lengthsOk_of_corePres hl0 rfl (fun a => by cases a <;> rfl),
        rfl, congrArg (· ⋆ R0) (hole_congr fun _ _ => rfl)⟩)
    hMul (adapt_scoreCall _ hResc) (c.hdr, ()) m Q X
    ⟨toFullHdr c s, s.scratch.score, hole c s [.score] ⋆ R,
      scoreOk_of_legacy hl, ⟨c, s, R, rfl, rfl, hl, rfl, rfl⟩,
      by simpa only [toFullHdr, sep_assoc] using hm, fun scinc' sc' m' hsc' hm' => ?_⟩
  let s' := { s with scratch := { s.scratch with scinc := scinc', score := sc' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_corePres hl rfl fun a => by
    cases a <;> first | rfl | exact hsc'
  exact hQ () s' m' hl'
    ⟨rfl, fun f hf => by cases f <;> first | exact absurd (by decide) hf | rfl⟩
    (by legacy_close [.score] (s := s') at hm')

private theorem legacy_bumpVariable_wp {Γ : Env}
    (hAdd : Γ.Has "f64u_add" Spec.Float64.f64uAddSpec)
    (hHeapUp : Γ.Has "kissat_bubble_up" Spec.Heap.bubbleUpSpec)
    (hResc : Γ.Has "kissat_rescale_scores" Proof.Bump.Spec.rescaleSpec) :
    ∀ a m Q X, Proof.Bump.Spec.bumpVarSpec a m Q X →
      Func.wp Γ Src.Bump.kissat_bump_variable_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, _, hm, hQ⟩
  legacy_open [.heap, .pos, .score] at hm
  refine kissat_bump_variable_wp_framed Γ LegacyBumpVarP LegacyScoreP
    (fun {hp0 h0 hpArr0 psArr0 hp2 ps2 sc0 sc1 R0} hP hhp2 hps2 hsc1 => by
      rcases hP with ⟨c0, s0, R1, rfl, rfl, hl0, rfl, rfl, rfl, rfl⟩
      let s1 := { s0 with scratch := { s0.scratch with heap := hp2, pos := ps2, score := sc1 } }
      refine ⟨c0, s1, R1, rfl, rfl,
        lengthsOk_of_corePres hl0 rfl (fun a => by
          cases a <;> first | rfl | exact hhp2 | exact hps2 | exact hsc1),
        rfl, ?_⟩
      have hhole1 := hole_eq_arrSet c0 s1 [.score]
      have hhole3 := hole_eq_arrSet c0 s0 [.heap, .pos, .score]
      have hperm : (ArrayFieldTag.all.filter (· ∉ [ArrayField.score].map ArrayField.toTag)).Perm
          ([.heap, .pos] ++ ArrayFieldTag.all.filter
            (· ∉ [ArrayField.heap, .pos, .score].map ArrayField.toTag)) := by
        decide
      have hset := ArrSet.perm (h := toFullHdr c0 s1) (vs := toArrVals s1) hperm
      rw [ArrSet.append] at hset
      have hvals : ArrSet (toFullHdr c0 s1)
          (ArrayFieldTag.all.filter (· ∉ [ArrayField.heap, .pos, .score].map ArrayField.toTag))
          (toArrVals s1) =
          ArrSet (toFullHdr c0 s0)
          (ArrayFieldTag.all.filter (· ∉ [ArrayField.heap, .pos, .score].map ArrayField.toTag))
          (toArrVals s0) := by
        refine ArrSet.congr_vals fun t ht => ?_
        cases t <;> first | exact absurd ht (by decide) | rfl
      rw [hhole1, hset, hvals, hhole3]
      simp only [ArrSet, List.map, ArrSet.sepL, arrAtom, toArrVals, toFullHdr, sep_emp, sep_assoc]
      rfl)
    hAdd hHeapUp (adapt_scoreCall _ hResc) (c.hdr, v, ()) m Q X
    ⟨toFullHdr c s, s.scratch.heap, s.scratch.pos, s.scratch.score,
      hole c s [.heap, .pos, .score] ⋆ R, bumpVarOk_of_legacy hl,
      ⟨c, s, R, rfl, rfl, hl, rfl, rfl, rfl, rfl⟩, by simpa only [toFullHdr, sep_assoc] using hm,
      fun scinc' hp' ps' sc' m' hhp' hps' hsc' hm' => ?_⟩
  let s' := { s with scratch := { s.scratch with
    scinc := scinc', heap := hp', pos := ps', score := sc' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_corePres hl rfl fun a => by
    cases a <;> first | rfl | exact hhp' | exact hps' | exact hsc'
  exact hQ () s' m' hl'
    ⟨rfl, fun f hf => by cases f <;> first | exact absurd (by decide) hf | rfl⟩
    (by legacy_close [.heap, .pos, .score] (s := s') at hm')

private theorem adapt_reassignQueueStamps {Γ : Env}
    (hRen : Γ.Has "kissat_reassign_queue_stamps" Proof.Bump.Spec.queueRenumberSpec) :
    Γ.Has "kissat_reassign_queue_stamps" (ReassignQueueStampsSpecWith LegacyRenP) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, qn, qs, R_rem, _, ⟨c, s, R, rfl, rfl, hl, rfl, rfl, rfl⟩, hm, hQ⟩
  refine hRen (c.hdr, ()) m Q X ⟨c, s, (), R, rfl, hl, trivial,
    by legacy_close [.q_next, .q_stamp] (s := s) at hm,
    fun () s' m' hl' ⟨hco, hmod⟩ hm' => ?_⟩
  legacy_open [.q_next, .q_stamp] at hm'
  have hqn : s'.scratch.q_next = s.scratch.q_next := hmod .q_next (by decide)
  rw [← toFullHdr_scratchModifies_qren hco hmod,
    hole_of_scratchModifies hco hmod (by decide), hqn] at hm'
  exact hQ s'.scratch.q_cur_stamp s'.scratch.q_search_stamp s'.scratch.q_stamp m'
    (hl'.scratch_ok.q_stamp_len.trans hl.scratch_ok.q_stamp_len.symm)
    (by simpa only [toFullHdr, sep_assoc] using hm')

private theorem legacy_moveToFront_wp {Γ : Env}
    (hRen : Γ.Has "kissat_reassign_queue_stamps" Proof.Bump.Spec.queueRenumberSpec) :
    ∀ a m Q X, Proof.Bump.Spec.queueMtfSpec a m Q X →
      Func.wp Γ Src.Bump.kissat_move_to_front_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hl, _, hm, hQ⟩
  legacy_open [.q_prev, .q_next, .q_stamp, .vals] at hm
  refine kissat_move_to_front_wp_framed Γ LegacyMtfP LegacyRenP
    (fun {hp0 h0 qp0 qn0 qs0 qp4 qn4 qs4 vals0 R0} qf4 ql4 qcs4 qsi4 qss4 hP hqp4 hqn4 hqs4 => by
      rcases hP with ⟨c0, s0, R1, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl⟩
      let s1 := { s0 with scratch := { s0.scratch with
        q_prev := qp4, q_next := qn4, q_stamp := qs4,
        q_first := qf4, q_last := ql4, q_cur_stamp := qcs4,
        q_search_idx := qsi4, q_search_stamp := qss4 } }
      refine ⟨c0, s1, R1, rfl, rfl,
        lengthsOk_of_corePres hl0 rfl (fun a => by
          cases a <;> first | rfl | exact hqp4 | exact hqn4 | exact hqs4),
        rfl, rfl, ?_⟩
      have hhole1 := hole_eq_arrSet c0 s1 [.q_next, .q_stamp]
      have hhole4 := hole_eq_arrSet c0 s0 [.q_prev, .q_next, .q_stamp, .vals]
      have hperm : (ArrayFieldTag.all.filter
          (· ∉ [ArrayField.q_next, .q_stamp].map ArrayField.toTag)).Perm
          ([.q_prev, .values] ++ ArrayFieldTag.all.filter
            (· ∉ [ArrayField.q_prev, .q_next, .q_stamp, .vals].map ArrayField.toTag)) := by
        decide
      have hset := ArrSet.perm (h := toFullHdr c0 s1) (vs := toArrVals s1) hperm
      rw [ArrSet.append] at hset
      have hvals : ArrSet (toFullHdr c0 s1)
          (ArrayFieldTag.all.filter
            (· ∉ [ArrayField.q_prev, .q_next, .q_stamp, .vals].map ArrayField.toTag))
          (toArrVals s1) =
          ArrSet (toFullHdr c0 s0)
          (ArrayFieldTag.all.filter
            (· ∉ [ArrayField.q_prev, .q_next, .q_stamp, .vals].map ArrayField.toTag))
          (toArrVals s0) := by
        refine ArrSet.congr_vals fun t ht => ?_
        cases t <;> first | exact absurd ht (by decide) | rfl
      rw [hhole1, hset, hvals, hhole4]
      simp only [ArrSet, List.map, ArrSet.sepL, arrAtom, toArrVals, toFullHdr, sep_emp, sep_assoc]
      rfl)
    (adapt_reassignQueueStamps hRen) (c.hdr, v, ()) m Q X
    ⟨toFullHdr c s, s.scratch.q_prev, s.scratch.q_next, s.scratch.q_stamp, s.core.vals,
      hole c s [.q_prev, .q_next, .q_stamp, .vals] ⋆ R, moveToFrontOk_of_legacy hl,
      ⟨c, s, R, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl⟩,
      by simpa only [toFullHdr, sep_assoc] using hm,
      fun qp' qn' qs' qf' ql' qcs' qsi' qss' m' hqp' hqn' hqs' hm' => ?_⟩
  let s' := { s with scratch := { s.scratch with
    q_prev := qp', q_next := qn', q_stamp := qs',
    q_first := qf', q_last := ql', q_cur_stamp := qcs', q_search_idx := qsi',
    q_search_stamp := qss' } }
  have hl' : s'.LengthsOk c := lengthsOk_of_corePres hl rfl fun a => by
    cases a <;> first | rfl | exact hqp' | exact hqn' | exact hqs'
  exact hQ () s' m' hl'
    ⟨rfl, fun f hf => by cases f <;> first | exact absurd (by decide) hf | rfl⟩
    (by legacy_close [.q_prev, .q_next, .q_stamp, .vals] (s := s') at hm')

private theorem adapt_bumpQueueSift {Γ : Env}
    (hSift : Γ.Has "kissat_bump_queue_sift" Proof.Bump.Spec.anaSiftSpec) :
    Γ.Has "kissat_bump_queue_sift" Spec.Bump.bumpQueueSiftSpec := by
  rintro ⟨qsPtr, anaPtr, cv, start, n, ⟨⟩⟩ m Q X ⟨qs, ana, R, hpre, hm, hQ⟩
  refine hSift (qsPtr, anaPtr, cv, start, n, ()) m Q X ⟨(qs, ana), R,
    ⟨hpre.cv_le, hpre.start_le, hpre.n_le, hpre.n_lt, hpre.cov⟩, hm, ?_⟩
  intro () ana' m' ⟨hlen, hperm, htail, hcov⟩ hm'
  exact hQ ana' m' ⟨hlen, hperm, htail, hcov⟩ hm'

private theorem toFullHdr_sortAnaQsMask (c : FullCfg) (s : FullState) :
    toFullHdr c (Proof.Bump.Spec.sortAnaQsMask s) = toFullHdr c s := rfl

private theorem hole_sortAnaQsMask {c : FullCfg} {s s' : FullState}
    (hagr : AgreesExcept Proof.Bump.Spec.sortAnaQsMask s s') :
    hole c s' [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] =
      hole c s [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] := by
  refine hole_congr fun a ha => ?_
  dsimp only [AgreesExcept] at hagr
  have hmk : Proof.Bump.Spec.sortAnaQsMask s' = Proof.Bump.Spec.sortAnaQsMask s := hagr
  cases a with
  | q_stamp | work_stk1 | repr | wsort | scratch_buf => exact absurd (by decide) ha
  | vals => exact congrArg (·.core.vals) hmk | lit_mark => exact congrArg (·.core.lit_mark) hmk
  | mrk => exact congrArg (·.core.mrk) hmk | flags => exact congrArg (·.core.flags) hmk
  | lvl => exact congrArg (·.core.lvl) hmk | rsns => exact congrArg (·.core.rsns) hmk
  | trl => exact congrArg (·.core.trl) hmk
  | trail_pos => exact congrArg (·.core.trail_pos) hmk
  | tmp => exact congrArg (·.core.tmp) hmk | min_clr => exact congrArg (·.core.min_clr) hmk
  | frame_trail => exact congrArg (·.core.frame_trail) hmk
  | frame_dec => exact congrArg (·.core.frame_dec) hmk
  | wvec => exact congrArg (·.core.wvec) hmk | min_stk => exact congrArg (·.core.min_stk) hmk
  | arena => exact congrArg (·.core.arena) hmk | wstk => exact congrArg (·.core.wstk) hmk
  | walk_vals => exact congrArg (·.scratch.walk_vals) hmk
  | phases => exact congrArg (·.scratch.phases) hmk
  | phases_target => exact congrArg (·.scratch.phases_target) hmk
  | phases_best => exact congrArg (·.scratch.phases_best) hmk
  | walk_best => exact congrArg (·.scratch.walk_best) hmk
  | heap => exact congrArg (·.scratch.heap) hmk | pos => exact congrArg (·.scratch.pos) hmk
  | shrink_stk => exact congrArg (·.scratch.shrink_stk) hmk
  | q_prev => exact congrArg (·.scratch.q_prev) hmk
  | q_next => exact congrArg (·.scratch.q_next) hmk
  | work_stk2 => exact congrArg (·.scratch.work_stk2) hmk
  | tarjan_mark => exact congrArg (·.scratch.tarjan_mark) hmk
  | tarjan_reach => exact congrArg (·.scratch.tarjan_reach) hmk
  | score => exact congrArg (·.scratch.score) hmk
  | sim_sig => exact congrArg (·.scratch.sim_sig) hmk
  | glue_used => exact congrArg (·.scratch.glue_used) hmk
  | last_learned => exact congrArg (·.scratch.last_learned) hmk
  | delayed => exact congrArg (·.scratch.delayed) hmk
  | red_refs => exact congrArg (·.scratch.red_refs) hmk
  | extend_stk => exact congrArg (·.scratch.extend_stk) hmk

private theorem adapt_sortBumpQueue {Γ : Env}
    (hSort : Γ.Has "kissat_sort_bump_queue" Proof.Bump.Spec.sortAnaQsSpec) :
    Γ.Has "kissat_sort_bump_queue" (SortBumpQueueSpecWith LegacySortP) := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨h, qs, ana, rp, ws, sb, R_rem, hpre,
    ⟨c, s, R, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm, hQ⟩
  have ⟨_, _, _, hcv, _, _, _⟩ := hdr_scalar_toNats hl
  have hlt : n.toNat ≤ s.core.cur_vars := by rw [← hcv]; exact hpre.n_le_cv
  have hcov : ∀ k < n.toNat,
      (s.scratch.work_stk1[k]?.getD 0#32).toNat < s.core.cur_vars := by
    rw [← hcv]; exact hpre.cov
  refine hSort (c.hdr, n, ()) m Q X ⟨c, s, (), R, rfl, hl, ⟨hlt, hcov⟩,
    by legacy_close [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] (s := s) at hm,
    fun () s' m' hl' ⟨hagr, hperm, htail, hcov'⟩ hm' => ?_⟩
  legacy_open [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] at hm'
  have hagr' : Proof.Bump.Spec.sortAnaQsMask s' = Proof.Bump.Spec.sortAnaQsMask s := hagr
  have hhdr : toFullHdr c s' = toFullHdr c s :=
    (toFullHdr_sortAnaQsMask c s').symm.trans
      ((congrArg (toFullHdr c) hagr').trans (toFullHdr_sortAnaQsMask c s))
  have ⟨_, _, _, hcv', _, _, _⟩ := hdr_scalar_toNats hl'
  have hcv_eq : s'.core.cur_vars = s.core.cur_vars := by
    have hbv := congrArg (fun h : FullHdr => h.cur_vars.toNat) hhdr
    rwa [hcv', hcv] at hbv
  have hqs : s'.scratch.q_stamp = s.scratch.q_stamp :=
    congrArg (fun st => st.scratch.q_stamp) hagr'
  rw [hhdr, hqs, hole_sortAnaQsMask hagr] at hm'
  exact hQ s'.scratch.work_stk1 s'.core.repr s'.scratch.wsort s'.scratch.scratch_buf m'
    ⟨hl'.scratch_ok.work_stk1_len.trans hl.scratch_ok.work_stk1_len.symm,
     hl'.core_ok.repr_len.trans hl.core_ok.repr_len.symm,
     hl'.scratch_ok.wsort_len.trans hl.scratch_ok.wsort_len.symm,
     hl'.scratch_ok.scratch_buf_len.trans hl.scratch_ok.scratch_buf_len.symm,
     hperm, htail, by rw [hcv]; exact hcv_eq ▸ hcov'⟩
    (by simpa only [toFullHdr, sep_assoc] using hm')

private theorem adapt_mtf {Γ : Env}
    (hMtf : Γ.Has "kissat_move_to_front" Proof.Bump.Spec.queueMtfSpec) :
    Γ.Has "kissat_move_to_front" (MoveToFrontSpecWith LegacyMtfP) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, qp, qn, qs, vals, R_rem, _,
    ⟨c, s, R, rfl, rfl, hl, rfl, rfl, rfl, rfl, rfl⟩, hm, hQ⟩
  refine hMtf (c.hdr, v, ()) m Q X ⟨c, s, (), R, rfl, hl, trivial,
    by legacy_close [.q_prev, .q_next, .q_stamp, .vals] (s := s) at hm,
    fun () s' m' hl' ⟨hco, hmod⟩ hm' => ?_⟩
  legacy_open [.q_prev, .q_next, .q_stamp, .vals] at hm'
  have hvals : s'.core.vals = s.core.vals := congrArg FullCoreState.vals hco
  rw [← toFullHdr_scratchModifies_mtf hco hmod, hvals,
    hole_of_scratchModifies hco hmod (by decide)] at hm'
  exact hQ s'.scratch.q_prev s'.scratch.q_next s'.scratch.q_stamp s'.scratch.q_first
    s'.scratch.q_last s'.scratch.q_cur_stamp s'.scratch.q_search_idx s'.scratch.q_search_stamp m'
    (hl'.scratch_ok.q_prev_len.trans hl.scratch_ok.q_prev_len.symm)
    (hl'.scratch_ok.q_next_len.trans hl.scratch_ok.q_next_len.symm)
    (hl'.scratch_ok.q_stamp_len.trans hl.scratch_ok.q_stamp_len.symm)
    (by simpa only [toFullHdr, sep_assoc] using hm')

private theorem adapt_bumpVar {Γ : Env}
    (hBv : Γ.Has "kissat_bump_variable" Proof.Bump.Spec.bumpVarSpec) :
    Γ.Has "kissat_bump_variable" (BumpVariableSpecWith LegacyBumpVarP) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, hpArr, psArr, sc, R_rem, _,
    ⟨c, s, R, rfl, rfl, hl, rfl, rfl, rfl, rfl⟩, hm, hQ⟩
  refine hBv (c.hdr, v, ()) m Q X ⟨c, s, (), R, rfl, hl, trivial,
    by legacy_close [.heap, .pos, .score] (s := s) at hm,
    fun () s' m' hl' ⟨hco, hmod⟩ hm' => ?_⟩
  legacy_open [.heap, .pos, .score] at hm'
  rw [← toFullHdr_scratchModifies_bv hco hmod,
    hole_of_scratchModifies hco hmod (by decide)] at hm'
  exact hQ s'.scratch.scinc s'.scratch.heap s'.scratch.pos s'.scratch.score m'
    (hl'.scratch_ok.heap_len_arr.trans hl.scratch_ok.heap_len_arr.symm)
    (hl'.scratch_ok.pos_len.trans hl.scratch_ok.pos_len.symm)
    (hl'.scratch_ok.score_len.trans hl.scratch_ok.score_len.symm)
    (by simpa only [toFullHdr, sep_assoc] using hm')

/-! ## 4. `kissat_bump_analyzed` `ArrSet` Bridge, Tiers/Phase-2 Adapters & Legacy Soundness -/

private def bumpTags : List ArrayFieldTag :=
  [.values, .mark, .flags, .level, .reason, .tmp_lits, .repr, .arena, .heap, .pos,
   .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .score, .scratch_buf]

private theorem bumpTags_nodup : bumpTags.Nodup := by decide

private def bumpExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ bumpTags)

private def toBumpArrs (s : FullState) : BumpArrs where
  values := s.core.vals
  mark := s.core.mrk
  flags := s.core.flags
  level := s.core.lvl
  reason := s.core.rsns
  tmp_lits := s.core.tmp
  repr := s.core.repr
  arena := s.core.arena
  heap := s.scratch.heap
  pos := s.scratch.pos
  q_prev := s.scratch.q_prev
  q_next := s.scratch.q_next
  q_stamp := s.scratch.q_stamp
  wsort := s.scratch.wsort
  work_stk1 := s.scratch.work_stk1
  score := s.scratch.score
  scratch_buf := s.scratch.scratch_buf

private def bumpArrsUpd (s : FullState) (a : BumpArrs) : FullState :=
  { core := { s.core with
      vals := a.values, mrk := a.mark, flags := a.flags, lvl := a.level,
      rsns := a.reason, tmp := a.tmp_lits, repr := a.repr, arena := a.arena }
    scratch := { s.scratch with
      heap := a.heap, pos := a.pos, q_prev := a.q_prev, q_next := a.q_next,
      q_stamp := a.q_stamp, wsort := a.wsort, work_stk1 := a.work_stk1,
      score := a.score, scratch_buf := a.scratch_buf } }

private theorem bumpLengthsOk_of_legacy {c : FullCfg} {s : FullState} (hl : s.LengthsOk c) :
    BumpLengthsOk (toFullHdr c s) (toBumpArrs s) := by
  have ⟨hmv, hac, hsc, hcv, hal, htl, hmcl⟩ := hdr_scalar_toNats hl
  exact
    { max_vars_lt := by rw [hmv]; exact c.hmaxv
      arena_cap_lt := by rw [hac]; exact c.harena
      scratch_cap_lt := by rw [hsc]; exact c.hscr
      cur_vars_le := by rw [hcv, hmv]; exact hl.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hl.core_ok.arena_len_le
      tmp_len_le := by rw [htl, hmv]; exact hl.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmcl, hmv]; exact hl.core_ok.min_clr_len_le
      values_len := by rw [hmv]; exact hl.core_ok.vals_len
      mark_len := by rw [hmv]; exact hl.core_ok.mrk_len
      flags_len := by rw [hmv]; exact hl.core_ok.flags_len
      level_len := by rw [hmv]; exact hl.core_ok.lvl_len
      reason_len := by rw [hmv]; exact hl.core_ok.rsns_len
      tmp_lits_len := by rw [hmv]; exact hl.core_ok.tmp_len_arr
      repr_len := by rw [hmv]; exact hl.core_ok.repr_len
      arena_len_arr := by rw [hac]; exact hl.core_ok.arena_len_arr
      heap_len_arr := by rw [hmv]; exact hl.scratch_ok.heap_len_arr
      pos_len := by rw [hmv]; exact hl.scratch_ok.pos_len
      q_prev_len := by rw [hmv]; exact hl.scratch_ok.q_prev_len
      q_next_len := by rw [hmv]; exact hl.scratch_ok.q_next_len
      q_stamp_len := by rw [hmv]; exact hl.scratch_ok.q_stamp_len
      wsort_len := by rw [hmv]; exact hl.scratch_ok.wsort_len
      work_stk1_len := by rw [hmv]; exact hl.scratch_ok.work_stk1_len
      score_len := by rw [hmv]; exact hl.scratch_ok.score_len
      scratch_buf_len := by rw [hsc]; exact hl.scratch_ok.scratch_buf_len }

private theorem bumpAnalyzedPre_of_legacy {allow_reasons : Bool} {c : FullCfg}
    {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (hl : s.LengthsOk c)
    (hpre : Proof.Bump.Spec.FullBumpPre allow_reasons c s) :
    BumpAnalyzedPre allow_reasons c.hdr (toFullHdr c s) ext (toBumpArrs s) := by
  have ⟨hmv, _, _, hcv, _, _, hmcl⟩ := hdr_scalar_toNats hl
  refine ⟨⟨hcfg, hext⟩, bumpLengthsOk_of_legacy hl, ?_⟩
  cases allow_reasons
  · simp only [Proof.Bump.Spec.FullBumpPre, Bool.false_eq_true, ↓reduceIte] at hpre
    simp only [BumpAnalyzedModePre, Bool.false_eq_true, ↓reduceIte, toBumpArrs, hcv, hmcl]
    exact hpre
  · simp only [Proof.Bump.Spec.FullBumpPre, ↓reduceIte] at hpre
    simp only [BumpAnalyzedModePre, ↓reduceIte, BumpMarksCov, toBumpArrs, hcv, hmv, hmcl]
    exact hpre

private theorem fullM6HdrMem_open_bump {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (BumpMem c.hdr (toFullHdr c s) ext (toBumpArrs s) ⋆
      (ArrSet (toFullHdr c s) bumpExtraTags (toArrVals s) ⋆ c.pad ⋆ R)) m := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s bumpTags bumpTags_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hb : ArrSet (toFullHdr c s) bumpTags (toArrVals s) =
      (array (t := i8) (toFullHdr c s).values s.core.vals ⋆
       array (t := i8) (toFullHdr c s).mark s.core.mrk ⋆
       array (t := i32) (toFullHdr c s).flags s.core.flags ⋆
       array (t := i32) (toFullHdr c s).level s.core.lvl ⋆
       array (t := i32) (toFullHdr c s).reason s.core.rsns ⋆
       array (t := i32) (toFullHdr c s).tmp_lits s.core.tmp ⋆
       array (t := i32) (toFullHdr c s).repr s.core.repr ⋆
       array (t := i32) (toFullHdr c s).arena s.core.arena ⋆
       array (t := i32) (toFullHdr c s).heap s.scratch.heap ⋆
       array (t := i32) (toFullHdr c s).pos s.scratch.pos ⋆
       array (t := i32) (toFullHdr c s).q_prev s.scratch.q_prev ⋆
       array (t := i32) (toFullHdr c s).q_next s.scratch.q_next ⋆
       array (t := i32) (toFullHdr c s).q_stamp s.scratch.q_stamp ⋆
       array (t := i32) (toFullHdr c s).wsort s.scratch.wsort ⋆
       array (t := i32) (toFullHdr c s).work_stk1 s.scratch.work_stk1 ⋆
       array64 (toFullHdr c s).score s.scratch.score ⋆
       array (t := i32) (toFullHdr c s).scratch_buf s.scratch.scratch_buf) := by
    simp only [ArrSet, bumpTags, List.map, ArrSet.sepL, arrAtom, toArrVals, sep_emp, sep_assoc]
  rw [hb] at hm
  simpa only [BumpMem, toBumpArrs, bumpExtraTags, sep_assoc] using hm

private theorem fullM6HdrMem_close_bump {c : FullCfg} {h : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {s_ex : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : (toFullHdr c s_ex).CfgEq h)
    (hm : (BumpMem c.hdr h ext arrs ⋆
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ R)) m) :
    let s := (bumpArrsUpd s_ex arrs).withHdr h
    toFullHdr c s = h ∧ (FullM6HdrMem c ext s ⋆ R) m := by
  let s1 := bumpArrsUpd s_ex arrs
  let s := s1.withHdr h
  have hcfg1 : (toFullHdr c s1).CfgEq h := hcfg
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr hcfg1
  have hb_ex : ArrSet h bumpExtraTags (toArrVals s_ex) =
      ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) :=
    (ArrSet.congr_hdr hcfg).symm
  have hex_eq : ArrSet h bumpExtraTags (toArrVals s) =
      ArrSet h bumpExtraTags (toArrVals s_ex) := by
    rw [show toArrVals s = toArrVals s1 from toArrVals_withHdr s1 h]
    refine ArrSet.congr_vals fun t ht => ?_
    cases t <;> first | exact absurd ht (by decide) | rfl
  rw [← hb_ex, ← hex_eq] at hm
  refine ⟨hhdr, ?_⟩
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s bumpTags bumpTags_nodup]
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub, hhdr]
  have hb : ArrSet h bumpTags (toArrVals s) =
      (array (t := i8) h.values arrs.values ⋆ array (t := i8) h.mark arrs.mark ⋆
       array (t := i32) h.flags arrs.flags ⋆ array (t := i32) h.level arrs.level ⋆
       array (t := i32) h.reason arrs.reason ⋆ array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
       array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.arena arrs.arena ⋆
       array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos ⋆
       array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
       array (t := i32) h.q_stamp arrs.q_stamp ⋆ array (t := i32) h.wsort arrs.wsort ⋆
       array (t := i32) h.work_stk1 arrs.work_stk1 ⋆ array64 h.score arrs.score ⋆
       array (t := i32) h.scratch_buf arrs.scratch_buf) := by
    rw [show toArrVals s = toArrVals s1 from toArrVals_withHdr s1 h]
    dsimp only [ArrSet, bumpTags, List.map, ArrSet.sepL, arrAtom, toArrVals, s1, bumpArrsUpd]
    simp only [sep_emp, sep_assoc]
  rw [hb]
  simpa only [BumpMem, bumpExtraTags, sep_assoc] using hm

private theorem lengthsOk_bumpArrsUpd {c : FullCfg} {h : FullHdr} {arrs : BumpArrs}
    {s_ex : FullState}
    (hl_ex : s_ex.LengthsOk c) (hl_b : BumpLengthsOk h arrs)
    (hfr : BumpHdrFrame (toFullHdr c s_ex) h) :
    ((bumpArrsUpd s_ex arrs).withHdr h).LengthsOk c := by
  have ⟨hmv_ex, hac_ex, hsc_ex, _, _, _, _⟩ := hdr_scalar_toNats hl_ex
  have hmv_h : h.max_vars.toNat = c.max_vars := by
    rw [← hmv_ex]; exact congrArg (fun x => x.max_vars.toNat) hfr.cfg
  have hac_h : h.arena_cap.toNat = c.arena_cap := by
    rw [← hac_ex]; exact congrArg (fun x => x.arena_cap.toNat) hfr.cfg
  have hsc_h : h.scratch_cap.toNat = c.scratch_cap := by
    rw [← hsc_ex]; exact congrArg (fun x => x.scratch_cap.toNat) hfr.cfg
  have hmcl_eq : ((bumpArrsUpd s_ex arrs).withHdr h).core.min_clr_len = h.min_clr_len.toNat := by
    dsimp only [FullState.withHdr, bumpArrsUpd]
    split <;> rename_i heq
    · rw [← heq, bv_ofNat_toNat_lt]; have := hl_ex.core_ok.min_clr_len_le
      have := c.hmaxv; have : dimacsBound = 2 ^ 28 := rfl; omega
    · rfl
  have hmcl_le : ((bumpArrsUpd s_ex arrs).withHdr h).core.min_clr_len ≤ c.max_vars := by
    rw [hmcl_eq, ← hmv_h]; exact hl_b.min_clr_len_le
  have hce := hfr.core
  have hcv_eq : ((bumpArrsUpd s_ex arrs).withHdr h).core.cur_vars = s_ex.core.cur_vars := by
    have h0 := congrArg BumpCoreHdrExceptMcl.cur_vars hce
    dsimp only [bumpCoreHdrExceptMcl, toFullHdr] at h0
    dsimp only [FullState.withHdr, bumpArrsUpd]; rw [← h0]; simp only [↓reduceIte]
  have hal_eq : ((bumpArrsUpd s_ex arrs).withHdr h).core.arena_len = s_ex.core.arena_len := by
    have h0 := congrArg BumpCoreHdrExceptMcl.arena_len hce
    dsimp only [bumpCoreHdrExceptMcl, toFullHdr] at h0
    dsimp only [FullState.withHdr, bumpArrsUpd]; rw [← h0]; simp only [↓reduceIte]
  have hwl_eq : ((bumpArrsUpd s_ex arrs).withHdr h).core.wlen = s_ex.core.wlen := by
    have h0 := congrArg BumpCoreHdrExceptMcl.wlen hce
    dsimp only [bumpCoreHdrExceptMcl, toFullHdr] at h0
    dsimp only [FullState.withHdr, bumpArrsUpd]; rw [← h0]; simp only [↓reduceIte]
  have hte_eq : ((bumpArrsUpd s_ex arrs).withHdr h).core.trail_end = s_ex.core.trail_end := by
    have h0 := congrArg BumpCoreHdrExceptMcl.trail_end hce
    dsimp only [bumpCoreHdrExceptMcl, toFullHdr] at h0
    dsimp only [FullState.withHdr, bumpArrsUpd]; rw [← h0]; simp only [↓reduceIte]
  have hpr_eq : ((bumpArrsUpd s_ex arrs).withHdr h).core.propagated = s_ex.core.propagated := by
    have h0 := congrArg BumpCoreHdrExceptMcl.propagated hce
    dsimp only [bumpCoreHdrExceptMcl, toFullHdr] at h0
    dsimp only [FullState.withHdr, bumpArrsUpd]; rw [← h0]; simp only [↓reduceIte]
  have htl_eq : ((bumpArrsUpd s_ex arrs).withHdr h).core.tmp_len = s_ex.core.tmp_len := by
    have h0 := congrArg BumpCoreHdrExceptMcl.tmp_len hce
    dsimp only [bumpCoreHdrExceptMcl, toFullHdr] at h0
    dsimp only [FullState.withHdr, bumpArrsUpd]; rw [← h0]; simp only [↓reduceIte]
  refine lengthsOk_of_arrays hl_ex (fun a => ?_)
    (by rw [hcv_eq]; exact Nat.le_refl _) (by rw [hcv_eq]; exact hl_ex.core_ok.cur_vars_le)
    (by rw [hal_eq]; exact hl_ex.core_ok.arena_len_le) (by rw [hwl_eq]; exact hl_ex.core_ok.wlen_le)
    (by rw [hte_eq, hcv_eq]; exact hl_ex.core_ok.trail_end_le)
    (by rw [hpr_eq, hte_eq]; exact hl_ex.core_ok.propagated_le)
    (by rw [htl_eq]; exact hl_ex.core_ok.tmp_len_le) hmcl_le
  cases a with
  | vals =>
    exact hl_b.values_len.trans (congrArg (2 * ·) hmv_h) |>.trans hl_ex.core_ok.vals_len.symm
  | mrk => exact hl_b.mark_len.trans hmv_h |>.trans hl_ex.core_ok.mrk_len.symm
  | flags => exact hl_b.flags_len.trans hmv_h |>.trans hl_ex.core_ok.flags_len.symm
  | lvl => exact hl_b.level_len.trans hmv_h |>.trans hl_ex.core_ok.lvl_len.symm
  | rsns => exact hl_b.reason_len.trans hmv_h |>.trans hl_ex.core_ok.rsns_len.symm
  | tmp => exact hl_b.tmp_lits_len.trans hmv_h |>.trans hl_ex.core_ok.tmp_len_arr.symm
  | repr => exact hl_b.repr_len.trans (congrArg (2 * ·) hmv_h) |>.trans hl_ex.core_ok.repr_len.symm
  | arena => exact hl_b.arena_len_arr.trans hac_h |>.trans hl_ex.core_ok.arena_len_arr.symm
  | heap => exact hl_b.heap_len_arr.trans hmv_h |>.trans hl_ex.scratch_ok.heap_len_arr.symm
  | pos => exact hl_b.pos_len.trans hmv_h |>.trans hl_ex.scratch_ok.pos_len.symm
  | q_prev => exact hl_b.q_prev_len.trans hmv_h |>.trans hl_ex.scratch_ok.q_prev_len.symm
  | q_next => exact hl_b.q_next_len.trans hmv_h |>.trans hl_ex.scratch_ok.q_next_len.symm
  | q_stamp => exact hl_b.q_stamp_len.trans hmv_h |>.trans hl_ex.scratch_ok.q_stamp_len.symm
  | wsort =>
    exact hl_b.wsort_len.trans (congrArg (2 * ·) hmv_h) |>.trans hl_ex.scratch_ok.wsort_len.symm
  | work_stk1 =>
    exact hl_b.work_stk1_len.trans (congrArg (2 * ·) hmv_h)
      |>.trans hl_ex.scratch_ok.work_stk1_len.symm
  | score => exact hl_b.score_len.trans hmv_h |>.trans hl_ex.scratch_ok.score_len.symm
  | scratch_buf =>
    exact hl_b.scratch_buf_len.trans hsc_h |>.trans hl_ex.scratch_ok.scratch_buf_len.symm
  | _ => rfl

private theorem eq_ite_of_bv {n m a : Nat} {x : BitVec 64} (h : x = BitVec.ofNat 64 m)
    (heq : m = n) : (if BitVec.ofNat 64 m = x then m else a) = n := by
  simp only [h, ↓reduceIte]; exact heq

private theorem agreesExcept_core_of_withHdr {c : FullCfg} {k0 kx : FullCoreState}
    {scx : FullScratch} {h' : FullHdr}
    {vals' mrk' : List (BitVec 8)} {flags' lvl' rsns' tmp' repr' arena' : List (BitVec 32)}
    (hmask_ex : AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask k0 kx)
    (hce : bumpCoreHdrExceptMcl h' =
      bumpCoreHdrExceptMcl (toFullHdr c { core := kx, scratch := scx }))
    (hv : vals' = k0.vals) (hfl : flags' = k0.flags) (hlv : lvl' = k0.lvl)
    (hrs : rsns' = k0.rsns) (htp : tmp' = k0.tmp) (har : arena' = k0.arena) :
    AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask k0
      (({ core := { kx with
          vals := vals', mrk := mrk', flags := flags', lvl := lvl',
          rsns := rsns', tmp := tmp', repr := repr', arena := arena' }
          scratch := scx } : FullState).withHdr h').core := by
  have hex := hmask_ex
  cases k0; cases kx
  simp only [AgreesExcept, Proof.Bump.Spec.bumpAnalyzedCoreMask, FullCoreState.mk.injEq]
    at hex ⊢
  simp only [FullState.withHdr]
  have ⟨h_dc, h_dv, h_cv, h_un, h_al, h_wl, h_wu, h_ag, h_fr, h_ni, h_nr, h_nb, h_uf, h_pb,
    h_te, h_pr, h_cl, h_fl, h_cr, h_ct, h_cl0, h_cl1, h_tc, h_tl, _, h_mcf, h_oom, h_dm, h_inc,
    _, h_lm, _, _, _, _, h_tr, h_tp, _, h_mc, h_ft, h_fd, h_wv, _, h_ms, _, h_ws⟩ := hex
  refine ⟨(congrArg BumpCoreHdrExceptMcl.d_cur hce).trans h_dc,
    (congrArg BumpCoreHdrExceptMcl.d_val hce).trans h_dv, ?_,
    (congrArg BumpCoreHdrExceptMcl.unassigned hce).trans h_un, ?_, ?_,
    (congrArg BumpCoreHdrExceptMcl.wusable hce).trans h_wu,
    (congrArg BumpCoreHdrExceptMcl.arena_garbage hce).trans h_ag,
    (congrArg BumpCoreHdrExceptMcl.first_reducible hce).trans h_fr,
    (congrArg BumpCoreHdrExceptMcl.num_irred hce).trans h_ni,
    (congrArg BumpCoreHdrExceptMcl.num_redundant hce).trans h_nr,
    (congrArg BumpCoreHdrExceptMcl.num_binary hce).trans h_nb,
    (congrArg BumpCoreHdrExceptMcl.unflushed hce).trans h_uf,
    (congrArg BumpCoreHdrExceptMcl.probing hce).trans h_pb, ?_, ?_, ?_,
    (congrArg BumpCoreHdrExceptMcl.fuel hce).trans h_fl,
    (congrArg BumpCoreHdrExceptMcl.confl_ref hce).trans h_cr,
    (congrArg BumpCoreHdrExceptMcl.confl_type hce).trans h_ct,
    (congrArg BumpCoreHdrExceptMcl.confl_lit0 hce).trans h_cl0,
    (congrArg BumpCoreHdrExceptMcl.confl_lit1 hce).trans h_cl1, ?_, ?_, trivial,
    (congrArg BumpCoreHdrExceptMcl.min_clr_full hce).trans h_mcf,
    (congrArg BumpCoreHdrExceptMcl.oom hce).trans h_oom,
    (congrArg BumpCoreHdrExceptMcl.dense_mode hce).trans h_dm,
    (congrArg BumpCoreHdrExceptMcl.inconsistent hce).trans h_inc,
    hv, h_lm, trivial, hfl, hlv, hrs, h_tr, h_tp, htp, h_mc, h_ft, h_fd, h_wv, trivial,
    h_ms, har, h_ws⟩
  · exact eq_ite_of_bv (congrArg BumpCoreHdrExceptMcl.cur_vars hce) h_cv
  · exact eq_ite_of_bv (congrArg BumpCoreHdrExceptMcl.arena_len hce) h_al
  · exact eq_ite_of_bv (congrArg BumpCoreHdrExceptMcl.wlen hce) h_wl
  · exact eq_ite_of_bv (congrArg BumpCoreHdrExceptMcl.trail_end hce) h_te
  · exact eq_ite_of_bv (congrArg BumpCoreHdrExceptMcl.propagated hce) h_pr
  · exact eq_ite_of_bv (congrArg BumpCoreHdrExceptMcl.cur_level hce) h_cl
  · exact eq_ite_of_bv (congrArg BumpCoreHdrExceptMcl.tmp_cnt hce) h_tc
  · exact eq_ite_of_bv (congrArg BumpCoreHdrExceptMcl.tmp_len hce) h_tl

private def BumpPhase1P (c : FullCfg) (s0 : FullState) (Rorig : Mem 64 → Prop)
    (hp : BitVec 64) (h : FullHdr) (arrs : BumpArrs) (R1 : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧
  ∃ s_ex : FullState,
    s_ex.LengthsOk c ∧
    toFullHdr c s_ex = h ∧
    toBumpArrs s_ex = arrs ∧
    AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask s0.core s_ex.core ∧
    ScratchModifies.extPres s0 s_ex ∧
    s_ex.scratch.work_stk2 = s0.scratch.work_stk2 ∧
    R1 = (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig)

private def BumpPhase2P (c : FullCfg) (s0 : FullState) (Rorig : Mem 64 → Prop)
    (hp0 : BitVec 64) (h : FullHdr) (R1 : Mem 64 → Prop) : Prop :=
  hp0 = c.hdr ∧
  ∃ s_ex : FullState,
    BumpHdrFrame (toFullHdr c s_ex) h ∧
    s_ex.LengthsOk c ∧
    AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask s0.core s_ex.core ∧
    ScratchModifies.extPres s0 s_ex ∧
    s_ex.scratch.work_stk2 = s0.scratch.work_stk2 ∧
    h.min_clr_len.toNat ≤ c.max_vars ∧
    R1 = (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig)

private theorem adapt_tiersW2a {Γ : Env} {extra rs} (name : Sym) (c : FullCfg) (s0 : FullState)
    (Rorig : Mem 64 → Prop) (hcfg : FullM6HdrCfgOk c)
    (hTier : Γ.Has name (m6HdrW2aSpec extra rs)) :
    Γ.Has name (BumpTiersCallSpecW Proof.Spec.M6ExtW2bPres extra rs (BumpPhase1P c s0 Rorig)) := by
  rintro ⟨hp, args⟩ m Q X ⟨h, ext, arrs, R1, hm6, _, ⟨rfl, s_ex, hl_ex, rfl, rfl, hcore, hext,
    hws2, rfl⟩, hm, hQ⟩
  obtain ⟨_, hm_orig⟩ := fullM6HdrMem_close_bump (c := c) (s_ex := s_ex) (FullHdr.CfgEq.refl _) hm
  have hm_orig' : (FullM6HdrMem c ext s_ex ⋆ Rorig) m := by
    have : (bumpArrsUpd s_ex (toBumpArrs s_ex)).withHdr (toFullHdr c s_ex) = s_ex := by
      have : bumpArrsUpd s_ex (toBumpArrs s_ex) = s_ex := by
        rcases s_ex with ⟨kc, sc⟩; cases kc; cases sc; rfl
      rw [this, withHdr_toFullHdr]
    rwa [this] at hm_orig
  refine hTier (c.hdr, args) m Q X
    (m6HdrW2aSpec_of rfl hcfg (M6HdrExtOk.of_len hm6.len) hl_ex hm_orig' ?_)
  intro r ext' s' m' hco' hl' hpres' hext' himpl hm'
  have hm'_b := fullM6HdrMem_open_bump hm'
  have hfr : BumpHdrFrame (toFullHdr c s_ex) (toFullHdr c s') :=
    { cfg := cfgEq_toFullHdr c s_ex s'
      core := by
        have hc : s'.core = s_ex.core := hco'
        rcases s_ex with ⟨k1, _⟩; rcases s' with ⟨k2, _⟩; cases hc; rfl
      extend_len := by simp only [toFullHdr, hpres'.extPres.2] }
  have hstep : BumpTiersStepW Proof.Spec.M6ExtW2bPres c.hdr (BumpPhase1P c s0 Rorig)
      (toFullHdr c s_ex) ext (toBumpArrs s_ex)
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig)
      (toFullHdr c s') ext' (toBumpArrs s')
      (ArrSet (toFullHdr c s') bumpExtraTags (toArrVals s') ⋆ c.pad ⋆ Rorig) :=
    { hdr := hfr
      mcl := by simp only [toFullHdr]; congr 1; exact congrArg FullCoreState.min_clr_len hco'
      m6 := ⟨hcfg, hext'.len⟩
      ext_w2a := fun hi => let x := himpl ⟨hi.1, hi.2⟩; ⟨⟨x.1.1, x.1.2⟩, x.2⟩
      lengths := bumpLengthsOk_of_legacy hl'
      values_eq := congrArg FullCoreState.vals hco'
      mark_eq := congrArg FullCoreState.mrk hco'
      flags_eq := congrArg FullCoreState.flags hco'
      level_eq := congrArg FullCoreState.lvl hco'
      reason_eq := congrArg FullCoreState.rsns hco'
      tmp_lits_eq := congrArg FullCoreState.tmp hco'
      arena_eq := congrArg FullCoreState.arena hco'
      work_stk1_eq := hpres'.ws1
      ok := ⟨rfl, s', hl', rfl, rfl, hco' ▸ hcore,
        ⟨hpres'.extPres.1.trans hext.1, hpres'.extPres.2.trans hext.2⟩,
        hpres'.ws2.trans hws2, rfl⟩ }
  exact hQ r (toFullHdr c s') ext' (toBumpArrs s') _ m' hstep hm'_b

private theorem adapt_drAllow {Γ : Env} (c : FullCfg) (s0 : FullState) (Rorig : Mem 64 → Prop)
    (hcfg : FullM6HdrCfgOk c) (hDr : Γ.Has "kissat_decision_rate_allow" m6HdrDrAllowSpec) :
    Γ.Has "kissat_decision_rate_allow"
      (BumpTiersCallSpecW Proof.Spec.M6ExtW2bPres [] [.bool] (BumpPhase1P c s0 Rorig)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, arrs, R1, hm6, _, ⟨rfl, s_ex, hl_ex, rfl, rfl, hcore, hext,
    hws2, rfl⟩, hm, hQ⟩
  obtain ⟨_, hm_orig⟩ := fullM6HdrMem_close_bump (c := c) (s_ex := s_ex) (FullHdr.CfgEq.refl _) hm
  have hm_orig' : (FullM6HdrMem c ext s_ex ⋆ Rorig) m := by
    have : bumpArrsUpd s_ex (toBumpArrs s_ex) = s_ex := by
      rcases s_ex with ⟨kc, sc⟩; cases kc; cases sc; rfl
    rwa [this, withHdr_toFullHdr] at hm_orig
  refine hDr (c.hdr, ()) m Q X
    (m6HdrDrAllowSpec_of hcfg (M6HdrExtOk.of_len hm6.len) hl_ex hm_orig' ?_)
  intro r ext' m' hi' heq hm'
  have hm'_b := fullM6HdrMem_open_bump hm'
  have hstep : BumpTiersStepW Proof.Spec.M6ExtW2bPres c.hdr (BumpPhase1P c s0 Rorig)
      (toFullHdr c s_ex) ext (toBumpArrs s_ex)
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig)
      (toFullHdr c s_ex) ext' (toBumpArrs s_ex)
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) :=
    { hdr := BumpHdrFrame.refl _
      mcl := rfl
      m6 := ⟨hcfg, hi'.1⟩
      ext_w2a := fun hi => ⟨heq ⟨hi.1, hi.2⟩ ▸ hi,
        heq ⟨hi.1, hi.2⟩ ▸ Proof.Spec.M6ExtW2bPres.refl ext⟩
      lengths := bumpLengthsOk_of_legacy hl_ex
      values_eq := rfl, mark_eq := rfl, flags_eq := rfl, level_eq := rfl, reason_eq := rfl,
      tmp_lits_eq := rfl, arena_eq := rfl, work_stk1_eq := rfl
      ok := ⟨rfl, s_ex, hl_ex, rfl, rfl, hcore, hext, hws2, rfl⟩ }
  exact hQ (r, ()) (toFullHdr c s_ex) ext' (toBumpArrs s_ex) _ m' hstep hm'_b

private theorem bump_carve_sub {c : FullCfg} {h0 : FullHdr} {ext0 : List (BitVec 64)}
    {s_cur s_ex : FullState} {Rorig : Mem 64 → Prop}
    (sub : List ArrayField) (tags : List ArrayFieldTag)
    (hperm : (tags ++ bumpExtraTags).Perm (ArrayFieldTag.all.filter (· ∉ sub.map ArrayField.toTag)))
    (harr_eq : ∀ t ∈ bumpExtraTags, (toArrVals s_cur) t = (toArrVals s_ex) t)
    (hcfg_eq : (toFullHdr c s_ex).CfgEq h0) (hhdr : toFullHdr c s_cur = h0) :
    (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆
      (ArrSet h0 tags (toArrVals s_cur) ⋆
        (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig))) =
    (hole c s_cur sub ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig)) := by
  have h1 : ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) =
      ArrSet h0 bumpExtraTags (toArrVals s_cur) := by
    rw [ArrSet.congr_hdr hcfg_eq]; exact (ArrSet.congr_vals harr_eq).symm
  have h2 : (ArrSet h0 tags (toArrVals s_cur) ⋆
      (ArrSet h0 bumpExtraTags (toArrVals s_cur) ⋆ c.pad ⋆ Rorig)) =
      (hole c s_cur sub ⋆ Rorig) := by
    simp only [← sep_assoc]
    rw [← ArrSet.append, ArrSet.perm hperm, ← hhdr, ← hole_eq_arrSet]
  rw [h1, h2]
  funext m; exact propext ⟨sep_swap_l, sep_swap_l⟩

private theorem arrSet_bumpSortRem_eq {c : FullCfg} {h0 : FullHdr} {ext0 : List (BitVec 64)}
    {arrs0 : BumpArrs} {s_ex : FullState} {Rorig : Mem 64 → Prop}
    (s_cur : FullState) (hs_cur : s_cur = (bumpArrsUpd s_ex arrs0).withHdr h0)
    (hcfg : (toFullHdr c s_ex).CfgEq h0) :
    BumpSortRem c.hdr h0 ext0 arrs0
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) =
    (hole c s_cur [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf] ⋆
      (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig)) := by
  have hhdr : toFullHdr c s_cur = h0 := hs_cur ▸ toFullHdr_withHdr hcfg
  have h1 : BumpSortRem c.hdr h0 ext0 arrs0
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) =
      (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆
        (ArrSet h0 [.values, .mark, .flags, .level, .reason, .tmp_lits, .arena, .heap, .pos,
            .q_prev, .q_next, .score] (toArrVals s_cur) ⋆
          (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig))) := by
    rw [hs_cur, toArrVals_withHdr]
    conv => lhs; dsimp only [BumpSortRem]
    conv =>
      rhs; rhs; lhs; dsimp only [ArrSet, List.map, ArrSet.sepL, arrAtom, toArrVals, bumpArrsUpd]
    simp only [m6ExtMem, m6ExtAddr, emp_sep, sep_assoc]; rfl
  rw [h1]
  exact bump_carve_sub [.q_stamp, .work_stk1, .repr, .wsort, .scratch_buf]
    [.values, .mark, .flags, .level, .reason, .tmp_lits, .arena, .heap, .pos,
      .q_prev, .q_next, .score] (by decide)
    (fun t ht => by
      rw [hs_cur, toArrVals_withHdr]; cases t <;> first | exact absurd ht (by decide) | rfl)
    hcfg hhdr

private theorem arrSet_bumpMtfRem_eq {c : FullCfg} {h0 : FullHdr} {ext0 : List (BitVec 64)}
    {arrs0 : BumpArrs} {s_ex : FullState} {Rorig : Mem 64 → Prop}
    (s_cur : FullState) (hs_cur : s_cur = (bumpArrsUpd s_ex arrs0).withHdr h0)
    (hcfg : (toFullHdr c s_ex).CfgEq h0) :
    BumpMtfRem c.hdr h0 ext0 arrs0
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) =
    (hole c s_cur [.q_prev, .q_next, .q_stamp, .vals] ⋆
      (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig)) := by
  have hhdr : toFullHdr c s_cur = h0 := hs_cur ▸ toFullHdr_withHdr hcfg
  have h1 : BumpMtfRem c.hdr h0 ext0 arrs0
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) =
      (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆
        (ArrSet h0 [.mark, .flags, .level, .reason, .tmp_lits, .repr, .arena, .heap, .pos,
            .wsort, .work_stk1, .score, .scratch_buf] (toArrVals s_cur) ⋆
          (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig))) := by
    rw [hs_cur, toArrVals_withHdr]
    conv => lhs; dsimp only [BumpMtfRem]
    conv =>
      rhs; rhs; lhs; dsimp only [ArrSet, List.map, ArrSet.sepL, arrAtom, toArrVals, bumpArrsUpd]
    simp only [m6ExtMem, m6ExtAddr, emp_sep, sep_assoc]; rfl
  rw [h1]
  exact bump_carve_sub [.q_prev, .q_next, .q_stamp, .vals]
    [.mark, .flags, .level, .reason, .tmp_lits, .repr, .arena, .heap, .pos,
      .wsort, .work_stk1, .score, .scratch_buf] (by decide)
    (fun t ht => by
      rw [hs_cur, toArrVals_withHdr]; cases t <;> first | exact absurd ht (by decide) | rfl)
    hcfg hhdr

private theorem arrSet_bumpBvRem_eq {c : FullCfg} {h0 : FullHdr} {ext0 : List (BitVec 64)}
    {arrs0 : BumpArrs} {s_ex : FullState} {Rorig : Mem 64 → Prop}
    (s_cur : FullState) (hs_cur : s_cur = (bumpArrsUpd s_ex arrs0).withHdr h0)
    (hcfg : (toFullHdr c s_ex).CfgEq h0) :
    BumpBvRem c.hdr h0 ext0 arrs0
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) =
    (hole c s_cur [.heap, .pos, .score] ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig)) := by
  have hhdr : toFullHdr c s_cur = h0 := hs_cur ▸ toFullHdr_withHdr hcfg
  have h1 : BumpBvRem c.hdr h0 ext0 arrs0
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) =
      (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆
        (ArrSet h0 [.values, .mark, .flags, .level, .reason, .tmp_lits, .repr, .arena,
            .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .scratch_buf] (toArrVals s_cur) ⋆
          (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig))) := by
    rw [hs_cur, toArrVals_withHdr]
    conv => lhs; dsimp only [BumpBvRem]
    conv =>
      rhs; rhs; lhs; dsimp only [ArrSet, List.map, ArrSet.sepL, arrAtom, toArrVals, bumpArrsUpd]
    simp only [m6ExtMem, m6ExtAddr, emp_sep, sep_assoc]; rfl
  rw [h1]
  exact bump_carve_sub [.heap, .pos, .score]
    [.values, .mark, .flags, .level, .reason, .tmp_lits, .repr, .arena,
      .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .scratch_buf] (by decide)
    (fun t ht => by
      rw [hs_cur, toArrVals_withHdr]; cases t <;> first | exact absurd ht (by decide) | rfl)
    hcfg hhdr

private theorem arrSet_bumpDecayRem_eq {c : FullCfg} {h0 : FullHdr} {ext0 : List (BitVec 64)}
    {arrs0 : BumpArrs} {s_ex : FullState} {Rorig : Mem 64 → Prop}
    (s_cur : FullState) (hs_cur : s_cur = (bumpArrsUpd s_ex arrs0).withHdr h0)
    (hcfg : (toFullHdr c s_ex).CfgEq h0) :
    BumpDecayRem c.hdr h0 ext0 arrs0
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) =
    (hole c s_cur [.score] ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig)) := by
  have hhdr : toFullHdr c s_cur = h0 := hs_cur ▸ toFullHdr_withHdr hcfg
  have h1 : BumpDecayRem c.hdr h0 ext0 arrs0
      (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig) =
      (m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆
        (ArrSet h0 [.values, .mark, .flags, .level, .reason, .tmp_lits, .repr, .arena, .heap,
            .pos, .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .scratch_buf]
            (toArrVals s_cur) ⋆
          (ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) ⋆ c.pad ⋆ Rorig))) := by
    rw [hs_cur, toArrVals_withHdr]
    conv => lhs; dsimp only [BumpDecayRem]
    conv =>
      rhs; rhs; lhs; dsimp only [ArrSet, List.map, ArrSet.sepL, arrAtom, toArrVals, bumpArrsUpd]
    simp only [m6ExtMem, m6ExtAddr, emp_sep, sep_assoc]; rfl
  rw [h1]
  exact bump_carve_sub [.score]
    [.values, .mark, .flags, .level, .reason, .tmp_lits, .repr, .arena, .heap, .pos, .q_prev,
      .q_next, .q_stamp, .wsort, .work_stk1, .scratch_buf] (by decide)
    (fun t ht => by
      rw [hs_cur, toArrVals_withHdr]; cases t <;> first | exact absurd ht (by decide) | rfl)
    hcfg hhdr

private theorem bumpAnalyzed_post_of_canon {allow_reasons : Bool} {c : FullCfg}
    {ext0 ext' : List (BitVec 64)} {s0 s_ex1 : FullState} {h' : FullHdr} {arrs' : BumpArrs}
    {Rorig : Mem 64 → Prop} {m' : Mem 64}
    (hl0 : s0.LengthsOk c) (hl_ex1 : s_ex1.LengthsOk c)
    (hcore1 : AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask s0.core s_ex1.core)
    (hext1 : ScratchModifies.extPres s0 s_ex1)
    (hws2_1 : s_ex1.scratch.work_stk2 = s0.scratch.work_stk2)
    (hfr : BumpHdrFrame (toFullHdr c s_ex1) h')
    (hpost : BumpAnalyzedPostW Proof.Spec.M6ExtW2bPres allow_reasons c.hdr (toFullHdr c s0) h'
      ext0 ext' (toBumpArrs s0) arrs')
    (hm' : (BumpMem c.hdr h' ext' arrs' ⋆
      (ArrSet (toFullHdr c s_ex1) bumpExtraTags (toArrVals s_ex1) ⋆ c.pad ⋆ Rorig)) m') :
    let s' := (bumpArrsUpd s_ex1 arrs').withHdr h'
    M6HdrExtOk ext' ∧ ExtFrame.w2aOnly.rel ext0 ext' ∧ s'.LengthsOk c ∧
      (AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask s0.core s'.core ∧
       (FullAnaMarksCov c s0 → FullAnaMarksCov c s') ∧
       (allow_reasons = false →
         s'.core.mrk = s0.core.mrk ∧ s'.core.min_clr_len = s0.core.min_clr_len ∧ ext' = ext0) ∧
       (allow_reasons = false →
         ∀ k < s'.core.min_clr_len,
           (s'.scratch.work_stk1[k]?.getD 0#32).toNat < s0.core.cur_vars) ∧
       ScratchModifies.extPres s0 s' ∧ s'.scratch.work_stk2 = s0.scratch.work_stk2) ∧
      (FullM6HdrMem c ext' s' ⋆ Rorig) m' := by
  let s' := (bumpArrsUpd s_ex1 arrs').withHdr h'
  have ⟨hmv0, _, _, hcv0, _, _, hmcl0⟩ := hdr_scalar_toNats hl0
  obtain ⟨hhdr', hm''⟩ := fullM6HdrMem_close_bump hfr.cfg hm'
  have hl' := lengthsOk_bumpArrsUpd hl_ex1 hpost.lengths hfr
  have ⟨hmv', _, _, hcv', _, _, hmcl'⟩ := hdr_scalar_toNats hl'
  have hcov' : FullAnaMarksCov c s0 → FullAnaMarksCov c s' := by
    intro hcov0
    dsimp only [FullAnaMarksCov] at hcov0
    have hc0 : BumpMarksCov (toFullHdr c s0) (toBumpArrs s0).mark (toBumpArrs s0).work_stk1 := by
      dsimp only [BumpMarksCov, toBumpArrs]; rwa [hcv0, hmv0, hmcl0]
    have hc' := hpost.cov_pres hc0
    dsimp only [BumpMarksCov] at hc'
    rw [← hhdr', hcv', hmv', hmcl'] at hc'
    simpa only [FullAnaMarksCov, s', bumpArrsUpd, withHdr_core_mrk, withHdr_scratch_work_stk1]
      using hc'
  have hnr : allow_reasons = false →
      s'.core.mrk = s0.core.mrk ∧ s'.core.min_clr_len = s0.core.min_clr_len ∧ ext' = ext0 := by
    intro hf
    obtain ⟨hmrk_eq, hmcl_eq, hext_eq, _⟩ := hpost.no_reasons hf
    have hmcl_s' : s'.core.min_clr_len = s0.core.min_clr_len := by
      rw [← hmcl', hhdr', hmcl_eq, hmcl0]
    exact ⟨hmrk_eq, hmcl_s', hext_eq⟩
  have hnr_lt : allow_reasons = false →
      ∀ k < s'.core.min_clr_len, (s'.scratch.work_stk1[k]?.getD 0#32).toNat < s0.core.cur_vars := by
    intro hf k hk
    obtain ⟨_, _, _, hlt'⟩ := hpost.no_reasons hf
    rw [← hmcl', hhdr'] at hk
    simpa only [s', bumpArrsUpd, withHdr_scratch_work_stk1, hcv0] using hlt' k hk
  have hext_pres : ScratchModifies.extPres s0 s' := by
    have hel_eq : h'.extend_len = BitVec.ofNat 64 s_ex1.scratch.extend_len := by
      have := hfr.extend_len; dsimp only [toFullHdr] at this; exact this
    have hel' : s'.scratch.extend_len = s_ex1.scratch.extend_len := by
      dsimp only [s', FullState.withHdr, bumpArrsUpd]; rw [hel_eq]; simp only [↓reduceIte]
    exact ⟨hext1.1, hel'.trans hext1.2⟩
  have hcore' : AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask s0.core s'.core :=
    agreesExcept_core_of_withHdr hcore1 hfr.core
      hpost.values_eq hpost.flags_eq hpost.level_eq hpost.reason_eq hpost.tmp_lits_eq hpost.arena_eq
  exact ⟨M6HdrExtOk.of_len hpost.m6.len,
    fun hi => let x := hpost.ext_w2a ⟨hi.1, hi.2⟩; ⟨⟨x.1.1, x.1.2⟩, x.2⟩,
    hl', ⟨hcore', hcov', hnr, hnr_lt, hext_pres, hws2_1⟩, hm''⟩

private theorem bumpCoreMask_fields_eq {k0 kx : FullCoreState}
    (h : AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask k0 kx) :
    kx.vals = k0.vals ∧ kx.flags = k0.flags ∧ kx.lvl = k0.lvl ∧
    kx.rsns = k0.rsns ∧ kx.tmp = k0.tmp ∧ kx.arena = k0.arena :=
  let gf {α : Type} (p : FullCoreState → α)
      (hp : p (Proof.Bump.Spec.bumpAnalyzedCoreMask k0) = p k0)
      (hq : p (Proof.Bump.Spec.bumpAnalyzedCoreMask kx) = p kx) : p kx = p k0 := by
    rw [← hp, ← hq]; exact congrArg p h
  ⟨gf _ rfl rfl, gf _ rfl rfl, gf _ rfl rfl, gf _ rfl rfl, gf _ rfl rfl, gf _ rfl rfl⟩

private theorem legacy_bumpAnalyzed_wp {Γ : Env}
    (hDel : Γ.Has "kissat_delaying" (m6HdrW2aSpec [i64] [.bool]))
    (hDr : Γ.Has "kissat_decision_rate_allow" m6HdrDrAllowSpec)
    (hBumpD : Γ.Has "kissat_bump_delay" (m6HdrW2aSpec [i64] []))
    (hRedD : Γ.Has "kissat_reduce_delay" (m6HdrW2aSpec [i64] []))
    (hSort : Γ.Has "kissat_sort_bump_queue" Proof.Bump.Spec.sortAnaQsSpec)
    (hMtf : Γ.Has "kissat_move_to_front" Proof.Bump.Spec.queueMtfSpec)
    (hBv : Γ.Has "kissat_bump_variable" Proof.Bump.Spec.bumpVarSpec)
    (hDecay : Γ.Has "kissat_bump_score_increment" Proof.Bump.Spec.rescaleSpec) :
    ∀ a m Q X, Proof.Bump.Spec.bumpAnalyzedModeSpec a m Q X →
      Func.wp Γ Src.Bump.kissat_bump_analyzed_body a m Q X := by
  rintro ⟨hp, allow_reasons, ⟨⟩⟩ m Q X ⟨c, ext0, s0, _, Rorig, rfl, hcfg, hext0, hl0, hpre,
    hm, hQ⟩
  have hm_b := fullM6HdrMem_open_bump hm
  refine kissat_bump_analyzed_wp_framed Γ Proof.Spec.M6ExtW2bPres
    Proof.Spec.M6ExtW2bPres.refl Proof.Spec.M6ExtW2bPres.trans
    (BumpPhase1P c s0 Rorig) (BumpPhase2P c s0 Rorig)
    LegacySortP LegacyMtfP LegacyBumpVarP LegacyScoreP
    (fun {hp0 h h1 arrs R1 mrk1 ws1} hl_b hP hfr hmcl1 hmrk1 hws1 => by
      rcases hP with ⟨rfl, s_ex, hl_ex, rfl, rfl, hcore_ex, hext_ex, hws2_ex, rfl⟩
      let s1 := ({ s_ex with
        core := { s_ex.core with mrk := mrk1 }
        scratch := { s_ex.scratch with work_stk1 := ws1 } }).withHdr h1
      have hhdr1 : toFullHdr c s1 = h1 := toFullHdr_withHdr hfr.cfg
      have ⟨hmv_ex, _, _, _, _, _, _⟩ := hdr_scalar_toNats hl_ex
      have hmrk1' : mrk1.length = c.max_vars := hmrk1.trans hmv_ex
      have hws1' : ws1.length = 2 * c.max_vars := hws1.trans (congrArg (2 * ·) hmv_ex)
      have hmcl_le1 : h1.min_clr_len.toNat ≤ c.max_vars := by
        have := hl_ex.core_ok.cur_vars_le; omega
      let s_upd : FullState :=
        { s_ex with
          core := { s_ex.core with mrk := mrk1 }
          scratch := { s_ex.scratch with work_stk1 := ws1 } }
      have hl_upd : s_upd.LengthsOk c := lengthsOk_of_arrays hl_ex (fun a => by
        cases a <;> first
          | exact hmrk1'.trans hl_ex.core_ok.mrk_len.symm
          | exact hws1'.trans hl_ex.scratch_ok.work_stk1_len.symm
          | rfl)
        (Nat.le_refl _) hl_ex.core_ok.cur_vars_le hl_ex.core_ok.arena_len_le
        hl_ex.core_ok.wlen_le hl_ex.core_ok.trail_end_le hl_ex.core_ok.propagated_le
        hl_ex.core_ok.tmp_len_le hl_ex.core_ok.min_clr_len_le
      have hl_b1 : BumpLengthsOk h1 (toBumpArrs s_upd) :=
        bumpLengthsOk_upd_mrk_ws1 hl_b hfr (by
          rw [show h1.max_vars.toNat = (toFullHdr c s_ex).max_vars.toNat from
            congrArg (fun x => x.max_vars.toNat) hfr.cfg, hmv_ex]; exact hmcl_le1) hmrk1 hws1
      have hl1 : s1.LengthsOk c := by
        have hs1 : s1 = (bumpArrsUpd s_upd (toBumpArrs s_upd)).withHdr h1 := by
          rcases s_ex with ⟨kc, sc⟩; cases kc; cases sc; rfl
        rw [hs1]; exact lengthsOk_bumpArrsUpd hl_upd hl_b1 hfr
      have ⟨hv, hfl, hlv, hrs, htp, har⟩ := bumpCoreMask_fields_eq hcore_ex
      have hcore1 : AgreesExcept Proof.Bump.Spec.bumpAnalyzedCoreMask s0.core s1.core :=
        agreesExcept_core_of_withHdr hcore_ex hfr.core hv hfl hlv hrs htp har
      have hext_s1 : ScratchModifies.extPres s0 s1 := by
        have hel : s1.scratch.extend_len = s_ex.scratch.extend_len := by
          have := hfr.extend_len; dsimp only [toFullHdr] at this
          dsimp only [s1, FullState.withHdr]; rw [← this]; simp only [↓reduceIte]
        exact ⟨hext_ex.1, hel.trans hext_ex.2⟩
      have hR1_eq : ArrSet (toFullHdr c s_ex) bumpExtraTags (toArrVals s_ex) =
          ArrSet (toFullHdr c s1) bumpExtraTags (toArrVals s1) := by
        rw [hhdr1, ArrSet.congr_hdr hfr.cfg.symm]
        refine ArrSet.congr_vals fun t ht => ?_
        cases t <;> first | exact absurd ht (by decide) | rfl
      refine ⟨rfl, s1, hl1, hhdr1, ?_, hcore1, hext_s1, hws2_ex, by rw [hR1_eq]⟩
      cases s_ex with | mk kx sx => rfl)
    (fun {hp0 h1 arrs1 R1} hl1 ⟨hrfl, s_ex, hl_ex, hh1, harr1, hcore, hext, hws2, hR1⟩ => by
      subst hrfl; subst hh1; subst harr1; subst hR1
      exact ⟨rfl, s_ex, BumpHdrFrame.refl _, hl_ex, hcore, hext, hws2,
        (hdr_scalar_toNats hl_ex).1 ▸ hl1.min_clr_len_le, rfl⟩)
    (fun {hp0 ha hb Ra} hfr hmcl ⟨hrfl, s_ex, hfr_ex, hl_ex, hcore, hext, hws2, hmcl_a, hRa⟩ =>
      ⟨hrfl, s_ex, BumpHdrFrame.trans hfr_ex hfr, hl_ex, hcore, hext, hws2, hmcl ▸ hmcl_a, hRa⟩)
    (fun hp0 h0 ext0 arrs0 R0 hl0_b _ ⟨hrfl, s_ex, hfr_ex, hl_ex, _, _, _, _, hR0⟩ => by
      subst hrfl; subst hR0; let s_cur := (bumpArrsUpd s_ex arrs0).withHdr h0
      refine ⟨c, s_cur, m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig, rfl,
        (toFullHdr_withHdr hfr_ex.cfg).symm, lengthsOk_bumpArrsUpd hl_ex hl0_b hfr_ex,
        rfl, rfl, rfl, rfl, rfl, arrSet_bumpSortRem_eq s_cur rfl hfr_ex.cfg⟩)
    (fun hp0 h0 ext0 arrs0 R0 hl0_b _ ⟨hrfl, s_ex, hfr_ex, hl_ex, _, _, _, _, hR0⟩ => by
      subst hrfl; subst hR0; let s_cur := (bumpArrsUpd s_ex arrs0).withHdr h0
      refine ⟨c, s_cur, m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig, rfl,
        (toFullHdr_withHdr hfr_ex.cfg).symm, lengthsOk_bumpArrsUpd hl_ex hl0_b hfr_ex,
        rfl, rfl, rfl, rfl, arrSet_bumpMtfRem_eq s_cur rfl hfr_ex.cfg⟩)
    (fun hp0 h0 ext0 arrs0 R0 hl0_b _ ⟨hrfl, s_ex, hfr_ex, hl_ex, _, _, _, _, hR0⟩ => by
      subst hrfl; subst hR0; let s_cur := (bumpArrsUpd s_ex arrs0).withHdr h0
      refine ⟨c, s_cur, m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig, rfl,
        (toFullHdr_withHdr hfr_ex.cfg).symm, lengthsOk_bumpArrsUpd hl_ex hl0_b hfr_ex,
        rfl, rfl, rfl, arrSet_bumpBvRem_eq s_cur rfl hfr_ex.cfg⟩)
    (fun hp0 h0 ext0 arrs0 R0 hl0_b _ ⟨hrfl, s_ex, hfr_ex, hl_ex, _, _, _, _, hR0⟩ => by
      subst hrfl; subst hR0; let s_cur := (bumpArrsUpd s_ex arrs0).withHdr h0
      refine ⟨c, s_cur, m6ExtMem (m6ExtAddr c.hdr) ext0 ⋆ Rorig, rfl,
        (toFullHdr_withHdr hfr_ex.cfg).symm, lengthsOk_bumpArrsUpd hl_ex hl0_b hfr_ex,
        rfl, arrSet_bumpDecayRem_eq s_cur rfl hfr_ex.cfg⟩)
    (adapt_tiersW2a "kissat_delaying" c s0 Rorig hcfg hDel)
    (adapt_drAllow c s0 Rorig hcfg hDr)
    (adapt_tiersW2a "kissat_bump_delay" c s0 Rorig hcfg hBumpD)
    (adapt_tiersW2a "kissat_reduce_delay" c s0 Rorig hcfg hRedD)
    (adapt_sortBumpQueue hSort) (adapt_mtf hMtf) (adapt_bumpVar hBv) (adapt_scoreCall _ hDecay)
    (bumpAnalyzedPre_of_legacy hcfg hext0 hl0 hpre)
    ⟨rfl, s0, hl0, rfl, rfl, AgreesExcept.refl _ _, ⟨rfl, rfl⟩, rfl, rfl⟩
    hm_b
    (fun h1 ext1 arrs1 R1 h' ext' arrs' m'
      ⟨_, s_ex1, hl_ex1, hh1, harr1, hcore1, hext1, hws2_1, hR1⟩ hpost1 hpost0 hm' => by
      subst hh1; subst harr1; subst hR1
      obtain ⟨hm6', hw2a', hl', hbp', hm''⟩ := bumpAnalyzed_post_of_canon hl0 hl_ex1 hcore1 hext1
        hws2_1 hpost1.hdr hpost0 hm'
      exact hQ () ext' ((bumpArrsUpd s_ex1 arrs').withHdr h') m' hm6' hw2a' hl' hbp' hm'')

public theorem bumpAnalyzed_false_legacy_le {allow_reasons : Bool} (hf : allow_reasons = false)
    {xs : Tup Val [i64, .bool]} {m : Mem 64} {Q : Post []} {X : XPost}
    (hx : xs.2.1 = allow_reasons) :
    Proof.Bump.Spec.bumpAnalyzedModeSpec xs m Q X → Spec.Bump.bumpAnalyzedSpec xs m Q X := by
  subst hf; rcases xs with ⟨hp, _, ⟨⟩⟩; cases hx
  rintro ⟨c, ext0, s0, _, Rorig, rfl, hcfg, hext0, hl0, hpre, hm, hQ⟩
  have hm_b := fullM6HdrMem_open_bump hm
  refine ⟨toFullHdr c s0, ext0, toBumpArrs s0,
    ArrSet (toFullHdr c s0) bumpExtraTags (toArrVals s0) ⋆ c.pad ⋆ Rorig,
    bumpAnalyzedPre_of_legacy hcfg hext0 hl0 hpre, hm_b, fun h' ext' arrs' m' hpost hm' => ?_⟩
  have hext_eq : ext' = ext0 := (hpost.no_reasons rfl).2.2.1
  let hpostW : BumpAnalyzedPostW Proof.Spec.M6ExtW2bPres false c.hdr (toFullHdr c s0) h'
      ext0 ext' (toBumpArrs s0) arrs' :=
    { hpost with
      ext_w2a := fun hi => ⟨(hpost.ext_w2a hi).1, hext_eq ▸ Proof.Spec.M6ExtW2bPres.refl ext0⟩ }
  obtain ⟨hm6', hw2a', hl', hbp', hm''⟩ := bumpAnalyzed_post_of_canon hl0 hl0
    (AgreesExcept.refl _ s0.core) ⟨rfl, rfl⟩ rfl hpost.hdr hpostW hm'
  exact hQ () ext' ((bumpArrsUpd s0 arrs').withHdr h') m' hm6' hw2a' hl' hbp' hm''

/-! ## 5. Full Legacy `SegCert` Assembly -/

public theorem bump_cert :
    SegCert (Proof.Float64.Spec.specs ++ Proof.Heap.Spec.specs ++ Proof.Tiers.Spec.specs)
      Src.Bump.fns Proof.Bump.Spec.specs := by
  intro Γ hdeps hrows
  simp only [Env.Sat.append_iff] at hdeps
  rcases hdeps with ⟨⟨hF64, hHeap⟩, hTiers⟩
  have hF := fun nm hmem =>
    hF64.has (e := ⟨nm, [i64, i64], [i64], Proof.Float64.Spec.f64uPure2Spec, true⟩)
      hmem Proof.Float64.Spec.f64uPure2Spec_xfree
  have hMul := hF "f64u_mul" (by simp [Proof.Float64.Spec.specs])
  have hRow := fun nm as (S : Spec _ []) hx (hm : _) =>
    hrows.has (e := ⟨nm, as, [], S, true⟩) hm hx
  have hResc := hRow "kissat_rescale_scores" [i64] Proof.Bump.Spec.rescaleSpec
    (by unfold Proof.Bump.Spec.rescaleSpec; xfree) (by simp [Proof.Bump.Spec.specs])
  have hBumpVar := hRow "kissat_bump_variable" [i64, i32] Proof.Bump.Spec.bumpVarSpec
    (by unfold Proof.Bump.Spec.bumpVarSpec; xfree) (by simp [Proof.Bump.Spec.specs])
  have hDecay := hRow "kissat_bump_score_increment" [i64] Proof.Bump.Spec.rescaleSpec
    (by unfold Proof.Bump.Spec.rescaleSpec; xfree) (by simp [Proof.Bump.Spec.specs])
  have hMtf := hRow "kissat_move_to_front" [i64, i32] Proof.Bump.Spec.queueMtfSpec
    (by unfold Proof.Bump.Spec.queueMtfSpec; xfree) (by simp [Proof.Bump.Spec.specs])
  have hSortAna := hRow "kissat_sort_bump_queue" [i64, i64] Proof.Bump.Spec.sortAnaQsSpec
    (by unfold Proof.Bump.Spec.sortAnaQsSpec; xfree) (by simp [Proof.Bump.Spec.specs])
  unfold Src.Bump.fns Proof.Bump.Spec.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (fun a m Q X hs =>
      kissat_rescale_scores_impl_wp Γ hMul (hF "f64u_div" (by simp [Proof.Float64.Spec.specs]))
        a m Q X (rescaleSpec_le a m Q X hs))
  · exact SpecEntry.Impl.of (legacy_rescale_wp (hRow "kissat_rescale_scores_impl" [i64]
      Proof.Bump.Spec.rescaleSpec (by unfold Proof.Bump.Spec.rescaleSpec; xfree)
      (by simp [Proof.Bump.Spec.specs])))
  · exact SpecEntry.Impl.of (legacy_bumpVariable_wp
      (hF "f64u_add" (by simp [Proof.Float64.Spec.specs]))
      (Spec.Heap.has_kissat_bubble_up hHeap) hResc)
  · exact SpecEntry.Impl.of (legacy_bumpScoreIncrement_wp hMul hResc)
  · exact SpecEntry.Impl.of (fun a m Q X hs =>
      kissat_reassign_queue_stamps_wp Γ a m Q X (queueRenumberSpec_le a m Q X hs))
  · exact SpecEntry.Impl.of (legacy_moveToFront_wp (hRow "kissat_reassign_queue_stamps" [i64]
      Proof.Bump.Spec.queueRenumberSpec (by unfold Proof.Bump.Spec.queueRenumberSpec; xfree)
      (by simp [Proof.Bump.Spec.specs])))
  · exact SpecEntry.Impl.of (fun a m Q X hs =>
      kissat_bump_queue_sift_wp Γ a m Q X (anaSiftSpec_le a m Q X hs))
  · exact SpecEntry.Impl.of (fun a m Q X hs =>
      kissat_sort_bump_queue_wp Γ (adapt_bumpQueueSift (hRow "kissat_bump_queue_sift"
        [i64, i64, i64, i64, i64] Proof.Bump.Spec.anaSiftSpec
        (by unfold Proof.Bump.Spec.anaSiftSpec; xfree) (by simp [Proof.Bump.Spec.specs])))
        a m Q X (sortAnaQsSpec_le a m Q X hs))
  · exact SpecEntry.Impl.of (legacy_bumpAnalyzed_wp
      (Proof.Tiers.Spec.has_kissat_delaying hTiers)
      (Proof.Tiers.Spec.has_kissat_decision_rate_allow hTiers)
      (Proof.Tiers.Spec.has_kissat_bump_delay hTiers)
      (Proof.Tiers.Spec.has_kissat_reduce_delay hTiers)
      hSortAna hMtf hBumpVar hDecay)

end LeanQbe.T.Examples.Kissat.Proof.Bump.Shim