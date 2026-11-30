/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Learn.Spec
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClauseCtx
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Proof.Learn.Shim
import LeanQbe.T.Logic.MemLemmas

/-!
# Stage-2a Legacy Bridge & Callee Adapters for `kissat_learn_clause`

Bridges legacy `FullMem`/`FullM6HdrMem` contracts (`Proof.Learn.Spec`, `Proof.Backtrack.Spec`,
`Proof.Clause.Spec`, `Proof.Reduce.Spec`, `Proof.Watch.Spec`) to the framed FrameCalc WP proof
`Proofs.Learn.kissat_learn_clause_wp_framed` via `learnExtraFrame c`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Learn

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Learn
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Extra-Array Frame, `FullM6HdrMem` Focus & Open/Reconstruct -/

private def learnExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ learnClauseArrays)

/-- Non-`learnClauseArrays` arrays + `c.pad` + preserved scalar/mark invariants for
`FullM6HdrMem`. -/
public def learnExtraFrame (c : FullCfg) (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop :=
  fun m =>
    ∃ s_ex : FullState,
      hp = c.hdr ∧
      (toFullHdr c s_ex).CfgEq h ∧
      s_ex.LengthsOk c ∧
      s_ex.core.cur_vars = h.cur_vars.toNat ∧
      s_ex.core.min_clr_len = h.min_clr_len.toNat ∧
      (∀ v < c.max_vars, s_ex.core.mrk[v]?.getD 0#8 = 0#8) ∧
      (ArrSet h learnExtraTags (toArrVals s_ex) ⋆ c.pad) m

public theorem learnExtraFrame_inv (c : FullCfg) :
    ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → learnExtraFrame c hp h₁ = learnExtraFrame c hp h₂ := by
  intro hp h₁ h₂ ⟨hcfg, hcv, hmcl⟩
  funext m
  apply propext
  constructor
  · rintro ⟨s_ex, rfl, hc0, hl0, hcv0, hmcl0, hmrk0, hm⟩
    exact ⟨s_ex, rfl, FullHdr.CfgEq.trans hc0 hcfg, hl0, hcv ▸ hcv0, hmcl ▸ hmcl0, hmrk0,
      by rwa [← ArrSet.congr_hdr hcfg]⟩
  · rintro ⟨s_ex, rfl, hc0, hl0, hcv0, hmcl0, hmrk0, hm⟩
    exact ⟨s_ex, rfl, FullHdr.CfgEq.trans hc0 hcfg.symm, hl0, hcv.symm ▸ hcv0, hmcl.symm ▸ hmcl0,
      hmrk0, by rwa [ArrSet.congr_hdr hcfg]⟩

private theorem fullM6_focus_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (FullMem c s ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr at hm
  rw [sep_comm (array64 (c.hdr - 2304) ext), sep_assoc] at hm
  exact hm

private theorem fullM6_unfocus_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m) :
    (FullM6HdrMem c ext s ⋆ R) m := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr
  rw [sep_comm (array64 (c.hdr - 2304) ext), sep_assoc]
  exact hm

private theorem open_learnM6 {c : FullCfg} {s_ex s : FullState} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen_ex : s_ex.LengthsOk c) (hhdr : toFullHdr c s = h)
    (hcv : s_ex.core.cur_vars = h.cur_vars.toNat)
    (hmcl : s_ex.core.min_clr_len = h.min_clr_len.toNat)
    (hmrk : ∀ v < c.max_vars, s_ex.core.mrk[v]?.getD 0#8 = 0#8)
    (hin : ∀ a ∈ learnClauseArrays, (toArrVals s) a = vs a)
    (hout : ∀ a ∉ learnClauseArrays, (toArrVals s) a = (toArrVals s_ex) a)
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (LearnClauseMem c.hdr h ext vs ⋆ (learnExtraFrame c c.hdr h ⋆ R)) m := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s learnClauseArrays learnClauseArrays_nodup,
    hhdr] at hm
  have ha1 : ArrSet h learnClauseArrays (toArrVals s) = ArrSet h learnClauseArrays vs :=
    ArrSet.congr_vals hin
  have ha2 : ArrSet h learnExtraTags (toArrVals s) = ArrSet h learnExtraTags (toArrVals s_ex) :=
    ArrSet.congr_vals fun a ha => hout a (by
      simp only [learnExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hm1 : (LearnClauseMem c.hdr h ext vs ⋆
      ((ArrSet h learnExtraTags (toArrVals s_ex) ⋆ c.pad) ⋆ R)) m := by
    change ((Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      (ArrSet h learnClauseArrays (toArrVals s) ⋆
        ArrSet h learnExtraTags (toArrVals s) ⋆ c.pad)) ⋆ R) m at hm
    rw [ha1, ha2] at hm
    simpa only [LearnClauseMem, sep_assoc] using hm
  have hcfg : (toFullHdr c s_ex).CfgEq h := hhdr ▸ (rfl : (toFullHdr c s_ex).CfgEq (toFullHdr c s))
  exact sep_mono_r (fun _ => sep_mono fun _ h2 =>
    ⟨s_ex, rfl, hcfg, hlen_ex, hcv, hmcl, hmrk, h2⟩) hm1

private theorem reconstruct_learnM6 {c : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen_lc : LearnClauseLengthsOk h vs)
    (hm : (LearnClauseMem hp h ext vs ⋆ (learnExtraFrame c hp h ⋆ R)) m) :
    ∃ (s_ex s : FullState),
      hp = c.hdr ∧
      s_ex.LengthsOk c ∧
      toFullHdr c s = h ∧
      s.LengthsOk c ∧
      (∀ a ∈ learnClauseArrays, (toArrVals s) a = vs a) ∧
      (∀ a ∉ learnClauseArrays, (toArrVals s) a = (toArrVals s_ex) a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧
      s.core.cur_vars = s_ex.core.cur_vars ∧
      s.core.arena_len = h.arena_len.toNat ∧
      s.core.wlen = h.wlen.toNat ∧
      s.core.trail_end = h.trail_end.toNat ∧
      s.core.propagated = h.propagated.toNat ∧
      s.core.tmp_len = h.tmp_len.toNat ∧
      s.core.min_clr_len = h.min_clr_len.toNat ∧
      s.core.min_clr_len = s_ex.core.min_clr_len ∧
      s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      (∀ v < c.max_vars, s_ex.core.mrk[v]?.getD 0#8 = 0#8) ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m23, hu1, hd1, h1, h23⟩
  rw [sep_iff] at h23
  rcases h23 with ⟨m2, m3, hu2, hd2, ⟨s_ex, rfl, hcfg, hlen_ex, hcv0, hmcl0, hmrk0, h2⟩, h3⟩
  have hm_raw : (LearnClauseMem c.hdr h ext vs ⋆
      ((ArrSet h learnExtraTags (toArrVals s_ex) ⋆ c.pad) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m23, hu1, hd1, h1, sep_iff.mpr ⟨m2, m3, hu2, hd2, h2, h3⟩⟩
  let s0 := zeroNatScalars (patchLearnClause s_ex vs)
  let s := s0.withHdr h
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr (show (toFullHdr c s0).CfgEq h from hcfg)
  have hin : ∀ a ∈ learnClauseArrays, (toArrVals s) a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ learnClauseArrays, (toArrVals s) a = (toArrVals s_ex) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap
  unfold dimacsBound at hmx har hwcl
  have hcv_lt : s_ex.core.cur_vars < 2 ^ 64 := by have := hlen_ex.core_ok.cur_vars_le; omega
  have hal_lt : s_ex.core.arena_len < 2 ^ 64 := by have := hlen_ex.core_ok.arena_len_le; omega
  have hwl_lt : s_ex.core.wlen < 2 ^ 64 := by have := hlen_ex.core_ok.wlen_le; omega
  have hte_lt : s_ex.core.trail_end < 2 ^ 64 := by
    have := hlen_ex.core_ok.trail_end_le; have := hlen_ex.core_ok.cur_vars_le; omega
  have hpr_lt : s_ex.core.propagated < 2 ^ 64 := by have := hlen_ex.core_ok.propagated_le; omega
  have htl_lt : s_ex.core.tmp_len < 2 ^ 64 := by have := hlen_ex.core_ok.tmp_len_le; omega
  have hmc_lt : s_ex.core.min_clr_len < 2 ^ 64 := by have := hlen_ex.core_ok.min_clr_len_le; omega
  have hcv : s.core.cur_vars = h.cur_vars.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_core_cur_vars]
    exact keep_nat_eq hcv_lt h.cur_vars
  have hcv_eq : s.core.cur_vars = s_ex.core.cur_vars := hcv.trans hcv0.symm
  have hal : s.core.arena_len = h.arena_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_core_arena_len]
    exact keep_nat_eq hal_lt h.arena_len
  have hwl : s.core.wlen = h.wlen.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_core_wlen]
    exact keep_nat_eq hwl_lt h.wlen
  have hte : s.core.trail_end = h.trail_end.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_core_trail_end]
    exact keep_nat_eq hte_lt h.trail_end
  have hpr : s.core.propagated = h.propagated.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_core_propagated]
    exact keep_nat_eq hpr_lt h.propagated
  have htl : s.core.tmp_len = h.tmp_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_core_tmp_len]
    exact keep_nat_eq htl_lt h.tmp_len
  have hmc : s.core.min_clr_len = h.min_clr_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_core_min_clr_len]
    exact keep_nat_eq hmc_lt h.min_clr_len
  have hmc_eq : s.core.min_clr_len = s_ex.core.min_clr_len := hmc.trans hmcl0.symm
  have hcl : s.core.cur_level = h.cur_level.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_core_cur_level]
    exact keep_nat_eq (by decide) h.cur_level
  have hel : s.scratch.extend_len = h.extend_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchLearnClause, withHdr_scratch_extend_len]
    exact keep_nat_eq (by decide) h.extend_len
  obtain ⟨hmv_c, hac_c, hwc_c, hdc_c, hsc_c, hrc_c, hec_c, _, _⟩ := hdr_cap_toNat_eqs c s_ex
  have hmv : h.max_vars.toNat = c.max_vars := by
    change h.cfg.max_vars.toNat = c.max_vars
    rw [congrArg FullHdrCfg.max_vars hcfg]; exact hmv_c
  have hac : h.arena_cap.toNat = c.arena_cap := by
    change h.cfg.arena_cap.toNat = c.arena_cap
    rw [congrArg FullHdrCfg.arena_cap hcfg]; exact hac_c
  have hwc : h.wcap.toNat = c.wcap := by
    change h.cfg.wcap.toNat = c.wcap
    rw [congrArg FullHdrCfg.wcap hcfg]; exact hwc_c
  have hdc : h.delayed_cap.toNat = c.delayed_cap := by
    change h.cfg.delayed_cap.toNat = c.delayed_cap
    rw [congrArg FullHdrCfg.delayed_cap hcfg]; exact hdc_c
  have hsc : h.scratch_cap.toNat = c.scratch_cap := by
    change h.cfg.scratch_cap.toNat = c.scratch_cap
    rw [congrArg FullHdrCfg.scratch_cap hcfg]; exact hsc_c
  have hrc : h.red_cap.toNat = c.red_cap := by
    change h.cfg.red_cap.toNat = c.red_cap
    rw [congrArg FullHdrCfg.red_cap hcfg]; exact hrc_c
  have hec : h.extend_cap.toNat = c.extend_cap := by
    change h.cfg.extend_cap.toNat = c.extend_cap
    rw [congrArg FullHdrCfg.extend_cap hcfg]; exact hec_c
  have hlen : s.LengthsOk c :=
    lengthsOk_of_arrays hlen_ex
      (fun a => by
        cases a <;> first
          | rfl
          | exact (hlen_lc.values_len.trans (by rw [hmv])).trans hlen_ex.core_ok.vals_len.symm
          | exact (hlen_lc.lit_mark_len.trans (by rw [hmv])).trans
              hlen_ex.core_ok.lit_mark_len.symm
          | exact (hlen_lc.flags_len.trans (by rw [hmv])).trans hlen_ex.core_ok.flags_len.symm
          | exact (hlen_lc.level_len.trans (by rw [hmv])).trans hlen_ex.core_ok.lvl_len.symm
          | exact (hlen_lc.reason_len.trans (by rw [hmv])).trans hlen_ex.core_ok.rsns_len.symm
          | exact (hlen_lc.trail_len.trans (by rw [hmv])).trans hlen_ex.core_ok.trl_len.symm
          | exact (hlen_lc.trail_pos_len.trans (by rw [hmv])).trans
              hlen_ex.core_ok.trail_pos_len.symm
          | exact (hlen_lc.tmp_lits_len.trans (by rw [hmv])).trans hlen_ex.core_ok.tmp_len_arr.symm
          | exact (hlen_lc.frame_trail_len.trans (by rw [hmv])).trans
              hlen_ex.core_ok.frame_trail_len.symm
          | exact (hlen_lc.frame_dec_len.trans (by rw [hmv])).trans
              hlen_ex.core_ok.frame_dec_len.symm
          | exact (hlen_lc.watch_vec_len.trans (by rw [hmv])).trans hlen_ex.core_ok.wvec_len.symm
          | exact (hlen_lc.arena_len_arr.trans (by rw [hac])).trans
              hlen_ex.core_ok.arena_len_arr.symm
          | exact (hlen_lc.watch_stk_len.trans (by rw [hwc])).trans
              hlen_ex.core_ok.wstk_len_arr.symm
          | exact (hlen_lc.phases_len.trans (by rw [hmv])).trans hlen_ex.scratch_ok.phases_len.symm
          | exact (hlen_lc.phases_target_len.trans (by rw [hmv])).trans
              hlen_ex.scratch_ok.phases_target_len.symm
          | exact (hlen_lc.phases_best_len.trans (by rw [hmv])).trans
              hlen_ex.scratch_ok.phases_best_len.symm
          | exact (hlen_lc.walk_best_len.trans (by rw [hmv])).trans
              hlen_ex.scratch_ok.walk_best_len.symm
          | exact (hlen_lc.heap_len_arr.trans (by rw [hmv])).trans
              hlen_ex.scratch_ok.heap_len_arr.symm
          | exact (hlen_lc.pos_len.trans (by rw [hmv])).trans hlen_ex.scratch_ok.pos_len.symm
          | exact (hlen_lc.q_prev_len.trans (by rw [hmv])).trans hlen_ex.scratch_ok.q_prev_len.symm
          | exact (hlen_lc.q_next_len.trans (by rw [hmv])).trans hlen_ex.scratch_ok.q_next_len.symm
          | exact (hlen_lc.q_stamp_len.trans (by rw [hmv])).trans
              hlen_ex.scratch_ok.q_stamp_len.symm
          | exact (hlen_lc.wsort_len.trans (by rw [hmv])).trans hlen_ex.scratch_ok.wsort_len.symm
          | exact (hlen_lc.work_stk1_len.trans (by rw [hmv])).trans
              hlen_ex.scratch_ok.work_stk1_len.symm
          | exact (hlen_lc.work_stk2_len.trans (by rw [hmv])).trans
              hlen_ex.scratch_ok.work_stk2_len.symm
          | exact (hlen_lc.score_len.trans (by rw [hmv])).trans hlen_ex.scratch_ok.score_len.symm
          | exact hlen_lc.last_learned_len.trans hlen_ex.scratch_ok.last_learned_len.symm
          | exact (hlen_lc.delayed_len_arr.trans (by rw [hdc])).trans
              hlen_ex.scratch_ok.delayed_len_arr.symm
          | exact (hlen_lc.red_refs_len.trans (by rw [hrc])).trans
              hlen_ex.scratch_ok.red_refs_len.symm
          | exact (hlen_lc.extend_stk_len.trans (by rw [hec])).trans
              hlen_ex.scratch_ok.extend_stk_len.symm
          | exact (hlen_lc.scratch_buf_len.trans (by rw [hsc])).trans
              hlen_ex.scratch_ok.scratch_buf_len.symm)
      (by rw [hcv_eq]; exact Nat.le_refl _)
      (by rw [hcv_eq]; exact hlen_ex.core_ok.cur_vars_le)
      (by rw [hal, ← hac]; exact hlen_lc.arena_len_le)
      (by rw [hwl, ← hwc]; exact hlen_lc.wlen_le)
      (by rw [hte, hcv]; exact hlen_lc.trail_end_le)
      (by rw [hpr, hte]; exact hlen_lc.propagated_le)
      (by rw [htl, ← hmv]; exact hlen_lc.tmp_len_le)
      (by rw [hmc_eq]; exact hlen_ex.core_ok.min_clr_len_le)
  have hm_out : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s learnClauseArrays learnClauseArrays_nodup,
      hhdr]
    have ha1 : ArrSet h learnClauseArrays (toArrVals s) = ArrSet h learnClauseArrays vs :=
      ArrSet.congr_vals hin
    have ha2 : ArrSet h learnExtraTags (toArrVals s) = ArrSet h learnExtraTags (toArrVals s_ex) :=
      ArrSet.congr_vals fun a ha => hout a (by
        simp only [learnExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub]
    change ((Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      (ArrSet h learnClauseArrays (toArrVals s) ⋆
        ArrSet h learnExtraTags (toArrVals s) ⋆ c.pad)) ⋆ R) m
    rw [ha1, ha2]
    simpa only [LearnClauseMem, sep_assoc] using hm_raw
  exact ⟨s_ex, s, rfl, hlen_ex, hhdr, hlen, hin, hout, hcv, hcv_eq, hal, hwl, hte, hpr, htl, hmc,
    hmc_eq, hcl, hel, hmrk0, hm_out⟩

/-! ## 2. Invariant Bridges (`LearnClauseSparseInvW` ↔ `FullM6HdrInvW`) -/

private theorem fullSparseInvW_of_learnClause {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s_ex s : FullState}
    {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ learnClauseArrays, (toArrVals s) a = vs a)
    (hout : ∀ a ∉ learnClauseArrays, (toArrVals s) a = (toArrVals s_ex) a)
    (hcl : s.core.cur_level = h.cur_level.toNat)
    (hel : s.scratch.extend_len = h.extend_len.toNat)
    (hmrk : ∀ v < c.max_vars, s_ex.core.mrk[v]?.getD 0#8 = 0#8)
    (hsp : LearnClauseSparseInvW F0 F_cur c.hdr h ext vs) :
    FullSparseInvW c F0 F_cur s := by
  obtain ⟨hmv_c, _, _, _, _, _, hec_c, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hec_h : h.extend_cap.toNat = c.extend_cap := by rw [← hhdr]; exact hec_c
  have hsp_s : LearnSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact learnSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) (ReduceSparseCoreInvW.toLearnSparse hsp.core)
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    rw [hhdr, show s.core.frame_dec = vs.frame_dec from hin .frame_dec (by decide)]
    exact hsp.frame_dec_ok
  have hll_s : FullLastLearnedWf s := by
    refine lastLearnedWf_to_legacy hlen ?_
    rw [hhdr, show s.core.arena = vs.arena from hin .arena (by decide),
      show s.scratch.last_learned = vs.last_learned from hin .last_learned (by decide)]
    exact hsp.core.last_learned
  have hlm_s : FullLitMarksClear c s :=
    ⟨fun v hv => by
       rw [show s.core.mrk = s_ex.core.mrk from hout .mark (by decide)]; exact hmrk v hv,
     fun l hl => by
       rw [show s.core.lit_mark = vs.lit_mark from hin .lit_mark (by decide)]
       exact hsp.lit_mark_zero l (hmv_h.symm ▸ hl)⟩
  exact ⟨hlen, fullWitnessInv_of_learnSparse hlen (by rw [hhdr, hcl]) hfd_s hsp_s, hlm_s,
    arenaVarsNodup_to_legacy hlen hsp_s.arena_nodup,
    ⟨hll_s, by rw [hel, ← hec_h]; exact hsp.lengths.extend_len_le⟩, hsp_s.dense_zero⟩

private theorem learnClauseSparseInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (hsp : FullSparseInvW c F0 F_cur s) :
    LearnClauseSparseInvW F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) := by
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hsp
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hcore := learnSparseCoreInvW_of_legacy hlen hdm hnd hw0
  exact
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := learnClauseLengthsOk_of_legacy hlen hext_ok.2
      core := hcore.toReduce (lastLearnedWf_of_legacy hlen hext_ok.1)
      frame_dec_ok := fun L h1 hL => by
        rw [hcv_s]; exact hw0.frame_dec_lt L h1 (hcl_s ▸ hL)
      lit_mark_zero := fun l hl => hlm.2 l (hmv_c ▸ hl) }

private theorem learnReducePost_of_forcePost {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {ext' : List (BitVec 64)}
    {vs : ArrVals} {s s' : FullState} {r : BitVec 64}
    (hhdr : toFullHdr c s = h)
    (hin : ∀ a ∈ learnClauseArrays, (toArrVals s) a = vs a)
    (hcl : s.core.cur_level = h.cur_level.toNat)
    (hret : r = 0#64 ∨ r = 1#64 ∨ r = 20#64) (h20 : r = 20#64 → F0.Unsat)
    (hfuel : s'.core.fuel.toNat ≤ s.core.fuel.toNat)
    (hfp : Proof.Reduce.Spec.ReduceForcePost c F0 F_cur ext' s s' r) :
    LearnReducePost F0 F_cur c.hdr h (toFullHdr c s') ext' vs (toArrVals s') r := by
  have hcfg' := hfp.invW.cfgOk
  have hext' := hfp.invW.extOk
  have hsp' := hfp.invW.sparseW
  have ⟨hlen', hw', _, _, _, _⟩ := hsp'
  have hcl' := hdr_cur_level_toNat hlen' hw'.cur_level_le
  have hfuel_s : s.core.fuel = h.fuel := by rw [← hhdr]; rfl
  have hprob_s : s.core.probing = h.probing := by rw [← hhdr]; rfl
  exact
    { cfg_eq := hhdr ▸ (rfl : (toFullHdr c s).CfgEq (toFullHdr c s'))
      sparse := learnClauseSparseInvW_of_legacy hcfg' hext' hsp'
      ret_cases := hret
      unsat_of_20 := h20
      cur_level_le := by rw [hcl', ← hcl]; exact hfp.cur_level_le
      cur_vars_eq := by
        rw [← hhdr]; dsimp only [toFullHdr]; rw [hfp.cur_vars_eq]
      fuel_le := by change s'.core.fuel.toNat ≤ h.fuel.toNat; rw [← hfuel_s]; exact hfuel
      tmp_eq := hfp.tmp_eq.trans (hin .tmp_lits (by decide))
      tmp_len_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hfp.tmp_len_eq]
      probing_eq := hfp.probing_eq.trans hprob_s
      min_clr_len_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hfp.min_clr_len_eq]
      work_stk1_eq := hfp.work_stk1_eq.trans (hin .work_stk1 (by decide))
      work_stk2_eq := hfp.work_stk2_eq.trans (hin .work_stk2 (by decide))
      trail_pres := fun hpos => by
        obtain ⟨h1, h2, h3, h4, _, h6⟩ := hfp.trail_pres (hcl' ▸ hpos)
        exact ⟨by rw [← hhdr]; dsimp only [toFullHdr]; rw [h1],
          h2.trans (hin .values (by decide)), h3.trans (hin .level (by decide)),
          h4.trans (hin .trail (by decide)),
          by rw [← hhdr]; dsimp only [toFullHdr]; rw [h6]⟩ }

private theorem lc_bv64_ofNat_32_eq_setWidth (x : BitVec 64) :
    BitVec.ofNat 32 x.toNat = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

/-! ## 3. Eight Framed Callee Adapters -/

public theorem lc_adapt_dnl {Γ : Env} (c : FullCfg)
    (hDnl : Γ.Has "kissat_determine_new_level" Proof.Learn.Spec.detNewLevelSpec) :
    Γ.Has "kissat_determine_new_level" (learnDnlSpecWith (learnExtraFrame c)) := by
  rintro ⟨hp, jump, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hlen_lc, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hhdr, hlen, hin, hout, hcv, hcv_eq, _, _, _, _, _, hmcl,
    hmcl_eq, hcl, _, hmrk0, hmf⟩ := reconstruct_learnM6 hlen_lc hm
  refine hDnl (c.hdr, jump, ()) m Q X
    ⟨c, s, (), array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen,
      by show s.core.cur_level < 2 ^ 64; rw [hcl]; exact h.cur_level.isLt,
      fullM6_focus_fullMem hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ s' m' _ ⟨rfl, hz, hbds⟩ hm'
  exact hQ r m'
    (fun h0 => hz (by rw [hcl, h0]; rfl))
    (fun hpos hlt => by rw [← hcl]; exact hbds (hcl.symm ▸ hpos) (hcl.symm ▸ hlt))
    (open_learnM6 hlen_ex hhdr (hcv_eq.symm.trans hcv) (hmcl_eq.symm.trans hmcl) hmrk0 hin hout
      (fullM6_unfocus_fullMem hm'))

public theorem lc_adapt_defrag {Γ : Env} (c : FullCfg)
    (hDefrag : Γ.Has "kissat_defrag_vectors" Proof.Spec.fullWstackDefragSpec) :
    Γ.Has "kissat_defrag_vectors" (learnDefragSpecWith (learnExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hlen_lc, hlay, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hhdr, hlen, hin, hout, hcv, hcv_eq, _, hwl, _, _, _, hmcl,
    hmcl_eq, _, _, hmrk0, hmf⟩ := reconstruct_learnM6 hlen_lc hm
  have hlay_s : Proof.Spec.WatchStackLayout s.core :=
    watchStackLayout_to_legacy hlen (by
      rw [hhdr, show s.core.wvec = vs.watch_vec from hin .watch_vec (by decide),
        show s.core.wstk = vs.watch_stk from hin .watch_stk (by decide)]; exact hlay)
  refine hDefrag (c.hdr, ()) m Q X
    ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen, hlay_s, fullM6_focus_fullMem hmf, ?_⟩
  intro wvec' wstk' wlen' wsort' m' s' hlen' hlay' h1 hsame hm'
  let wlen_bv := BitVec.ofNat 64 wlen'
  have hhdr' : toFullHdr c s' = defragHdr h wlen_bv := by
    dsimp only [defragHdr, s', wlen_bv]; rw [← hhdr]; rfl
  have hwl'_lt : wlen' < 2 ^ 64 := by
    have := c.hwcap; unfold dimacsBound at this
    have hle : wlen' ≤ c.wcap := hlen'.core_ok.wlen_le; omega
  have hwl'_toNat : wlen_bv.toNat = wlen' := ofNat64_toNat_of_lt hwl'_lt
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hin' : ∀ a ∈ learnClauseArrays, (toArrVals s') a = vs' a := fun a ha => by
    have h1 := hin a ha
    cases a <;> first | exact h1 | rfl | exact absurd ha (by decide)
  have hout' : ∀ a ∉ learnClauseArrays, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
    have h1 := hout a ha
    cases a <;> first | exact h1 | exact absurd (by decide) ha
  have hws_ok : WatchSortLengthsOk (defragHdr h wlen_bv) vs' := by
    have hol' := oneLitLengthsOk_of_legacy hlen'
    rw [hhdr'] at hol'
    exact
      { wcap_lt := hol'.wcap_lt, max_vars_lt := hol'.max_vars_lt
        cur_vars_le := hol'.cur_vars_le, wlen_le := hol'.wlen_le
        watch_vec_len := hol'.watch_vec_len, watch_stk_len := hol'.watch_stk_len
        wsort_len := hol'.wsort_len }
  have hlay_n : Proofs.Learn.WatchStackLayout (defragHdr h wlen_bv) wvec' wstk' := by
    have h0 := watchStackLayout_of_legacy hlen' hlay'; rwa [hhdr'] at h0
  have hvs_wv : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
  have hvs_ws : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
  refine hQ wvec' wstk' wsort' wlen_bv m' hws_ok hlay_n
    (fun hge => by rw [hwl'_toNat]; exact h1 (hwl.symm ▸ hge))
    (fun l hl => by
      have hs := hsame l (hcv.symm ▸ hl)
      dsimp only [fullWatchSize, fullWatchOff, fullWatchSizeCore, fullWatchOffCore, s'] at hs
      rw [hvs_wv, hvs_ws] at hs; exact hs)
    (open_learnM6 hlen_ex hhdr' (hcv_eq.symm.trans hcv) (hmcl_eq.symm.trans hmcl) hmrk0 hin' hout'
      (fullM6_unfocus_fullMem hm'))

public theorem lc_adapt_asgn {Γ : Env} (c : FullCfg)
    (hAsgn : Γ.Has "kissat_assign_at_level" Proof.Spec.fullAssignLvlSpec) :
    Γ.Has "kissat_assign_at_level" (learnAsgnSpecWith (learnExtraFrame c)) := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hlen_lc, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hhdr, hlen, hin, hout, hcv, hcv_eq, _, _, hte, _, _, hmcl,
    hmcl_eq, _, _, hmrk0, hmf⟩ := reconstruct_learnM6 hlen_lc hm
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hvals_eq : s.core.vals = vs.values := hin .values (by decide)
  refine hAsgn (c.hdr, lit, rsn, alvl, ()) m Q X
    ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen, fullM6_focus_fullMem hmf, ?_⟩
  have hcond_iff :
      (s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
        s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) ↔
      (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    rw [hcv, hmv_h, hte, hvals_eq]
  by_cases hc : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8
  · simp only [hcond_iff.mpr hc, hc, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [mt hcond_iff.mp hc, hc, ↓reduceIte] at hQ ⊢
    intro flags' unass' phases' m' hfl_len hph_len hm'
    let v := lit.toNat / 2
    let rsn' := if alvl = 0#32 then 0xFFFFFFFF#32 else rsn
    let unfl' := if alvl = 0#32 then s.core.unflushed + 1#64 else s.core.unflushed
    let s' : FullState :=
      { s with
        core :=
          { s.core with
            vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', lvl := s.core.lvl.set v alvl, rsns := s.core.rsns.set v rsn'
            trl := s.core.trl.set s.core.trail_end lit
            trail_pos := s.core.trail_pos.set v (BitVec.ofNat 32 s.core.trail_end)
            trail_end := s.core.trail_end + 1
            unassigned := unass', unflushed := unfl' }
        scratch := { s.scratch with phases := phases' } }
    have hhdr' : toFullHdr c s' = assignLvlHdr h alvl unass' := by
      have hte_bv : BitVec.ofNat 64 (s.core.trail_end + 1) =
          BitVec.ofNat 64 s.core.trail_end + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      dsimp only [assignLvlHdr, s', unfl']; rw [← hhdr]
      dsimp only [toFullHdr, FullHdr.set_trail_end, FullHdr.set_unassigned, FullHdr.set_unflushed]
      simp only [hte_bv]
    let vs' := assignLvlArrVals h vs lit rsn alvl flags' phases'
    have hin' : ∀ a ∈ learnClauseArrays, (toArrVals s') a = vs' a := fun a ha => by
      have h1 := hin a ha
      cases a <;> first
        | exact h1
        | rfl
        | exact absurd ha (by decide)
        | (change ((s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8) = _
           change s.core.vals = vs.values at h1; rw [h1]; rfl)
        | (change s.core.lvl.set v alvl = _
           change s.core.lvl = vs.level at h1; rw [h1]; rfl)
        | (change s.core.rsns.set v rsn' = _
           change s.core.rsns = vs.reason at h1; rw [h1]; rfl)
        | (change s.core.trl.set s.core.trail_end lit = _
           change s.core.trl = vs.trail at h1; rw [h1, hte]; rfl)
        | (change s.core.trail_pos.set v (BitVec.ofNat 32 s.core.trail_end) = _
           change s.core.trail_pos = vs.trail_pos at h1
           rw [h1, hte, lc_bv64_ofNat_32_eq_setWidth]; rfl)
    have hout' : ∀ a ∉ learnClauseArrays, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
      have h1 := hout a ha
      cases a <;> first | exact h1 | exact absurd (by decide) ha
    exact hQ flags' unass' phases' m' (by rw [hmv_h]; exact hfl_len)
      (by rw [hmv_h]; exact hph_len)
      (open_learnM6 hlen_ex hhdr' (hcv_eq.symm.trans hcv) (hmcl_eq.symm.trans hmcl) hmrk0 hin' hout'
        (fullM6_unfocus_fullMem hm'))

public theorem lc_adapt_bt {Γ : Env} (c : FullCfg)
    (hBt : Γ.Has "kissat_backtrack_after_conflict" Proof.Spec.fullBacktrackSpec) :
    Γ.Has "kissat_backtrack_after_conflict" (learnBtSpecWith (learnExtraFrame c)) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hinv, htl_lt, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hhdr, hlen, hin, hout, hcv, hcv_eq, _, _, hte, _, _, hmcl,
    hmcl_eq, hcl, _, hmrk0, hmf⟩ := reconstruct_learnM6 hinv.lengths hm
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hw_s : LearnOtfsCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact learnOtfsCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hinv.core
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    rw [hhdr, show s.core.frame_dec = vs.frame_dec from hin .frame_dec (by decide)]
    exact hinv.frame_dec_ok
  have ho_leg : FullOtfsWitnessInv c F0 F_cur s.core :=
    fullOtfsWitnessInv_of_learn hlen (by rw [hhdr, hcl]) hfd_s hw_s
  have hnd_s : FullArenaVarsNodup s := arenaVarsNodup_to_legacy hlen hw_s.arena_nodup
  refine hBt (c.hdr, target_lvl, ()) m Q X
    ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen, by rw [hcl]; exact h.cur_level.isLt,
      fun hlt => by rw [← hmv_h]; exact htl_lt (hcl.symm ▸ hlt),
      ho_leg.trail_lits_lt, fullM6_focus_fullMem hmf, ?_⟩
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' s' hlen' hte_le _ hcl_min _
    ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', hsc_eq⟩ _ hvals_bt hwt hot hm'
  let te_bv := BitVec.ofNat 64 te'
  let prop_bv := BitVec.ofNat 64 prop'
  let cl_bv := BitVec.ofNat 64 cl'
  have hhdr' : toFullHdr c s' =
      backtrackHdr h te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss' := by
    dsimp only [backtrackHdr, s', te_bv, prop_bv, cl_bv]
    rw [hsc_eq, ← hhdr]; rfl
  let vs' : ArrVals :=
    { vs with
      values := vals', level := lvl', reason := rsns', trail := trl', trail_pos := tp'
      phases_target := pt', phases_best := pb', heap := hp', pos := ps' }
  have hin' : ∀ a ∈ learnClauseArrays, (toArrVals s') a = vs' a := fun a ha => by
    have h1 := hin a ha
    cases a <;> first
      | exact absurd ha (by decide)
      | rfl
      | exact h1
      | (dsimp only [ArrVals.get, toArrVals, s', vs'] at h1 ⊢; rw [hsc_eq];
         all_goals first | rfl | exact h1)
  have hout' : ∀ a ∉ learnClauseArrays, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
    have h1 := hout a ha
    cases a <;> first
      | exact absurd (by decide) ha
      | exact h1
      | (dsimp only [ArrVals.get, toArrVals, s'] at h1 ⊢; rw [hsc_eq];
         all_goals first | rfl | exact h1)
  have hcl'_le_cl : cl' ≤ s.core.cur_level := by rw [hcl_min]; exact Nat.min_le_left _ _
  have hcl'_toNat : cl_bv.toNat = cl' :=
    ofNat64_toNat_of_lt (by have := h.cur_level.isLt; omega)
  have hte'_toNat : te_bv.toNat = te' := by
    have := c.hmaxv; unfold dimacsBound at this
    have := hlen'.core_ok.trail_end_le; have := hlen'.core_ok.cur_vars_le
    exact ofNat64_toNat_of_lt (by omega)
  have hblen' : BacktrackLengthsOk
      (backtrackHdr h te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss') vs' := by
    have hol' := oneLitLengthsOk_of_legacy hlen'
    rw [hhdr'] at hol'
    have hl := fun a ha => congrArg List.length (hin' a ha).symm
    exact
      { max_vars_lt := hol'.max_vars_lt, cur_vars_le := hol'.cur_vars_le
        trail_end_le := hol'.trail_end_le, propagated_le := hol'.propagated_le
        values_len := (hl .values (by decide)).trans hol'.values_len
        flags_len := (hl .flags (by decide)).trans hol'.flags_len
        level_len := (hl .level (by decide)).trans hol'.level_len
        reason_len := (hl .reason (by decide)).trans hol'.reason_len
        trail_len := (hl .trail (by decide)).trans hol'.trail_len
        trail_pos_len := (hl .trail_pos (by decide)).trans hol'.trail_pos_len
        frame_trail_len := (hl .frame_trail (by decide)).trans hol'.frame_trail_len
        phases_target_len := (hl .phases_target (by decide)).trans hol'.phases_target_len
        phases_best_len := (hl .phases_best (by decide)).trans hol'.phases_best_len
        heap_len_arr := (hl .heap (by decide)).trans hol'.heap_len_arr
        pos_len := (hl .pos (by decide)).trans hol'.pos_len
        q_stamp_len := (hl .q_stamp (by decide)).trans hol'.q_stamp_len
        score_len := (hl .score (by decide)).trans hol'.score_len }
  have hbt_pair := hvals_bt ⟨F0, F_cur, Or.inr ho_leg⟩
  have hvs_val : s.core.vals = vs.values := hin .values (by decide)
  have hvs_lvl : s.core.lvl = vs.level := hin .level (by decide)
  have hvs_trl : s.core.trl = vs.trail := hin .trail (by decide)
  have hdm_s : s'.core.dense_mode = 0#64 := by
    have : (toFullHdr c s).dense_mode = 0#64 := hhdr.symm ▸ hinv.core.dense_zero; exact this
  have hnd_s' : FullArenaVarsNodup s' := fun r hr hng => hnd_s r hr hng
  have mkSp : FullWitnessInv c F0 F_cur s'.core →
      LearnSparseCoreInvW F0 F_cur
        (backtrackHdr h te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss') vs' := fun hw' => by
    have hsp0 := learnSparseCoreInvW_of_legacy hlen' hdm_s hnd_s' hw'
    rw [hhdr'] at hsp0
    exact learnSparseCoreInvW_congr_vals
      (hin' .values (by decide)).symm (hin' .level (by decide)).symm
      (hin' .reason (by decide)).symm (hin' .trail (by decide)).symm
      (hin' .trail_pos (by decide)).symm (hin' .frame_trail (by decide)).symm
      (hin' .watch_vec (by decide)).symm (hin' .arena (by decide)).symm
      (hin' .watch_stk (by decide)).symm hsp0
  have hpost : BacktrackPost F0 F_cur h
      (backtrackHdr h te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss') vs vs' target_lvl :=
    { lengths := hblen'
      unowned_eq := fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
      trail_end_le := by change te_bv.toNat ≤ _; rw [hte'_toNat, ← hte]; exact hte_le
      cur_level_eq := by change cl_bv.toNat = _; rw [hcl'_toNat, hcl_min, hcl]
      vals_eq := fun l hl => by
        have h1 := hbt_pair.1 l (hcv.symm ▸ hl); rwa [hvs_val, hvs_lvl] at h1
      lvl_eq := fun i hi => by
        have h1 := hbt_pair.2 i (hte.symm ▸ hi); dsimp only at h1 ⊢; rwa [hvs_trl, hvs_lvl] at h1
      sparse_of_otfs := fun hlt => mkSp (hot F0 F_cur ho_leg (hcl.symm ▸ hlt))
      sparse_of_sparse := fun hsp_in hle => by
        have hsp_s : LearnSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
          rw [hhdr]
          exact learnSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
            (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
            (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
            (hin .watch_stk (by decide)) hsp_in
        exact mkSp (hwt F0 F_cur
          (fullWitnessInv_of_learnSparse hlen (by rw [hhdr, hcl]) hfd_s hsp_s) (hcl.symm ▸ hle)) }
  exact hQ te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss' vs' m' hpost
    (open_learnM6 hlen_ex hhdr' (hcv_eq.symm.trans hcv) (hmcl_eq.symm.trans hmcl) hmrk0 hin' hout'
      (fullM6_unfocus_fullMem hm'))

public theorem lc_adapt_red {Γ : Env} (c : FullCfg)
    (hRed : Γ.Has "kissat_reduce" Proof.Reduce.Spec.reduceSpec) :
    Γ.Has "kissat_reduce" (learnRedSpecWith (learnExtraFrame c)) := by
  rintro ⟨hp, force, ⟨⟩⟩ m Q X ⟨rfl, F0, F_cur, h, ext, vs, R, hsp, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hhdr, hlen, hin, hout, _, _, _, _, _, _, _, _, _, hcl, hel,
    hmrk0, hmf⟩ := reconstruct_learnM6 hsp.lengths hm
  have hsp_s := fullSparseInvW_of_learnClause hhdr hlen hin hout hcl hel hmrk0 hsp
  refine hRed (c.hdr, true, ()) m Q X
    ⟨c, ext, s, (F0, F_cur), R, rfl, hsp.m6.cfg, hsp.m6.len, hlen,
      FullM6HdrInvW.mk_inv hsp.m6.cfg hsp.m6.len hsp_s, hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ c' ext' s' m' _ _ _ _ hlen' ⟨_, hret, _, hfuel, h20, _, hforce⟩ hm'
  obtain ⟨hc', hfp⟩ := hforce rfl
  rw [hc'] at hlen' hm'
  obtain ⟨hcv', _, _, _, _, _, hmcl'⟩ := hdr_cur_toNat_eqs c s' hlen'
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    (learnReducePost_of_forcePost hhdr hin hcl hret h20 hfuel hfp)
    (open_learnM6 hlen' rfl hcv'.symm hmcl'.symm hfp.invW.sparseW.2.2.1.1
      (fun _ _ => rfl) (fun _ _ => rfl) hm')

public theorem lc_adapt_redPurge {Γ : Env} (c : FullCfg)
    (hRedPurge : Γ.Has "kissat_reduce_purge" Proof.Reduce.Spec.reducePurgeSpec) :
    Γ.Has "kissat_reduce_purge" (learnRedPurgeSpecWith (learnExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hsp, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hhdr, hlen, hin, hout, _, _, _, _, _, _, _, _, _, hcl, hel,
    hmrk0, hmf⟩ := reconstruct_learnM6 hsp.lengths hm
  have hsp_s := fullSparseInvW_of_learnClause hhdr hlen hin hout hcl hel hmrk0 hsp
  refine hRedPurge (c.hdr, ()) m Q X
    ⟨c, ext, s, (F0, F_cur), R, rfl, hsp.m6.cfg, hsp.m6.len, hlen,
      FullM6HdrInvW.mk_inv hsp.m6.cfg hsp.m6.len hsp_s, hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ext' s' m' _ _ hlen' ⟨hret, hfuel, h20, hfp⟩ hm'
  obtain ⟨hcv', _, _, _, _, _, hmcl'⟩ := hdr_cur_toNat_eqs c s' hlen'
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    (learnReducePost_of_forcePost hhdr hin hcl hret h20 hfuel hfp)
    (open_learnM6 hlen' rfl hcv'.symm hmcl'.symm hfp.invW.sparseW.2.2.1.1
      (fun _ _ => rfl) (fun _ _ => rfl) hm')

public theorem lc_adapt_newClause {Γ : Env} (c : FullCfg)
    (hAddCl : Γ.Has "kissat_new_clause" Proof.Clause.Spec.fullAddClauseSpec) :
    Γ.Has "kissat_new_clause" (learnNewClauseSpecWith (learnExtraFrame c)) := by
  rintro ⟨hp, len, glue, red, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hsp, hlen2, hlen_max, hlits, hnd, hent, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hhdr, hlen, hin, hout, hcv, _, hal, _, _, _, _, _, _, hcl, hel,
    hmrk0, hmf⟩ := reconstruct_learnM6 hsp.lengths hm
  have hsp_s := fullSparseInvW_of_learnClause hhdr hlen hin hout hcl hel hmrk0 hsp
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have htmp_s : s.core.tmp = vs.tmp_lits := hin .tmp_lits (by decide)
  refine hAddCl (c.hdr, len, glue, red, ()) m Q X
    ⟨c, F0, F_cur, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen, hsp_s.2.1, hsp_s.2.2.2.2.2,
      by rwa [← hmv_h], fun _ => by rw [htmp_s, hcv]; exact ⟨hlits, hnd, hent⟩,
      fullM6_focus_fullMem hmf, ?_⟩
  simp only [show ¬ len.toNat < 2 by omega, ↓reduceIte]
  by_cases h2 : len.toNat = 2
  · simp only [h2, ↓reduceIte]
    intro r flags' wvec' wstk' wlen' wusable' nb' wsort' m' hr hlen' hw' hm'
    let s' : FullState :=
      { s with
        core := { s.core with flags := flags', wvec := wvec', wstk := wstk',
                              wlen := wlen', wusable := wusable', num_binary := nb' }
        scratch := { s.scratch with wsort := wsort' } }
    have hsp' : FullSparseInvW c F0 F_cur s' :=
      ⟨hlen', hw', hsp_s.2.2.1, hsp_s.2.2.2.1, hsp_s.2.2.2.2.1, hsp_s.2.2.2.2.2⟩
    obtain ⟨hcv', _, _, _, _, _, hmcl'⟩ := hdr_cur_toNat_eqs c s' hlen'
    exact hQ r (toFullHdr c s') (toArrVals s') m'
      { cfg_eq := hhdr ▸ (rfl : (toFullHdr c s).CfgEq (toFullHdr c s'))
        sparse := learnClauseSparseInvW_of_legacy hsp.m6.cfg hsp.m6.len hsp'
        cur_level_eq := by rw [← hhdr]; rfl
        cur_vars_eq := by rw [← hhdr]; rfl
        fuel_eq := by rw [← hhdr]; rfl
        tmp_eq := hin .tmp_lits (by decide)
        tmp_len_eq := by rw [← hhdr]; rfl
        vals_eq := hin .values (by decide)
        lvl_eq := hin .level (by decide)
        trl_eq := hin .trail (by decide)
        te_eq := by rw [← hhdr]; rfl
        probing_eq := by rw [← hhdr]; rfl
        min_clr_len_eq := by rw [← hhdr]; rfl
        work_stk1_eq := hin .work_stk1 (by decide)
        work_stk2_eq := hin .work_stk2 (by decide)
        ret_bin := fun _ => hr
        ret_large := fun h3 => by omega }
      (open_learnM6 hlen' rfl hcv'.symm hmcl'.symm hsp'.2.2.1.1
        (fun _ _ => rfl) (fun _ _ => rfl) (fullM6_unfocus_fullMem hm'))
  · simp only [h2, ↓reduceIte]
    intro r arena' alen' wvec' wstk' wlen' wusable' fred' ni' nr' wsort' m' hr hlen' hw'
      hrefs_pres hnd_pres hok hm'
    let s' : FullState :=
      { s with
        core := { s.core with arena := arena', arena_len := alen', wvec := wvec',
                              wstk := wstk', wlen := wlen', wusable := wusable',
                              first_reducible := fred', num_irred := ni', num_redundant := nr' }
        scratch := { s.scratch with wsort := wsort' } }
    have hll' : FullLastLearnedWf s' := fun i hi =>
      match hsp_s.2.2.2.2.1.1 i hi with
      | Or.inl hff => Or.inl hff
      | Or.inr href => Or.inr (hrefs_pres _ href)
    have hsp' : FullSparseInvW c F0 F_cur s' :=
      ⟨hlen', hw', hsp_s.2.2.1, hnd_pres hsp_s.2.2.2.1, ⟨hll', hsp_s.2.2.2.2.1.2⟩,
       hsp_s.2.2.2.2.2⟩
    obtain ⟨hcv', hal', _, _, _, _, hmcl'⟩ := hdr_cur_toNat_eqs c s' hlen'
    have hal_bv : BitVec.ofNat 64 s.core.arena_len = h.arena_len := by
      apply BitVec.eq_of_toNat_eq; simp [hal]
    exact hQ r (toFullHdr c s') (toArrVals s') m'
      { cfg_eq := hhdr ▸ (rfl : (toFullHdr c s).CfgEq (toFullHdr c s'))
        sparse := learnClauseSparseInvW_of_legacy hsp.m6.cfg hsp.m6.len hsp'
        cur_level_eq := by rw [← hhdr]; rfl
        cur_vars_eq := by rw [← hhdr]; rfl
        fuel_eq := by rw [← hhdr]; rfl
        tmp_eq := hin .tmp_lits (by decide)
        tmp_len_eq := by rw [← hhdr]; rfl
        vals_eq := hin .values (by decide)
        lvl_eq := hin .level (by decide)
        trl_eq := hin .trail (by decide)
        te_eq := by rw [← hhdr]; rfl
        probing_eq := by rw [← hhdr]; rfl
        min_clr_len_eq := by rw [← hhdr]; rfl
        work_stk1_eq := hin .work_stk1 (by decide)
        work_stk2_eq := hin .work_stk2 (by decide)
        ret_bin := fun h2' => absurd h2' h2
        ret_large := fun _ =>
          ⟨by rwa [hal_bv] at hr, fun hreq => by
            obtain ⟨ha1, ha2, ha3, ha4⟩ := hok (hreq.trans hal_bv.symm)
            rw [hal] at ha1 ha2 ha3 ha4
            refine ⟨by rw [hal']; exact ha1,
              by change h.arena_len.toNat ∈ arenaClauseRefs (toFullHdr c s') s'.core.arena
                 rw [arenaClauseRefs_eq_legacy hal']; exact ha2,
              ha3, by rwa [htmp_s] at ha4⟩⟩ }
      (open_learnM6 hlen' rfl hcv'.symm hmcl'.symm hsp'.2.2.1.1
        (fun _ _ => rfl) (fun _ _ => rfl) (fullM6_unfocus_fullMem hm'))

public theorem lc_adapt_esub {Γ : Env} (c : FullCfg)
    (hEsub : Γ.Has "kissat_eagerly_subsume_last_learned" Proof.Learn.Spec.eagerSubsumeSpec) :
    Γ.Has "kissat_eagerly_subsume_last_learned" (learnEsubSpecWith (learnExtraFrame c)) := by
  rintro ⟨hp, new_ref, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hsp, htmp_lt, href_ok, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hhdr, hlen, hin, hout, _, _, hal, _, _, _, htl, _, _, hcl, hel,
    hmrk0, hmf⟩ := reconstruct_learnM6 hsp.lengths hm
  have hsp_s := fullSparseInvW_of_learnClause hhdr hlen hin hout hcl hel hmrk0 hsp
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have htmp_s : s.core.tmp = vs.tmp_lits := hin .tmp_lits (by decide)
  have har_s : s.core.arena = vs.arena := hin .arena (by decide)
  refine hEsub (c.hdr, new_ref, ()) m Q X
    ⟨c, s, (F0, F_cur), array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen,
      ⟨hsp_s,
       fun k hk => by rw [htmp_s, ← hmv_h]; exact htmp_lt k (htl ▸ hk),
       fun hlt => by
         change new_ref.toNat ∈ fullArenaClauseRefsCore s.core
         rw [← arenaClauseRefs_eq_legacy (h := h) hal.symm, har_s]; exact href_ok hlt⟩,
      fullM6_focus_fullMem hmf, ?_⟩
  rintro ⟨⟩ s' m' hlen' ⟨hag, hsp', hws1', hws2'⟩ hm'
  obtain ⟨hcv', _, _, _, _, _, hmcl'⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hcl_eq : s'.core.cur_level = s.core.cur_level := by
    simpa [Proof.Learn.Spec.eagerSubsumeCoreMask] using congrArg FullCoreState.cur_level hag
  have hcv_eq : s'.core.cur_vars = s.core.cur_vars := by
    simpa [Proof.Learn.Spec.eagerSubsumeCoreMask] using congrArg FullCoreState.cur_vars hag
  have hfu_eq : s'.core.fuel = s.core.fuel := by
    simpa [Proof.Learn.Spec.eagerSubsumeCoreMask] using congrArg FullCoreState.fuel hag
  have hpr_eq : s'.core.probing = s.core.probing := by
    simpa [Proof.Learn.Spec.eagerSubsumeCoreMask] using congrArg FullCoreState.probing hag
  have hmc_eq : s'.core.min_clr_len = s.core.min_clr_len := by
    simpa [Proof.Learn.Spec.eagerSubsumeCoreMask] using congrArg FullCoreState.min_clr_len hag
  exact hQ (toFullHdr c s') (toArrVals s') m'
    { cfg_eq := hhdr ▸ (rfl : (toFullHdr c s).CfgEq (toFullHdr c s'))
      sparse := learnClauseSparseInvW_of_legacy hsp.m6.cfg hsp.m6.len hsp'
      cur_level_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcl_eq]
      cur_vars_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcv_eq]
      fuel_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hfu_eq]
      probing_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hpr_eq]
      min_clr_len_eq := by rw [← hhdr]; dsimp only [toFullHdr]; rw [hmc_eq]
      work_stk1_eq := hws1'.trans (hin .work_stk1 (by decide))
      work_stk2_eq := hws2'.trans (hin .work_stk2 (by decide)) }
    (open_learnM6 hlen' rfl hcv'.symm hmcl'.symm hsp'.2.2.1.1
      (fun _ _ => rfl) (fun _ _ => rfl) (fullM6_unfocus_fullMem hm'))

/-! ## 4. Legacy Entry-Point Wrapper (`legacy_learnClause_of_framed`) -/

/-- Discharges legacy `Proof.Learn.Spec.learnClauseSpec` from the framed FrameCalc WP theorem. -/
public theorem legacy_learnClause_of_framed {Γ : Env}
    (hWp : ∀ (c : FullCfg),
      ∀ xs m Q X, learnClauseSpecWith (learnExtraFrame c) xs m Q X →
        Func.wp Γ Src.Learn.kissat_learn_clause_body xs m Q X) :
    ∀ xs m Q X, Proof.Learn.Spec.learnClauseSpec xs m Q X →
      Func.wp Γ Src.Learn.kissat_learn_clause_body xs m Q X := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X
    ⟨c, ext, s, ⟨F0, F_cur⟩, R, rfl, hcfg, hext, _, hpre_leg, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hpre_leg.otfs_inv
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, _, _, _, _, htl_s, hmcl_s⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hotfs : LearnClauseOtfsInvW F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) :=
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := learnClauseLengthsOk_of_legacy hlen hext_ok.2
      core := learnOtfsCoreInvW_of_legacy hlen hdm hnd hw0
      last_learned := lastLearnedWf_of_legacy hlen hext_ok.1
      frame_dec_ok := fun L h1 hL => by rw [hcv_s]; exact hw0.frame_dec_lt L h1 (hcl_s ▸ hL)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }
  have hpre : LearnClausePre F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) :=
    { otfs_inv := hotfs
      level_pos := hcl_s.symm ▸ hpre_leg.level_pos
      tmp_len_bounds := by rw [htl_s, hcv_s]; exact hpre_leg.tmp_len_bounds
      vars_nodup := by rw [htl_s]; exact hpre_leg.vars_nodup
      lits_falsified := fun k hk => by rw [hcv_s]; exact hpre_leg.lits_falsified k (htl_s ▸ hk)
      tail_levels := fun k h1 hk => by
        rw [hcl_s]; exact hpre_leg.tail_levels k h1 (htl_s ▸ hk)
      entails := by rw [htl_s]; exact hpre_leg.entails }
  refine hWp c (c.hdr, glue, ()) m Q X
    ⟨F0, F_cur, toFullHdr c s, ext, toArrVals s, R, hpre,
      open_learnM6 hlen rfl hcv_s.symm hmcl_s.symm hlm.1 (fun _ _ => rfl) (fun _ _ => rfl) hm,
      ?_⟩
  intro r h' ext' vs' m' hpst hm'
  have hsp_w := hpst.sparseInvW
  obtain ⟨s_ex, s', _, _, hhdr, hlen', hin, hout, hcv', _, _, _, _, _, _, hmcl', _, hcl', hel',
    hmrk0, hm_out⟩ := reconstruct_learnM6 hsp_w.lengths hm'
  have hsp_leg := fullSparseInvW_of_learnClause hhdr hlen' hin hout hcl' hel' hmrk0 hsp_w
  have hcv_eq : s'.core.cur_vars = s.core.cur_vars := by
    rw [hcv', hpst.cur_vars_eq, hcv_s]
  have hmcl_eq : s'.core.min_clr_len = s.core.min_clr_len := by
    rw [hmcl', hpst.min_clr_len_eq, hmcl_s]
  have hfuel_le : s'.core.fuel.toNat ≤ s.core.fuel.toNat := by
    have h1 : (toFullHdr c s').fuel = h'.fuel := congrArg FullHdr.fuel hhdr
    change (toFullHdr c s').fuel.toNat ≤ (toFullHdr c s).fuel.toNat
    rw [h1]; exact hpst.fuel_le
  have hprob_eq : s'.core.probing = s.core.probing := by
    have h1 : (toFullHdr c s').probing = h'.probing := congrArg FullHdr.probing hhdr
    change (toFullHdr c s').probing = (toFullHdr c s).probing
    rw [h1]; exact hpst.probing_eq
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hsp_w.m6) trivial hlen'
    { ret_cases := hpst.ret_cases
      cur_vars_eq := hcv_eq
      fuel_le := hfuel_le
      probing_eq := hprob_eq
      min_clr_len_eq := hmcl_eq
      work_stk1_eq := (hin .work_stk1 (by decide)).trans hpst.work_stk1_eq
      work_stk2_eq := (hin .work_stk2 (by decide)).trans hpst.work_stk2_eq
      on_20 := fun hr =>
        ⟨(hpst.on_20 hr).1, hsp_leg, by rw [hcl', ← hcl_s]; exact (hpst.on_20 hr).2.2⟩
      on_0 := fun _ => hsp_leg
      on_1 := fun hr =>
        ⟨hsp_leg, by rw [hcl', ← hcl_s]; exact (hpst.on_1 hr).2⟩ }
    hm_out

end LeanQbe.T.Examples.Kissat.Proof.Learn
