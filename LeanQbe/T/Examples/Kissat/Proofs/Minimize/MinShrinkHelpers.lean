/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Structural & Invariant Helpers for `kissat_shrink_and_minimize_impl`
(`Proofs.Minimize.MinShrinkHelpers`)

Pure invariants, `List.Perm` / `EntailsClause` / `Nodup` preservation lemmas, initial marking,
block-shrink / DFS transitions, compaction, mark-clearing, and swap/reversal preservation lemmas
over `Spec.Minimize.Base`.
(`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Permutation, Literal Bound, & State Projection Helpers -/

public structure MinShrinkScratch where
  tmp : List (BitVec 32)
  mrk : List (BitVec 8)
  mclr : List (BitVec 32)
  sstk : List (BitVec 32)
  wsort : List (BitVec 32)
  ws1 : List (BitVec 32)
  mcl : BitVec 64
  mcf : BitVec 64
  ticks : BitVec 64
  resSz : BitVec 64

public structure MinShrinkScratch.LengthsOk (b : MinShrinkScratch) (h : FullHdr)
    (tmp0 : List (BitVec 32)) (mrk0 : List (BitVec 8))
    (mclr0 sstk0 wsort0 ws10 : List (BitVec 32)) : Prop where
  tmp_len : b.tmp.length = tmp0.length
  mrk_len : b.mrk.length = mrk0.length
  mclr_len : b.mclr.length = mclr0.length
  mcl_le : b.mcl.toNat ≤ h.max_vars.toNat
  sstk_len : b.sstk.length = sstk0.length
  wsort_len : b.wsort.length = wsort0.length
  ws1_len : b.ws1.length = ws10.length

public theorem minShrinkScratch_bounds {b : MinShrinkScratch} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 mclr0 lvl rsns ws2 sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hlen : b.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10)
    {conf : BitVec 64} :
    MinBaseBounds (minDfsHdrUpd (h.set_conflicts conf) b.mcl b.mcf b.ticks)
      b.mrk b.mclr lvl rsns ws2 b.wsort ar trl vals :=
  ⟨hbds.mv_lt, hbds.cv_le, hbds.alen_lt, hbds.trl_end_le, hlen.mcl_le,
    by rw [hlen.mrk_len]; exact hbds.mrk_len,
    by rw [hlen.mclr_len]; exact hbds.mclr_len,
    hbds.lvl_len, hbds.rsns_len, hbds.ws2_len,
    by rw [hlen.wsort_len]; exact hbds.wsort_len,
    hbds.ar_len, hbds.trl_len, hbds.vals_len⟩

public theorem minShrink_entails_of_perm {F : List (List Nat)} {xs ys : List (BitVec 32)}
    (hp : xs.Perm ys) (h : (cnfOfClauses F).EntailsClause (cnfClause (xs.map BitVec.toNat))) :
    (cnfOfClauses F).EntailsClause (cnfClause (ys.map BitVec.toNat)) := by
  rw [CNF.entails_clause_def] at h ⊢
  intro α hα
  obtain ⟨l, hl, hsat⟩ := (clause_sat_cnfClause_iff α _).mp (h α hα)
  exact (clause_sat_cnfClause_iff α _).mpr ⟨l, ((hp.map BitVec.toNat).mem_iff).mp hl, hsat⟩

public theorem minShrink_nodup_of_perm {xs ys : List (BitVec 32)} (hp : xs.Perm ys)
    (hnd : (xs.map fun x => x.toNat / 2).Nodup) :
    (ys.map fun x => x.toNat / 2).Nodup :=
  (hp.map fun x => x.toNat / 2).nodup_iff.mp hnd

public theorem minShrink_bv32_ne_ff_of_lt {l : BitVec 32} {n : Nat} (hn : 2 * n < 2 ^ 32 - 1)
    (hl : l.toNat < 2 * n) : l ≠ 0xFFFFFFFF#32 := by
  intro h; subst h; change 4294967295 < 2 * n at hl; omega

public theorem minShrink_take_filter_no_sent :
    ∀ {xs : List (BitVec 32)} {n : Nat}, n ≤ xs.length →
      (∀ k < n, xs[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) →
      (xs.take n).filter (· ≠ 0xFFFFFFFF#32) = xs.take n
  | _, 0, _, _ => by simp
  | x :: xs, n + 1, hn, hne => by
    have h0 := hne 0 (Nat.zero_lt_succ n)
    simp only [List.getElem?_cons_zero, Option.getD_some] at h0
    rw [List.take_succ_cons, List.filter_cons]
    simp only [decide_eq_true h0, ite_true]
    exact congrArg (x :: ·) (minShrink_take_filter_no_sent (by simp at hn; exact hn)
      (fun k hk => hne (k + 1) (by omega)))

public theorem minShrink_sort_post {h : FullHdr} {F_cur : List (List Nat)}
    {vals mrk : List (BitVec 8)}
    {tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ws1 tmp' wsort' : List (BitVec 32)}
    (hpre : MinShrinkPre F_cur h vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ws1)
    (hpost : SortDeducedPost h tmp lvl wsort tmp' wsort') :
    let orig_tlen := h.tmp_len.toNat
    ((tmp'.take orig_tlen).map fun x => x.toNat / 2).Nodup ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp'.take orig_tlen).map BitVec.toNat)) ∧
    tmp'[0]? = tmp[0]? ∧
    (lvl[(tmp'[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat ∧
    (∀ k < orig_tlen,
      (tmp'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(tmp'[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) ∧
    (∀ k, 1 ≤ k → k < orig_tlen →
      0 < (lvl[(tmp'[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      (lvl[(tmp'[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat) := by
  intro orig_tlen
  have hmv := hpre.bounds.mv_lt
  have hcv := hpre.bounds.cv_le
  have h0eq' : tmp'[0]? = tmp[0]? := hpost.head_pres hpre.tmp_len_pos
  have htmp'_len : h.max_vars.toNat ≤ tmp'.length := by rw [hpost.tmp_len]; exact hpre.tmp_len
  have hlits' : ∀ k < orig_tlen,
      (tmp'[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(tmp'[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      have h0s := hpre.lits_falsified 0 hpre.tmp_len_pos
      have hk_len : 0 < tmp'.length := by
        have := hpre.tmp_len_le; omega
      have hne : tmp'[0]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
        have hlt : (tmp'[0]'hk_len).toNat < 2 * h.cur_vars.toNat := by
          have h0 := h0s.1
          rwa [← h0eq', List.getElem?_eq_getElem hk_len, Option.getD_some] at h0
        rw [List.getElem?_eq_getElem hk_len, Option.getD_some]
        exact minShrink_bv32_ne_ff_of_lt (by omega) hlt
      exact ⟨by simp only [h0eq']; exact h0s.1, by simp only [h0eq']; exact h0s.2, hne⟩
    · obtain ⟨i, hi1, hi2, hieq⟩ := hpost.fwd_mem k (by omega) hk
      have his := hpre.lits_falsified i hi2
      have hk_len : k < tmp'.length := by
        have := hpre.tmp_len_le; omega
      have hne : tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
        have hlt : (tmp'[k]'hk_len).toNat < 2 * h.cur_vars.toNat := by
          have hi := his.1
          rwa [← hieq, List.getElem?_eq_getElem hk_len, Option.getD_some] at hi
        rw [List.getElem?_eq_getElem hk_len, Option.getD_some]
        exact minShrink_bv32_ne_ff_of_lt (by omega) hlt
      exact ⟨by simp only [hieq]; exact his.1, by simp only [hieq]; exact his.2, hne⟩
  refine ⟨minShrink_nodup_of_perm hpost.perm.symm hpre.vars_nodup,
    minShrink_entails_of_perm hpost.perm.symm hpre.entails, h0eq',
    by simp only [h0eq']; exact hpre.uip_level, hlits', fun k hk1 hk2 => ?_⟩
  obtain ⟨i, hi1, hi2, hieq⟩ := hpost.fwd_mem k hk1 hk2
  simp only [hieq]; exact hpre.tail_levels i hi1 hi2

/-! ## 2. Initial Mark Loop (`for i < orig_tlen: kissat_minimize_mark`) -/

public theorem minMarkInv_weaken {cv clvl trl_end alen mcl : Nat} {mcf : BitVec 64}
    {vals mrk : List (BitVec 8)} {mclr trl lvl rsns ar : List (BitVec 32)}
    {keep1 keep2 : List Nat}
    (h : MinMarkInv cv clvl trl_end alen mcl mcf vals mrk mclr trl lvl rsns ar keep1)
    (hsub : ∀ l ∈ keep1, l ∈ keep2) :
    MinMarkInv cv clvl trl_end alen mcl mcf vals mrk mclr trl lvl rsns ar keep2 :=
  ⟨h.mrk_dom, h.clr_cov, fun idx hi h2 => (h.rem_sound idx hi h2).elim
    (fun hm => Or.inl (hsub _ hm)) Or.inr⟩

private theorem minDfs_conf_cur_vars (h : FullHdr) (c mcl mcf t : BitVec 64) :
    (minDfsHdrUpd (h.set_conflicts c) mcl mcf t).cur_vars = h.cur_vars := by cases h; rfl

private theorem minDfs_conf_cur_level (h : FullHdr) (c mcl mcf t : BitVec 64) :
    (minDfsHdrUpd (h.set_conflicts c) mcl mcf t).cur_level = h.cur_level := by cases h; rfl

private theorem minDfs_conf_trail_end (h : FullHdr) (c mcl mcf t : BitVec 64) :
    (minDfsHdrUpd (h.set_conflicts c) mcl mcf t).trail_end = h.trail_end := by cases h; rfl

private theorem minDfs_conf_arena_len (h : FullHdr) (c mcl mcf t : BitVec 64) :
    (minDfsHdrUpd (h.set_conflicts c) mcl mcf t).arena_len = h.arena_len := by cases h; rfl

private theorem minDfs_conf_mcl (h : FullHdr) (c mcl mcf t : BitVec 64) :
    (minDfsHdrUpd (h.set_conflicts c) mcl mcf t).min_clr_len = mcl := by cases h; rfl

private theorem minDfs_conf_mcf (h : FullHdr) (c mcl mcf t : BitVec 64) :
    (minDfsHdrUpd (h.set_conflicts c) mcl mcf t).min_clr_full = mcf := by cases h; rfl

private theorem minDfs_conf_trailInv {F_cur} {h : FullHdr} {vals} {lvl rsns trl ar}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) (c mcl mcf t : BitVec 64) :
    MinTrailInv F_cur (minDfsHdrUpd (h.set_conflicts c) mcl mcf t) vals lvl rsns trl ar :=
  { arena := by
      rw [minDfs_conf_cur_vars, minDfs_conf_arena_len]; exact htr.arena
    cur_level_le := by
      rw [minDfs_conf_cur_level, minDfs_conf_trail_end]; exact htr.cur_level_le
    trail_lits_lt := by
      rw [minDfs_conf_trail_end, minDfs_conf_cur_vars]; exact htr.trail_lits_lt
    trail_vars_nodup := by
      rw [minDfs_conf_trail_end]; exact htr.trail_vars_nodup
    vals_neg_iff := by
      rw [minDfs_conf_cur_vars]; exact htr.vals_neg_iff
    trail_vals_true := by
      rw [minDfs_conf_trail_end]; exact htr.trail_vals_true
    vals_pos_on_trail := by
      rw [minDfs_conf_cur_vars, minDfs_conf_trail_end]; exact htr.vals_pos_on_trail
    vals_lvl_le := by
      rw [minDfs_conf_cur_vars, minDfs_conf_cur_level]; exact htr.vals_lvl_le
    vals_level0_sound := by
      rw [minDfs_conf_cur_vars]; exact htr.vals_level0_sound
    reason_inv_below := by
      rw [minDfs_conf_trail_end, minDfs_conf_cur_level, minDfs_conf_cur_vars, minDfs_conf_arena_len]
      exact htr.reason_inv_below }

public theorem minShrink_mark_step {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 mclr0 lvl rsns ws2 sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    {b : MinShrinkScratch} {orig_tlen i : Nat}
    (hb_len : b.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat) (hi_lt : i < orig_tlen)
    (hlits : ∀ k < orig_tlen,
      (b.tmp[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(b.tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
    (hmin_i : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      b.mcl.toNat b.mcf vals b.mrk b.mclr trl lvl rsns ar ((b.tmp.take i).map BitVec.toNat))
    (hno8_i : ∀ w < h.cur_vars.toNat, (b.mrk[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hab_i : ∀ w, h.cur_vars.toNat ≤ w → b.mrk[w]? = mrk0[w]?)
    (hdone_i : ∀ k < i, (b.mrk[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    {conf : BitVec 64} :
    let st := minDfsHdrUpd (h.set_conflicts conf) b.mcl b.mcf b.ticks
    let hi_arr : i < b.tmp.length := by
      have := hbds.cv_le; rw [hb_len.tmp_len]; omega
    let v := (b.tmp[i]'hi_arr >>> 1).toNat
    let h' := minMarkHdr st b.mrk v 2#8
    let mrk' := minMarkMrk st b.mrk v 2#8
    let mclr' := minMarkMclr st b.mrk b.mclr v 2#8
    v < h.cur_vars.toNat ∧
    mrk'.length = mrk0.length ∧ mclr'.length = mclr0.length ∧
    h'.min_clr_len.toNat ≤ h.max_vars.toNat ∧
    MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h'.min_clr_len.toNat h'.min_clr_full vals mrk' mclr' trl lvl rsns ar
      ((b.tmp.take (i + 1)).map BitVec.toNat) ∧
    (∀ w < h.cur_vars.toNat, (mrk'[w]?.getD 0#8 &&& 8#8) = 0#8) ∧
    (∀ w, h.cur_vars.toNat ≤ w → mrk'[w]? = mrk0[w]?) ∧
    (∀ k < i + 1, (mrk'[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) := by
  intro st hi_arr v h' mrk' mclr'
  have hcv := hbds.cv_le
  have hmv := hbds.mv_lt
  have hcv32 : h.cur_vars.toNat < 2 ^ 32 := by omega
  have hv_nat : v = (b.tmp[i]?.getD 0#32).toNat / 2 := by
    dsimp only [v]; rw [bv32_shr1_toNat, List.getElem?_eq_getElem hi_arr, Option.getD_some]
  have hl_spec := hlits i hi_lt
  have hv_lt : v < h.cur_vars.toNat := by rw [hv_nat]; omega
  have hmrk_cv : h.cur_vars.toNat ≤ b.mrk.length := by
    rw [hb_len.mrk_len]; exact le_trans hcv hbds.mrk_len
  have hmclr_cv : h.cur_vars.toNat ≤ b.mclr.length := by
    rw [hb_len.mclr_len]; exact le_trans hcv hbds.mclr_len
  have hlen_mrk : mrk'.length = mrk0.length :=
    (minMarkMrk_length st b.mrk v 2#8).trans hb_len.mrk_len
  have hlen_mclr : mclr'.length = mclr0.length :=
    (minMarkMclr_length st b.mrk b.mclr v 2#8).trans hb_len.mclr_len
  have hmcl_le : h'.min_clr_len.toNat ≤ h.max_vars.toNat :=
    minMarkHdr_min_clr_len_le (h := st) hb_len.mcl_le hcv b.mrk v 2#8
  have hmin_w : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      b.mcl.toNat b.mcf vals b.mrk b.mclr trl lvl rsns ar ((b.tmp.take (i + 1)).map BitVec.toNat) :=
    minMarkInv_weaken hmin_i fun l hl => by
      rw [List.mem_map] at hl ⊢; obtain ⟨x, hx, rfl⟩ := hl
      rw [List.take_succ_eq_append_getElem hi_arr]
      exact ⟨x, List.mem_append_left _ hx, rfl⟩
  have hl_mem : (b.tmp[i]?.getD 0#32).toNat ∈ (b.tmp.take (i + 1)).map BitVec.toNat := by
    rw [List.mem_map, List.take_succ_eq_append_getElem hi_arr]
    exact ⟨b.tmp[i]'hi_arr, List.mem_append_right _ (List.mem_singleton.mpr rfl), by
      rw [List.getElem?_eq_getElem hi_arr, Option.getD_some]⟩
  have hstep_b := minMarkStep_bit8_mono2 (h := st) hmrk_cv hv_lt (Or.inl rfl) (hno8_i v hv_lt)
  have hst_cv : st.cur_vars = h.cur_vars := minDfs_conf_cur_vars h conf b.mcl b.mcf b.ticks
  have hst_cl : st.cur_level = h.cur_level := minDfs_conf_cur_level h conf b.mcl b.mcf b.ticks
  have hst_te : st.trail_end = h.trail_end := minDfs_conf_trail_end h conf b.mcl b.mcf b.ticks
  have hst_al : st.arena_len = h.arena_len := minDfs_conf_arena_len h conf b.mcl b.mcf b.ticks
  have hst_mcl : st.min_clr_len = b.mcl := minDfs_conf_mcl h conf b.mcl b.mcf b.ticks
  have hst_mcf : st.min_clr_full = b.mcf := minDfs_conf_mcf h conf b.mcl b.mcf b.ticks
  have htr_st : MinTrailInv F_cur st vals lvl rsns trl ar :=
    minDfs_conf_trailInv htr conf b.mcl b.mcf b.ticks
  have hmin' : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h'.min_clr_len.toNat h'.min_clr_full vals mrk' mclr' trl lvl rsns ar
      ((b.tmp.take (i + 1)).map BitVec.toNat) := by
    have hstep_m := minMarkInv_step_keep (h := st) (hst_cv ▸ hcv32) (hst_cv ▸ hmrk_cv)
      (hst_cv ▸ hmclr_cv) htr_st
      (by simpa only [hst_cv, hst_cl, hst_te, hst_al, hst_mcl, hst_mcf] using hmin_w)
      (l := (b.tmp[i]?.getD 0#32).toNat) (hst_cv ▸ hl_spec.1) hl_mem hl_spec.2 (hno8_i _ (by omega))
    rw [hst_cv, hst_cl, hst_te, hst_al] at hstep_m
    dsimp only [h', mrk', mclr']; rw [hv_nat]; exact hstep_m
  have hno8' : ∀ w < h.cur_vars.toNat, (mrk'[w]?.getD 0#8 &&& 8#8) = 0#8 := fun w hw => by
    rw [hstep_b.1 w hw]; exact hno8_i w hw
  have hab' : ∀ w, h.cur_vars.toNat ≤ w → mrk'[w]? = mrk0[w]? := fun w hw =>
    (minMarkStep_mrk_above (h := st) hv_lt 2#8 w hw).trans (hab_i w hw)
  have hdone' : ∀ k < i + 1,
      (mrk'[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
    intro k hk
    by_cases hki : k = i
    · subst k; rw [← hv_nat]
      dsimp only [mrk', minMarkMrk]
      by_cases hc : st.cur_vars.toNat ≤ v ∨ (b.mrk[v]?.getD 0#8 &&& 2#8) ≠ 0#8
      · simp only [hc, ↓reduceIte]
        exact hc.resolve_left (Nat.not_le.mpr (hst_cv ▸ hv_lt))
      · simp only [hc, ↓reduceIte]; rw [List.getElem?_set_self (by omega), Option.getD_some]
        exact bv8_and2_of_or2 _
    · have hklt : (b.tmp[k]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
        have := (hlits k (by omega)).1; omega
      exact hstep_b.2 _ hklt (hdone_i k (by omega))
  exact ⟨hv_lt, hlen_mrk, hlen_mclr, hmcl_le, hmin', hno8', hab', hdone'⟩

/-! ## 3. Grouping, Block-Shrink, & DFS Step Helpers -/

public structure MinShrinkLoopInv (F_cur : List (List Nat)) (h : FullHdr)
    (vals mrk0 : List (BitVec 8))
    (tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32))
    (orig_tlen beg : Nat) (b : MinShrinkScratch) : Prop where
  beg_ge1 : 1 ≤ beg
  beg_le : beg ≤ orig_tlen
  len : b.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10
  tmp0_eq : b.tmp[0]? = tmp_s[0]?
  tail_eq : ∀ j, beg ≤ j → j < orig_tlen → b.tmp[j]? = tmp_s[j]?
  kept_lits : ∀ k < orig_tlen, b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    let l := (b.tmp[k]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
    (b.mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8
  kept_lvls : ∀ k, 1 ≤ k → k < orig_tlen → b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    let lv := (lvl[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
    0 < lv ∧ lv < h.cur_level.toNat
  kept_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
    b.tmp[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    b.tmp[j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (lvl[(b.tmp[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
    (lvl[(b.tmp[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
  beg_bd : beg < orig_tlen → ∀ k, 1 ≤ k → k < beg →
    b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (lvl[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
    (lvl[(tmp_s[beg]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
  nodup : ((activeTmpLits b.tmp orig_tlen).map (· / 2)).Nodup
  min_inv : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
    b.mcl.toNat b.mcf vals b.mrk b.mclr trl lvl rsns ar (activeTmpLits b.tmp orig_tlen)
  ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits b.tmp orig_tlen))
  no8 : ∀ w < h.cur_vars.toNat, (b.mrk[w]?.getD 0#8 &&& 8#8) = 0#8
  mrk_above : ∀ w, h.cur_vars.toNat ≤ w → b.mrk[w]? = mrk0[w]?

public theorem minShrink_block_step {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen beg end_b : Nat} {blvl : BitVec 32} {b b' : MinShrinkScratch}
    (hinv : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen beg b)
    (hbeg_end : beg < end_b) (hend_le : end_b ≤ orig_tlen)
    (hs0_lvl : (lvl[(tmp_s[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hs_lvls : ∀ k, 1 ≤ k → k < orig_tlen →
      0 < (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hs_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
      (lvl[(tmp_s[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hblk_lvl : ∀ j, beg ≤ j → j < end_b →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hend_strict : end_b < orig_tlen →
      blvl.toNat < (lvl[(tmp_s[end_b]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hlen' : b'.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10)
    (hmin' : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      b'.mcl.toNat b'.mcf vals b'.mrk b'.mclr trl lvl rsns ar (activeTmpLits b'.tmp orig_tlen))
    (hab' : ∀ w, h.cur_vars.toNat ≤ w → b'.mrk[w]? = b.mrk[w]?)
    (hno8' : ∀ w < h.cur_vars.toNat, (b'.mrk[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hout : ∀ k < orig_tlen, (k < beg ∨ end_b ≤ k) → b'.tmp[k]? = b.tmp[k]?)
    (hin_lvl : ∀ k, beg ≤ k → k < end_b → b'.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(b'.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hin_nodup : ((activeTmpLits b.tmp orig_tlen).map (· / 2)).Nodup →
      (∀ k < orig_tlen, (k < beg ∨ end_b ≤ k) →
        b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        (lvl[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≠ blvl.toNat) →
      ((activeTmpLits b'.tmp orig_tlen).map (· / 2)).Nodup)
    (hEnt_impl : (cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits b.tmp orig_tlen)) →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits b'.tmp orig_tlen)))
    (hkept' : ∀ k < orig_tlen, b'.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (b'.tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (b'.mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) :
    MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen end_b b' := by
  have hbeg_ge1 := hinv.beg_ge1
  have hbeg_lv := hblk_lvl beg (le_refl _) hbeg_end
  have hbeg_rng := hs_lvls beg hbeg_ge1 (by omega)
  have hother_ne : ∀ k < orig_tlen, (k < beg ∨ end_b ≤ k) →
      b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≠ blvl.toNat := by
    intro k hk hkb hne
    by_cases hk0 : k = 0
    · subst k
      have hlv0 : (lvl[(b.tmp[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
          h.cur_level.toNat := by simp only [hinv.tmp0_eq]; exact hs0_lvl
      omega
    · rcases hkb with hlt_b | hge_e
      · have := hinv.beg_bd (by omega) k (by omega) hlt_b hne; omega
      · have hk_eq := hinv.tail_eq k (by omega) hk
        have hs := hend_strict (by omega)
        have hle := hs_sorted end_b k (by omega) hge_e hk
        simp only [hk_eq]; omega
  have h0_eq' : b'.tmp[0]? = tmp_s[0]? :=
    (hout 0 (by omega) (Or.inl (by omega))).trans hinv.tmp0_eq
  have htail' : ∀ j, end_b ≤ j → j < orig_tlen → b'.tmp[j]? = tmp_s[j]? := fun j hj1 hj2 =>
    (hout j hj2 (Or.inr hj1)).trans (hinv.tail_eq j (by omega) hj2)
  have hlvl_fn' : ∀ k, 1 ≤ k → k < orig_tlen → b'.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let lv := (lvl[(b'.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
      0 < lv ∧ lv < h.cur_level.toNat := by
    intro k hk1 hk2 hne
    by_cases hkb : beg ≤ k ∧ k < end_b
    · rw [hin_lvl k hkb.1 hkb.2 hne]; rw [← hbeg_lv]; exact hbeg_rng
    · have hk_eq := hout k hk2 (by omega)
      simp only [hk_eq] at hne ⊢
      exact hinv.kept_lvls k hk1 hk2 hne
  have hsort' : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
      b'.tmp[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      b'.tmp[j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(b'.tmp[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(b'.tmp[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
    intro i j hi1 hij hj hni hnj
    by_cases hi_b : i < beg
    · have hi_eq := hout i (by omega) (Or.inl hi_b)
      have hli := hinv.beg_bd (by omega) i hi1 hi_b (by rwa [← hi_eq])
      by_cases hj_b : j < beg
      · have hj_eq := hout j hj (Or.inl hj_b)
        simp only [hi_eq, hj_eq]
        exact hinv.kept_sorted i j hi1 hij hj (by rwa [← hi_eq]) (by rwa [← hj_eq])
      · by_cases hj_e : j < end_b
        · rw [hin_lvl j (by omega) hj_e hnj]; simp only [hi_eq]; omega
        · have hj_eq := htail' j (by omega) hj
          have hs := hend_strict (by omega)
          have hle := hs_sorted end_b j (by omega) (by omega) hj
          simp only [hi_eq, hj_eq]; omega
    · by_cases hi_e : i < end_b
      · rw [hin_lvl i (by omega) hi_e hni]
        by_cases hj_e : j < end_b
        · rw [hin_lvl j (by omega) hj_e hnj]; exact le_refl _
        · have hj_eq := htail' j (by omega) hj
          have hs := hend_strict (by omega)
          have hle := hs_sorted end_b j (by omega) (by omega) hj
          simp only [hj_eq]; omega
      · have hi_eq := htail' i (by omega) (by omega)
        have hj_eq := htail' j (by omega) hj
        simp only [hi_eq, hj_eq]; exact hs_sorted i j hi1 hij hj
  have hbd' : end_b < orig_tlen → ∀ k, 1 ≤ k → k < end_b →
      b'.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(b'.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
      (lvl[(tmp_s[end_b]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
    intro he k hk1 hk2 hnk
    have hs := hend_strict he
    by_cases hk_b : k < beg
    · have hk_eq := hout k (by omega) (Or.inl hk_b)
      have hli := hinv.beg_bd (by omega) k hk1 hk_b (by rwa [← hk_eq])
      simp only [hk_eq]; omega
    · rw [hin_lvl k (by omega) hk2 hnk]; exact hs
  exact ⟨by omega, hend_le, hlen', h0_eq', htail', hkept', hlvl_fn', hsort', hbd',
    hin_nodup hinv.nodup hother_ne, hmin', hEnt_impl hinv.ent, hno8',
    fun w hw' => (hab' w hw').trans (hinv.mrk_above w hw')⟩

public theorem minShrink_block_no_shrink {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen beg end_b : Nat} {blvl : BitVec 32} {b : MinShrinkScratch}
    (hinv : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen beg b)
    (hbeg_end : beg < end_b) (hend_le : end_b ≤ orig_tlen)
    (hs0_lvl : (lvl[(tmp_s[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hs_lvls : ∀ k, 1 ≤ k → k < orig_tlen →
      0 < (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hs_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
      (lvl[(tmp_s[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hblk_lvl : ∀ j, beg ≤ j → j < end_b →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hend_strict : end_b < orig_tlen →
      blvl.toNat < (lvl[(tmp_s[end_b]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) :
    MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen end_b b :=
  minShrink_block_step hinv hbeg_end hend_le hs0_lvl hs_lvls hs_sorted hblk_lvl
    hend_strict hinv.len hinv.min_inv (fun _ _ => rfl) hinv.no8 (fun _ _ _ => rfl)
    (fun k hk1 hk2 _ => by rw [hinv.tail_eq k hk1 (by omega)]; exact hblk_lvl k hk1 hk2)
    (fun h' _ => h') (fun hent' => hent') hinv.kept_lits

public structure MinDfsLoopInv (F_cur : List (List Nat)) (h : FullHdr)
    (vals mrk0 : List (BitVec 8))
    (tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32))
    (orig_tlen : Nat) (blvl : BitVec 32) (beg end_b mk2 : Nat)
    (b : MinShrinkScratch) : Prop where
  beg_ge1 : 1 ≤ beg
  beg_mk : beg ≤ mk2
  mk_end : mk2 ≤ end_b
  end_le : end_b ≤ orig_tlen
  len : b.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10
  tmp0_eq : b.tmp[0]? = tmp_s[0]?
  tail_eq : ∀ j, mk2 ≤ j → j < orig_tlen → b.tmp[j]? = tmp_s[j]?
  kept_lits : ∀ k < orig_tlen, b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    let l := (b.tmp[k]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
    (b.mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8
  kept_lvls : ∀ k, 1 ≤ k → k < orig_tlen → b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    let lv := (lvl[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
    0 < lv ∧ lv < h.cur_level.toNat
  kept_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
    b.tmp[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    b.tmp[j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (lvl[(b.tmp[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
    (lvl[(b.tmp[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
  beg_bd : ∀ k, 1 ≤ k → k < beg → b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (lvl[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < blvl.toNat
  blk_lvl : ∀ k, beg ≤ k → k < mk2 → b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (lvl[(b.tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat
  nodup : ((activeTmpLits b.tmp orig_tlen).map (· / 2)).Nodup
  min_inv : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
    b.mcl.toNat b.mcf vals b.mrk b.mclr trl lvl rsns ar (activeTmpLits b.tmp orig_tlen)
  ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits b.tmp orig_tlen))
  no8 : ∀ w < h.cur_vars.toNat, (b.mrk[w]?.getD 0#8 &&& 8#8) = 0#8
  mrk_above : ∀ w, h.cur_vars.toNat ≤ w → b.mrk[w]? = mrk0[w]?

public theorem minDfs_init {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen beg end_b : Nat} {blvl : BitVec 32} {b : MinShrinkScratch}
    (hinv : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen beg b)
    (hbeg_end : beg < end_b) (hend_le : end_b ≤ orig_tlen)
    (hblk_lvl : ∀ j, beg ≤ j → j < end_b →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat) :
    MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg end_b beg b := by
  have hbeg_l := hblk_lvl beg (le_refl _) hbeg_end
  refine ⟨hinv.beg_ge1, le_refl _, Nat.le_of_lt hbeg_end, hend_le, hinv.len, hinv.tmp0_eq,
    hinv.tail_eq, hinv.kept_lits, hinv.kept_lvls, hinv.kept_sorted, ?_,
    fun _ h1 h2 => absurd h1 (by omega), hinv.nodup, hinv.min_inv, hinv.ent, hinv.no8,
    hinv.mrk_above⟩
  intro k hk1 hk2 hne
  rw [← hbeg_l]
  exact hinv.beg_bd (by omega) k hk1 hk2 hne

public theorem minDfs_step_false {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 mrk' : List (BitVec 8)}
    {tmp0 tmp_s mclr0 mclr' lvl rsns sstk0 wsort0 wsort' ar trl ws10 : List (BitVec 32)}
    {orig_tlen beg end_b mk2 : Nat} {blvl : BitVec 32} {b : MinShrinkScratch}
    {mcl' mcf' ticks' : BitVec 64}
    (hinv : MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg end_b mk2 b)
    (hmk_end : mk2 < end_b)
    (hblk_lvl : ∀ j, beg ≤ j → j < end_b →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hmrk_len' : mrk'.length = b.mrk.length) (hmclr_len' : mclr'.length = b.mclr.length)
    (hmcl_le' : mcl'.toNat ≤ h.max_vars.toNat) (hw_len' : wsort'.length = b.wsort.length)
    (hm2' : ∀ w < h.cur_vars.toNat,
      (b.mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hbit8' : ∀ w < h.cur_vars.toNat,
      (mrk'[w]?.getD 0#8 &&& 8#8) = (b.mrk[w]?.getD 0#8 &&& 8#8))
    (hab' : ∀ w, h.cur_vars.toNat ≤ w → mrk'[w]? = b.mrk[w]?)
    (hmin' : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar (activeTmpLits b.tmp orig_tlen)) :
    MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg end_b (mk2 + 1)
      { b with
        mrk := mrk', mclr := mclr', wsort := wsort', mcl := mcl', mcf := mcf',
        ticks := ticks' } := by
  have hbm := hinv.beg_mk
  have hel := hinv.end_le
  have hlen' : MinShrinkScratch.LengthsOk
      { b with
        mrk := mrk', mclr := mclr', wsort := wsort', mcl := mcl', mcf := mcf',
        ticks := ticks' } h tmp0 mrk0 mclr0 sstk0 wsort0 ws10 :=
    { hinv.len with
      mrk_len := hmrk_len'.trans hinv.len.mrk_len
      mclr_len := hmclr_len'.trans hinv.len.mclr_len
      mcl_le := hmcl_le'
      wsort_len := hw_len'.trans hinv.len.wsort_len }
  refine ⟨hinv.beg_ge1, by omega, by omega, hel, hlen', hinv.tmp0_eq,
    fun j hj1 hj2 => hinv.tail_eq j (by omega) hj2, ?_, hinv.kept_lvls, hinv.kept_sorted,
    hinv.beg_bd, ?_, hinv.nodup, hmin', hinv.ent,
    fun w hw' => by rw [hbit8' w hw', hinv.no8 w hw'],
    fun w hw' => (hab' w hw').trans (hinv.mrk_above w hw')⟩
  · intro k hk hne
    dsimp only at hne ⊢
    obtain ⟨h1, h2, h3⟩ := hinv.kept_lits k hk hne
    exact ⟨h1, h2, hm2' _ (by omega) h3⟩
  · intro k hk1 hk2 hne
    by_cases hkm : k = mk2
    · subst k
      rw [hinv.tail_eq mk2 (le_refl _) (by omega)]
      exact hblk_lvl mk2 hk1 hmk_end
    · exact hinv.blk_lvl k hk1 (by omega) hne

public theorem minDfs_step_true {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 mrk' : List (BitVec 8)}
    {tmp0 tmp_s mclr0 mclr' lvl rsns sstk0 wsort0 wsort' ar trl ws10 : List (BitVec 32)}
    {orig_tlen beg end_b mk2 : Nat} {blvl : BitVec 32} {b : MinShrinkScratch}
    {mcl' mcf' ticks' : BitVec 64}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hinv : MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg end_b mk2 b)
    (hmk_end : mk2 < end_b)
    (hmrk_len' : mrk'.length = b.mrk.length) (hmclr_len' : mclr'.length = b.mclr.length)
    (hmcl_le' : mcl'.toNat ≤ h.max_vars.toNat) (hw_len' : wsort'.length = b.wsort.length)
    (hm2' : ∀ w < h.cur_vars.toNat,
      (b.mrk[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[w]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hbit8' : ∀ w < h.cur_vars.toNat,
      (mrk'[w]?.getD 0#8 &&& 8#8) = (b.mrk[w]?.getD 0#8 &&& 8#8))
    (hab' : ∀ w, h.cur_vars.toNat ≤ w → mrk'[w]? = b.mrk[w]?)
    (hroot_min : ∀ keep',
      (∀ l ∈ activeTmpLits b.tmp orig_tlen,
        l = (b.tmp[mk2]?.getD 0#32).toNat ∨ l ∈ keep') →
      MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
        mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar keep') :
    let tmp' := b.tmp.set mk2 0xFFFFFFFF#32
    MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg end_b (mk2 + 1)
      { b with
        tmp := tmp', mrk := mrk', mclr := mclr', wsort := wsort', mcl := mcl', mcf := mcf',
        ticks := ticks' } := by
  intro tmp'
  let b' : MinShrinkScratch := { b with
    tmp := tmp', mrk := mrk', mclr := mclr', wsort := wsort', mcl := mcl', mcf := mcf',
    ticks := ticks' }
  have hb1 := hinv.beg_ge1
  have hbm := hinv.beg_mk
  have hel := hinv.end_le
  have htl := hinv.len.tmp_len
  have hmk2_len : mk2 < b.tmp.length := by rw [htl]; omega
  have ht' : tmp'.length = tmp0.length := by simp [tmp', htl]
  have hlen' : b'.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10 :=
    { tmp_len := ht'
      mrk_len := hmrk_len'.trans hinv.len.mrk_len
      mclr_len := hmclr_len'.trans hinv.len.mclr_len
      mcl_le := hmcl_le'
      sstk_len := hinv.len.sstk_len
      wsort_len := hw_len'.trans hinv.len.wsort_len
      ws1_len := hinv.len.ws1_len }
  have hkeep_sub : ∀ l ∈ activeTmpLits b.tmp orig_tlen,
      l = (b.tmp[mk2]?.getD 0#32).toNat ∨ l ∈ activeTmpLits tmp' orig_tlen := by
    intro l hl
    dsimp only [activeTmpLits] at hl ⊢
    rw [mem_filter_map_toNat_take] at hl ⊢
    obtain ⟨k, hk, bv, hkb, hne, rfl⟩ := hl
    by_cases hkm : k = mk2
    · left; subst k; rw [hkb, Option.getD_some]
    · right; refine ⟨k, by rw [ht']; rw [htl] at hk; exact hk, bv, ?_, hne, rfl⟩
      dsimp only [tmp']; rw [List.getElem?_set_ne (Ne.symm hkm)]; exact hkb
  have hmin' : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar (activeTmpLits tmp' orig_tlen) :=
    hroot_min _ hkeep_sub
  have hkept' : ∀ k < orig_tlen, tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp'[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk'[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
    intro k hk hne
    have hkm : k ≠ mk2 := fun h' => by
      subst k; dsimp only [tmp'] at hne
      rw [List.getElem?_set_self (by rw [htl]; omega), Option.getD_some] at hne
      exact hne rfl
    have hkeq : tmp'[k]? = b.tmp[k]? := List.getElem?_set_ne (Ne.symm hkm)
    simp only [hkeq] at hne ⊢
    obtain ⟨h1, h2, h3⟩ := hinv.kept_lits k hk hne
    exact ⟨h1, h2, hm2' _ (by omega) h3⟩
  have hEnt' : (cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits tmp' orig_tlen)) := by
    refine minMark_entails htr hmin' hinv.ent fun l hl => ?_
    dsimp only [activeTmpLits] at hl; rw [mem_filter_map_toNat_take] at hl
    obtain ⟨k, hk, bv, hkb, hne, rfl⟩ := hl
    have hk_o : k < orig_tlen := by omega
    obtain ⟨h1, h2, h3⟩ := hinv.kept_lits k hk_o (by rw [hkb, Option.getD_some]; exact hne)
    have hb_eq : (b.tmp[k]?.getD 0#32).toNat = bv.toNat := by rw [hkb, Option.getD_some]
    rw [hb_eq] at h1 h2 h3
    exact ⟨h1, h2, Or.inr (hm2' _ (by omega) h3)⟩
  have hnd' : ((activeTmpLits tmp' orig_tlen).map (· / 2)).Nodup := by
    have hnd0 := hinv.nodup
    dsimp only [activeTmpLits] at hnd0 ⊢
    rw [List.map_map] at hnd0 ⊢
    have hcomp : ((fun x : Nat => x / 2) ∘ BitVec.toNat) = fun x : BitVec 32 => x.toNat / 2 := rfl
    rw [hcomp] at hnd0 ⊢
    exact nodup_filter_set_sent (by rw [htl]; omega) (by omega) hnd0
  refine ⟨hb1, by omega, by omega, hel, hlen', ?_, fun j hj1 hj2 => ?_, hkept',
    fun k hk1 hk2 hne => ?_, fun i j hi1 hij hj hni hnj => ?_, fun k hk1 hk2 hne => ?_,
    fun k hk1 hk2 hne => ?_, hnd', hmin', hEnt',
    fun w hw' => by rw [hbit8' w hw', hinv.no8 w hw'],
    fun w hw' => (hab' w hw').trans (hinv.mrk_above w hw')⟩
  · dsimp only [b', tmp']; rw [List.getElem?_set_ne (by omega)]; exact hinv.tmp0_eq
  · dsimp only [b', tmp']; rw [List.getElem?_set_ne (by omega)]; exact hinv.tail_eq j (by omega) hj2
  · have hkm : k ≠ mk2 := fun h' => by
      subst k; dsimp only [b'] at hne; simp [tmp', List.getElem?_set_self hmk2_len] at hne
    have hkeq : tmp'[k]? = b.tmp[k]? := List.getElem?_set_ne (Ne.symm hkm)
    dsimp only [b'] at hne ⊢; simp only [hkeq] at hne ⊢; exact hinv.kept_lvls k hk1 hk2 hne
  · have him : i ≠ mk2 := fun h' => by
      subst i; dsimp only [b'] at hni; simp [tmp', List.getElem?_set_self hmk2_len] at hni
    have hjm : j ≠ mk2 := fun h' => by
      subst j; dsimp only [b'] at hnj; simp [tmp', List.getElem?_set_self hmk2_len] at hnj
    have hieq : tmp'[i]? = b.tmp[i]? := List.getElem?_set_ne (Ne.symm him)
    have hjeq : tmp'[j]? = b.tmp[j]? := List.getElem?_set_ne (Ne.symm hjm)
    dsimp only [b'] at hni hnj ⊢; simp only [hieq, hjeq] at hni hnj ⊢
    exact hinv.kept_sorted i j hi1 hij hj hni hnj
  · have hkm : k ≠ mk2 := by omega
    have hkeq : tmp'[k]? = b.tmp[k]? := List.getElem?_set_ne (Ne.symm hkm)
    dsimp only [b'] at hne ⊢; simp only [hkeq] at hne ⊢; exact hinv.beg_bd k hk1 hk2 hne
  · have hkm : k ≠ mk2 := fun h' => by
      subst k; dsimp only [b'] at hne; simp [tmp', List.getElem?_set_self hmk2_len] at hne
    have hkeq : tmp'[k]? = b.tmp[k]? := List.getElem?_set_ne (Ne.symm hkm)
    dsimp only [b'] at hne ⊢; simp only [hkeq] at hne ⊢; exact hinv.blk_lvl k hk1 (by omega) hne

public theorem minDfs_to_loop {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen beg end_b : Nat} {blvl : BitVec 32} {b : MinShrinkScratch}
    (hinv : MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg end_b end_b b)
    (hend_strict : end_b < orig_tlen →
      blvl.toNat < (lvl[(tmp_s[end_b]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) :
    MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen end_b b := by
  have hb1 := hinv.beg_ge1
  have hbm := hinv.beg_mk
  refine ⟨by omega, hinv.end_le, hinv.len, hinv.tmp0_eq, hinv.tail_eq, hinv.kept_lits,
    hinv.kept_lvls, hinv.kept_sorted, ?_, hinv.nodup, hinv.min_inv, hinv.ent, hinv.no8,
    hinv.mrk_above⟩
  intro he k hk1 hk2 hne
  have hs := hend_strict he
  by_cases hkb : k < beg
  · have := hinv.beg_bd k hk1 hkb hne; omega
  · have := hinv.blk_lvl k (by omega) hk2 hne; omega

/-! ## 4. Compaction, Mark Clearing, & Reversal Output Helpers -/

public structure MinCompactInv (h : FullHdr) (vals : List (BitVec 8))
    (lvl tmp0 tmp_s tmp_f tmp_c : List (BitVec 32)) (orig_tlen keep k : Nat) : Prop where
  keep_ge1 : 1 ≤ keep
  keep_le : keep ≤ k
  k_le : k ≤ orig_tlen
  tmp_len : tmp_c.length = tmp0.length
  tmp0_eq : tmp_c[0]? = tmp_s[0]?
  prefix_eq : tmp_c.take keep = (tmp_f.take k).filter (· ≠ 0xFFFFFFFF#32)
  tail_eq : ∀ j, k ≤ j → j < orig_tlen → tmp_c[j]? = tmp_f[j]?
  elem_ok : ∀ j, 1 ≤ j → j < keep →
    let l := (tmp_c[j]?.getD 0#32).toNat
    let lv := (lvl[l / 2]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧ 0 < lv ∧ lv < h.cur_level.toNat

public theorem minCompact_init {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {b : MinShrinkScratch}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hot_pos : 1 ≤ orig_tlen) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hs_nosent0 : tmp_s[0]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hshrink : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen orig_tlen b) :
    MinCompactInv h vals lvl tmp0 tmp_s b.tmp b.tmp orig_tlen 1 1 := by
  refine ⟨le_refl _, le_refl _, hot_pos, hshrink.len.tmp_len, hshrink.tmp0_eq, ?_,
    fun _ _ _ => rfl, fun _ h1 h2 => absurd h1 (by omega)⟩
  symm
  refine minShrink_take_filter_no_sent (by rw [hshrink.len.tmp_len]; omega) fun j hj => ?_
  have hj0 : j = 0 := by omega
  subst j; rw [hshrink.tmp0_eq]; exact hs_nosent0

public theorem minCompact_step_skip {h : FullHdr} {vals : List (BitVec 8)}
    {lvl tmp0 tmp_s tmp_f tmp_c : List (BitVec 32)} {orig_tlen keep k : Nat}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hcinv : MinCompactInv h vals lvl tmp0 tmp_s tmp_f tmp_c orig_tlen keep k)
    (hk_lt : k < orig_tlen) (htf_len : tmp_f.length = tmp0.length)
    (hskip : tmp_c[k]?.getD 0#32 = 0xFFFFFFFF#32) :
    MinCompactInv h vals lvl tmp0 tmp_s tmp_f tmp_c orig_tlen keep (k + 1) := by
  have hk_ge := hcinv.keep_ge1
  have hkl := hcinv.keep_le
  have hk_f : k < tmp_f.length := by rw [htf_len]; omega
  have hce : tmp_c[k]? = tmp_f[k]? := hcinv.tail_eq k (le_refl _) hk_lt
  have hfe : tmp_f[k] = 0xFFFFFFFF#32 := by
    have := hce ▸ hskip
    rwa [List.getElem?_eq_getElem hk_f, Option.getD_some] at this
  refine ⟨hk_ge, by omega, by omega, hcinv.tmp_len, hcinv.tmp0_eq, ?_,
    fun j hj1 hj2 => hcinv.tail_eq j (by omega) hj2, hcinv.elem_ok⟩
  rw [hcinv.prefix_eq, List.take_succ_eq_append_getElem hk_f, List.filter_append, hfe]
  simp

public theorem minCompact_step_keep {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s tmp_c mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen keep k : Nat} {b : MinShrinkScratch}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hshrink : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen orig_tlen b)
    (hcinv : MinCompactInv h vals lvl tmp0 tmp_s b.tmp tmp_c orig_tlen keep k)
    (hk_lt : k < orig_tlen) (hkeep_ne : tmp_c[k]?.getD 0#32 ≠ 0xFFFFFFFF#32) :
    let v := tmp_c[k]?.getD 0#32
    let tmp' := tmp_c.set keep v
    MinCompactInv h vals lvl tmp0 tmp_s b.tmp tmp' orig_tlen (keep + 1) (k + 1) := by
  intro v tmp'
  have hk_ge := hcinv.keep_ge1
  have hkl := hcinv.keep_le
  have htf := hshrink.len.tmp_len
  have htc := hcinv.tmp_len
  have hk_f : k < b.tmp.length := by rw [htf]; omega
  have hkeep_c : keep < tmp_c.length := by rw [htc]; omega
  have htc' : tmp'.length = tmp0.length := by simp [tmp', htc]
  have hce : tmp_c[k]? = b.tmp[k]? := hcinv.tail_eq k (le_refl _) hk_lt
  have hvf : v = b.tmp[k]'hk_f := by
    dsimp only [v]; rw [hce, List.getElem?_eq_getElem hk_f, Option.getD_some]
  have hv_ne : b.tmp[k]'hk_f ≠ 0xFFFFFFFF#32 := by rwa [← hvf]
  have hpref : tmp'.take (keep + 1) = (b.tmp.take (k + 1)).filter (· ≠ 0xFFFFFFFF#32) := by
    rw [List.take_succ_eq_append_getElem (by rw [htc']; omega)]
    rw [List.take_succ_eq_append_getElem hk_f, List.filter_append]
    have hfilt1 : [b.tmp[k]'hk_f].filter (· ≠ 0xFFFFFFFF#32) = [v] := by simp [hv_ne, hvf]
    have htake_k : tmp'.take keep = tmp_c.take keep := by
      apply List.ext_getElem
      · simp [htc', htc]
      · intro j hj1 _
        have hjk : j < keep := Nat.lt_of_lt_of_le hj1 (List.length_take_le _ _)
        dsimp only [tmp']
        rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by omega)]
    have hget_k : tmp'[keep]'(by rw [htc']; omega) = v := by
      dsimp only [tmp']; exact List.getElem_set_self (by rw [List.length_set]; exact hkeep_c)
    rw [htake_k, hget_k, hcinv.prefix_eq, hfilt1]
  refine ⟨by omega, by omega, by omega, htc', ?_, hpref, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_⟩
  · dsimp only [tmp']; rw [List.getElem?_set_ne (by omega)]; exact hcinv.tmp0_eq
  · dsimp only [tmp']; rw [List.getElem?_set_ne (by omega)]; exact hcinv.tail_eq j (by omega) hj2
  · by_cases hjk : j = keep
    · subst j
      have hj_eq : tmp'[keep]? = b.tmp[k]? := by
        dsimp only [tmp']
        rw [List.getElem?_set_self hkeep_c, List.getElem?_eq_getElem hk_f, hvf]
      have hf_ne : b.tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
        rw [List.getElem?_eq_getElem hk_f, Option.getD_some]; exact hv_ne
      obtain ⟨h1, h2, _⟩ := hshrink.kept_lits k hk_lt hf_ne
      obtain ⟨h3, h4⟩ := hshrink.kept_lvls k (by omega) hk_lt hf_ne
      simp only [hj_eq]; exact ⟨h1, h2, h3, h4⟩
    · have hj_eq : tmp'[j]? = tmp_c[j]? := List.getElem?_set_ne (Ne.symm hjk)
      simp only [hj_eq]; exact hcinv.elem_ok j hj1 (by omega)

public structure MinTmpOutInv (F_cur : List (List Nat)) (h : FullHdr)
    (vals : List (BitVec 8)) (lvl tmp0 : List (BitVec 32))
    (orig_tlen keep : Nat) (tmp1 : List (BitVec 32)) : Prop where
  keep_ge1 : 1 ≤ keep
  keep_le : keep ≤ orig_tlen
  tmp_len : tmp1.length = tmp0.length
  tmp0_eq : tmp1[0]? = tmp0[0]?
  nodup : ((tmp1.take keep).map fun x => x.toNat / 2).Nodup
  ent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp1.take keep).map BitVec.toNat))
  elem_ok : ∀ j, 1 ≤ j → j < keep →
    let l := (tmp1[j]?.getD 0#32).toNat
    let lv := (lvl[l / 2]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧ 0 < lv ∧ lv < h.cur_level.toNat

public theorem minShrink_compact_to_out {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s tmp_c mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen keep : Nat} {b : MinShrinkScratch}
    (hs_0eq : tmp_s[0]? = tmp0[0]?)
    (hshrink : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen orig_tlen b)
    (hcinv : MinCompactInv h vals lvl tmp0 tmp_s b.tmp tmp_c orig_tlen keep orig_tlen) :
    MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp_c := by
  have hnd := hshrink.nodup
  have hent := hshrink.ent
  dsimp only [activeTmpLits] at hnd hent
  rw [List.map_map] at hnd
  have hcomp : ((fun x : Nat => x / 2) ∘ BitVec.toNat) = fun x : BitVec 32 => x.toNat / 2 := rfl
  rw [hcomp, ← hcinv.prefix_eq] at hnd
  rw [← hcinv.prefix_eq] at hent
  exact ⟨hcinv.keep_ge1, Nat.le_trans hcinv.keep_le hcinv.k_le, hcinv.tmp_len,
    hcinv.tmp0_eq.trans hs_0eq, hnd, hent, hcinv.elem_ok⟩

public theorem minTmpOutInv_swap {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl tmp0 tmp1 : List (BitVec 32)}
    {orig_tlen keep lo hi : Nat}
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hout : MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp1)
    (hlo : 1 ≤ lo) (hlohi : lo < hi) (hhi : hi < keep) :
    let tmp' := (tmp1.set lo (tmp1[hi]?.getD 0#32)).set hi (tmp1[lo]?.getD 0#32)
    MinTmpOutInv F_cur h vals lvl tmp0 orig_tlen keep tmp' := by
  intro tmp'
  have hkeep_len : keep ≤ tmp1.length := by rw [hout.tmp_len]; have := hout.keep_le; omega
  have hhi_len : hi < tmp1.length := by omega
  have hlo_len : lo < tmp1.length := by omega
  have ht' : tmp'.length = tmp0.length := by simp [tmp', hout.tmp_len]
  have htake_eq : tmp'.take keep =
      (((tmp1.take keep).set lo ((tmp1.take keep)[hi]'(by rw [List.length_take]; omega))).set
        hi ((tmp1.take keep)[lo]'(by rw [List.length_take]; omega))) := by
    apply List.ext_getElem
    · simp [tmp', ht', hout.tmp_len]
    · intro j hj1 _
      simp only [List.length_take] at hj1
      have hj_k : j < keep := by omega
      simp only [tmp', List.getElem_take]
      by_cases hj_hi : j = hi
      · subst j
        rw [List.getElem_set_self (by simp [hout.tmp_len]; omega)]
        rw [List.getElem_set_self (by simp [hout.tmp_len]; omega)]
        rw [List.getElem?_eq_getElem hlo_len, Option.getD_some]
      · rw [List.getElem_set_ne (Ne.symm hj_hi), List.getElem_set_ne (Ne.symm hj_hi)]
        by_cases hj_lo : j = lo
        · subst j
          rw [List.getElem_set_self (by rw [List.length_set]; omega)]
          rw [List.getElem_set_self (by rw [List.length_set, List.length_take]; omega)]
          rw [List.getElem?_eq_getElem hhi_len, Option.getD_some]
        · rw [List.getElem_set_ne (Ne.symm hj_lo), List.getElem_set_ne (Ne.symm hj_lo)]
          simp only [List.getElem_take]
  have hperm : (tmp'.take keep).Perm (tmp1.take keep) := by
    rw [htake_eq]
    exact list_swap_perm (tmp1.take keep) hlohi (by rw [List.length_take]; omega)
  refine ⟨hout.keep_ge1, hout.keep_le, ht', ?_, minShrink_nodup_of_perm hperm.symm hout.nodup,
    minShrink_entails_of_perm hperm.symm hout.ent, fun j hj1 hj2 => ?_⟩
  · dsimp only [tmp']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hout.tmp0_eq
  · dsimp only [tmp']
    by_cases hj_hi : j = hi
    · subst j
      rw [List.getElem?_set_self (by rw [List.length_set]; omega), Option.getD_some]
      rw [List.getElem?_eq_getElem hlo_len, Option.getD_some]
      have he := hout.elem_ok lo hlo (by omega)
      rwa [List.getElem?_eq_getElem hlo_len, Option.getD_some] at he
    · rw [List.getElem?_set_ne (Ne.symm hj_hi)]
      by_cases hj_lo : j = lo
      · subst j
        rw [List.getElem?_set_self hlo_len, Option.getD_some]
        rw [List.getElem?_eq_getElem hhi_len, Option.getD_some]
        have he := hout.elem_ok hi (by omega) hhi
        rwa [List.getElem?_eq_getElem hhi_len, Option.getD_some] at he
      · rw [List.getElem?_set_ne (Ne.symm hj_lo)]
        exact hout.elem_ok j hj1 hj2

public theorem minShrink_clear_full_done {h : FullHdr} {mrk0 mrk' : List (BitVec 8)}
    (hclear : ∀ v < h.max_vars.toNat, mrk0[v]?.getD 0#8 = 0#8)
    (hzero : ∀ w < h.cur_vars.toNat, mrk'[w]? = some 0#8)
    (hab : ∀ w, h.cur_vars.toNat ≤ w → mrk'[w]? = mrk0[w]?) :
    ∀ w < h.max_vars.toNat, mrk'[w]?.getD 0#8 = 0#8 := by
  intro w hw
  by_cases hlt : w < h.cur_vars.toNat
  · rw [hzero w hlt, Option.getD_some]
  · have hge : h.cur_vars.toNat ≤ w := by omega
    rw [hab w hge]; exact hclear w hw

public structure MinClearListInv (h : FullHdr) (mrk0 : List (BitVec 8))
    (mclr1 : List (BitVec 32)) (mcl1 z : Nat) (mrk_z : List (BitVec 8)) : Prop where
  z_le : z ≤ mcl1
  mrk_len : mrk_z.length = mrk0.length
  mrk_above : ∀ w, h.cur_vars.toNat ≤ w → mrk_z[w]? = mrk0[w]?
  cov : ∀ w < h.cur_vars.toNat, mrk_z[w]?.getD 0#8 ≠ 0#8 →
    ∃ j, z ≤ j ∧ j < mcl1 ∧ (mclr1[j]?.getD 0#32).toNat = w

public theorem minShrink_clear_list_init {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {b : MinShrinkScratch}
    (hmcf : b.mcf = 0#64)
    (hshrink : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen orig_tlen b) :
    MinClearListInv h mrk0 b.mclr b.mcl.toNat 0 b.mrk := by
  refine ⟨Nat.zero_le _, hshrink.len.mrk_len, hshrink.mrk_above, fun w hw hnz => ?_⟩
  have h6 : (b.mrk[w]?.getD 0#8 &&& 6#8) ≠ 0#8 := fun h' =>
    hnz (bv8_eq_zero_of_masks _ (hshrink.min_inv.mrk_dom w hw) (hshrink.no8 w hw) h')
  obtain ⟨j, hj, hjeq⟩ := hshrink.min_inv.clr_cov hmcf w hw h6
  exact ⟨j, Nat.zero_le _, hj, hjeq⟩

public theorem minShrink_clear_list_step_lt {h : FullHdr} {mrk0 mrk_z : List (BitVec 8)}
    {mclr1 : List (BitVec 32)} {mcl1 z : Nat}
    (hmrk0_len : h.max_vars.toNat ≤ mrk0.length)
    (hinv : MinClearListInv h mrk0 mclr1 mcl1 z mrk_z) (hz : z < mcl1)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hz_lt : (mclr1[z]?.getD 0#32).toNat < h.cur_vars.toNat) :
    MinClearListInv h mrk0 mclr1 mcl1 (z + 1) (mrk_z.set (mclr1[z]?.getD 0#32).toNat 0#8) := by
  have hlen : (mclr1[z]?.getD 0#32).toNat < mrk_z.length := by rw [hinv.mrk_len]; omega
  refine ⟨hz, by simp [hinv.mrk_len], fun w hw => by
    rw [List.getElem?_set_ne (by omega)]; exact hinv.mrk_above w hw, fun w hw hnz => ?_⟩
  by_cases hwz : w = (mclr1[z]?.getD 0#32).toNat
  · subst w
    rw [List.getElem?_set_self hlen, Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hwz)] at hnz
    obtain ⟨j, hj1, hj2, hjeq⟩ := hinv.cov w hw hnz
    have hjz : j ≠ z := fun h' => by subst j; exact hwz hjeq.symm
    exact ⟨j, by omega, hj2, hjeq⟩

public theorem minShrink_clear_list_step_ge {h : FullHdr} {mrk0 mrk_z : List (BitVec 8)}
    {mclr1 : List (BitVec 32)} {mcl1 z : Nat}
    (hinv : MinClearListInv h mrk0 mclr1 mcl1 z mrk_z) (hz : z < mcl1)
    (hz_ge : h.cur_vars.toNat ≤ (mclr1[z]?.getD 0#32).toNat) :
    MinClearListInv h mrk0 mclr1 mcl1 (z + 1) mrk_z := by
  refine ⟨hz, hinv.mrk_len, hinv.mrk_above, fun w hw hnz => ?_⟩
  obtain ⟨j, hj1, hj2, hjeq⟩ := hinv.cov w hw hnz
  have hjz : j ≠ z := fun h' => by subst j; omega
  exact ⟨j, by omega, hj2, hjeq⟩

public theorem minShrink_clear_list_done {h : FullHdr} {mrk0 mrk_z : List (BitVec 8)}
    {mclr1 : List (BitVec 32)} {mcl1 : Nat}
    (hclear : ∀ v < h.max_vars.toNat, mrk0[v]?.getD 0#8 = 0#8)
    (hinv : MinClearListInv h mrk0 mclr1 mcl1 mcl1 mrk_z) :
    ∀ w < h.max_vars.toNat, mrk_z[w]?.getD 0#8 = 0#8 := by
  intro w hw
  by_cases hlt : w < h.cur_vars.toNat
  · by_cases hnz : mrk_z[w]?.getD 0#8 = 0#8
    · exact hnz
    · obtain ⟨j, hj1, hj2, _⟩ := hinv.cov w hlt hnz; omega
  · rw [hinv.mrk_above w (by omega)]; exact hclear w hw

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
