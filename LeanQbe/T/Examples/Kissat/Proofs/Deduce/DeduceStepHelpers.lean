/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.DeduceLoopHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_literal
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_reason
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_reset_analyzed
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_binary_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_on_the_fly_subsume
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Seed, Loop-Reason, OTFS Semantic Steps & Callee `DedFocusMem` Wrappers
(`Proofs.Deduce.DeduceStepHelpers`)

Provides seed (`ded_seed_lit_step`, `ded_seed_bin_sem`, `ded_seed_rsn_sem`), loop reason
(`ded_loop_rsn_sem`), OTFS pigeonhole/entailment/conflict lemmas, and `DedFocusMem`-framed WP
call wrappers for the `6` `Deduce` callees (`0` `public section`, `0` `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Seed Literal & Binary Seed Semantic Helpers -/

/-! ## 4. Seed & Loop-Reason Semantic Transitions -/

private theorem ded_seed_lit_counts {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs : ArrVals} {mrk' : List (BitVec 8)} {tmp' : List (BitVec 32)}
    {tc' tl' : Nat} {res' : BitVec 64} {lit : BitVec 32}
    (hlen : DeduceLengthsOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (htl_ge : 1 ≤ h.tmp_len.toNat) (htl_le : h.tmp_len.toNat ≤ tl')
    (htc_eq : h.tmp_cnt.toNat = (dedCurTrailIdxs h vs h.trail_end.toNat).length)
    (hres_eq : res' = BitVec.ofNat 64 (h.tmp_len.toNat - 1 + h.tmp_cnt.toNat) +
      if lit.toNat / 2 < h.cur_vars.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 then 1#64 else 0#64)
    (htc_spec : tc' = h.tmp_cnt.toNat +
      if lit.toNat / 2 < h.cur_vars.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat then 1 else 0)
    (hmp : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8)
    (hnm : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
      lit.toNat / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ (0xFFFFFFFF#32).toNat ∧
        0 < (vs.level[v]?.getD 0#32).toNat ∧ (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hnt : ∀ j, h.tmp_len.toNat ≤ j → j < tl' → (tmp'[j]?.getD 0#32).toNat = lit.toNat ∧
      lit.toNat / 2 < h.cur_vars.toNat ∧ lit.toNat / 2 ≠ (0xFFFFFFFF#32).toNat ∧
      vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧ 0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
      (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hok : lit.toNat / 2 < h.cur_vars.toNat ∧
      ((0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat → mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
        (vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 →
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
          (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
            tc' = h.tmp_cnt.toNat + 1) ∧
          (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat →
            tl' = h.tmp_len.toNat + 1 ∧ tmp'[h.tmp_len.toNat]? = some lit))))
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat) (hlit_f : vs.values[lit.toNat]?.getD 0#8 = 0xFF#8)
    (h'trl : h'.cur_level = h.cur_level) (h'te : h'.trail_end = h.trail_end)
    {vs' : ArrVals} (htr : vs'.trail = vs.trail) (hlv : vs'.level = vs.level)
    (hmrk : vs'.mark = mrk') :
    tc' = (dedCurTrailIdxs h' vs' h'.trail_end.toNat).length ∧
    res' = BitVec.ofNat 64 ((tl' - 1) + tc') := by
  have hcv_le := hlen.cur_vars_le
  have htc_len : tc' = (dedCurTrailIdxs h { vs with mark := mrk' } h.trail_end.toNat).length := by
    let p0 : Nat → Bool := fun j =>
      decide (vs.mark[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
        (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    let p1 : Nat → Bool := fun j =>
      decide (mrk'[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
        (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    change tc' = ((List.range h.trail_end.toNat).filter p1).length
    have hagree : ∀ j ∈ List.range h.trail_end.toNat,
        vs.mark[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8 →
        mrk'[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 →
        lit.toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 := fun j hj hm0 hmnz => by
      have hv := hw.trail_lits_lt j (List.mem_range.mp hj)
      exact (hnm _ (by omega) hm0 hmnz).1
    by_cases hcond : lit.toNat / 2 < h.cur_vars.toNat ∧
        vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧ mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
        (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
    · have hm_val := (hw.vals_neg_iff lit.toNat hlit_lt).mp hlit_f
      have hxor_lt : lit.toNat ^^^ 1 < 2 * h.cur_vars.toNat := by
        have := nat_xor1_div2 lit.toNat; omega
      have hpos_lvl : 0 < (vs.level[(lit.toNat ^^^ 1) / 2]?.getD 0#32).toNat := by
        rw [nat_xor1_div2]
        exact (hnm _ (by omega) hcond.2.1 hcond.2.2.1).2.2.2.1
      obtain ⟨m, hm, hmeq⟩ := hw.vals_pos_on_trail (lit.toNat ^^^ 1) hxor_lt hm_val hpos_lvl
      have hmdiv : (vs.trail[m]?.getD 0#32).toNat / 2 = lit.toNat / 2 := by
        rw [hmeq, nat_xor1_div2]
      have hflip : ((List.range h.trail_end.toNat).filter p1).length =
          ((List.range h.trail_end.toNat).filter p0).length + 1 := by
        refine ded_filter_length_flip_one p0 p1 m (List.range h.trail_end.toNat) List.nodup_range
          (List.mem_range.mpr hm) (by simp [p0, hmdiv, hcond.2.1])
          (by simp [p1, hmdiv, hcond.2.2.1, hcond.2.2.2]) fun j hj hne => ?_
        have hj_te := List.mem_range.mp hj
        have hvd : (vs.trail[j]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := fun h =>
          hne (hw.trail_vars_nodup j m hj_te hm (by rw [h, hmdiv]))
        have hmrk_eq : (mrk'[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8) ↔
            (vs.mark[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8) := by
          constructor
          · intro h1 h0; exact hvd (hagree j hj h0 h1).symm
          · intro h0; have hv := hw.trail_lits_lt j hj_te
            rw [hmp _ (by omega) h0]; exact h0
        rw [Bool.eq_iff_iff]; simp only [p0, p1, decide_eq_true_iff]; rw [hmrk_eq]
      unfold dedCurTrailIdxs at htc_eq
      rw [hflip, ← htc_eq, htc_spec, ite_eq_left hcond]
    · have hsame : ((List.range h.trail_end.toNat).filter p1).length =
          ((List.range h.trail_end.toNat).filter p0).length := by
        congr 1; apply List.filter_congr; intro j hj
        have hj_te := List.mem_range.mp hj
        have hv := hw.trail_lits_lt j hj_te
        by_cases hm0 : vs.mark[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8
        · by_cases hmnz : mrk'[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8
          · have hdiv := hagree j hj hm0 hmnz
            have hlev : (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≠ h.cur_level.toNat := fun heq =>
              hcond ⟨hok.1, by rwa [hdiv], by rwa [hdiv], heq⟩
            simp [p0, p1, ← hdiv, hlev]
          · simp [p0, p1, hm0, hmnz]
        · rw [Bool.eq_iff_iff]; simp only [p0, p1, decide_eq_true_iff]
          rw [hmp _ (by omega) hm0]
      unfold dedCurTrailIdxs at htc_eq
      rw [hsame, ← htc_eq, htc_spec, ite_eq_right hcond, Nat.add_zero]
  have htc_eq' : tc' = (dedCurTrailIdxs h' vs' h'.trail_end.toNat).length := by
    rw [htc_len]; unfold dedCurTrailIdxs; rw [htr, hlv, hmrk, h'trl, h'te]
  have hres_nat : (tl' - 1) + tc' = (h.tmp_len.toNat - 1 + h.tmp_cnt.toNat) +
      if lit.toNat / 2 < h.cur_vars.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 then 1 else 0 := by
    by_cases hm0 : vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8
    · by_cases hmnz : mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8
      · have hlev := (hnm _ (by omega) hm0 hmnz).2.2.2
        rcases Nat.lt_or_eq_of_le hlev.2 with hlt | heq
        · obtain ⟨htl1, _⟩ := (hok.2.2 hm0).2.2 hlev.1 hlt
          rw [htl1, htc_spec, ite_eq_right (fun h => Nat.ne_of_lt hlt h.2.2.2),
            ite_eq_left ⟨hok.1, hm0, hmnz⟩]; omega
        · have htl_eq : tl' = h.tmp_len.toNat := Classical.byContradiction fun hne => by
            have hlt := hnt h.tmp_len.toNat (Nat.le_refl _) (by omega); omega
          rw [htl_eq, htc_spec, ite_eq_left ⟨hok.1, hm0, hmnz, heq⟩,
            ite_eq_left ⟨hok.1, hm0, hmnz⟩]; omega
      · have htl_eq : tl' = h.tmp_len.toNat := Classical.byContradiction fun hne =>
          hmnz (hnt h.tmp_len.toNat (Nat.le_refl _) (by omega)).2.2.2.2.2.2
        rw [htl_eq, htc_spec, ite_eq_right (fun h => hmnz h.2.2.1),
          ite_eq_right (fun h => hmnz h.2.2)]; omega
    · have htl_eq : tl' = h.tmp_len.toNat := Classical.byContradiction fun hne =>
        hm0 (hnt h.tmp_len.toNat (Nat.le_refl _) (by omega)).2.2.2.1
      rw [htl_eq, htc_spec, ite_eq_right (fun h => hm0 h.2.1),
        ite_eq_right (fun h => hm0 h.2.1)]; omega
  refine ⟨htc_eq', ?_⟩
  rw [hres_eq, hres_nat]; split <;> simp [BitVec.ofNat_add]

public theorem ded_seed_lit_step {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 ha : FullHdr} {ext0 exta : List (BitVec 64)} {vs0 vsa : ArrVals}
    {lit : BitVec 32} {mrk' : List (BitVec 8)} {tmp' ws1' : List (BitVec 32)}
    {tc' tl' mcl' ant' res' : BitVec 64}
    (hm6 : M6Geom hp exta) (hext_r : M6ExtW2aRel ext0 exta)
    (hlen_a : DeduceLengthsOk ha vsa) (hw_a : DeduceCutCoreInvW F0 F_cur cut ha vsa)
    (hstat_a : DedStaticEq h0 ha vs0 vsa) (htl_a1 : 1 ≤ ha.tmp_len.toNat)
    (htca_eq : ha.tmp_cnt.toNat = (dedCurTrailIdxs ha vsa ha.trail_end.toNat).length)
    (hlow_a : DedLowerInv ha vsa) (hmcov_a : DedMarksCov ha vsa)
    (hcm_a : DedCurMarksBelow ha vsa ha.trail_end.toNat cut)
    (hres_a : ha.res_sz = BitVec.ofNat 64 ((ha.tmp_len.toNat - 1) + ha.tmp_cnt.toNat))
    (hlit_lt : lit.toNat < 2 * ha.cur_vars.toNat)
    (hlit_f : vsa.values[lit.toNat]?.getD 0#8 = 0xFF#8)
    (hlit_cut : (vsa.level[lit.toNat / 2]?.getD 0#32).toNat = ha.cur_level.toNat →
      ∃ m < cut, (vsa.trail[m]?.getD 0#32).toNat = lit.toNat ^^^ 1)
    (hb : FullHdr) (vsb : ArrVals)
    (hhb_eq : hb = anaLitHdr ha mcl' tc' tl' ant' res')
    (hvsb_eq : vsb = { vsa with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' })
    (hlen_b : AnaLitOk hb vsb) (hcov_b : AnaMarksCov hb vsb.mark vsb.work_stk1)
    (htl_b_ge : ha.tmp_len.toNat ≤ tl'.toNat) (htl_b_le : tl'.toNat ≤ ha.tmp_len.toNat + 1)
    (htl_b_cv : tl'.toNat ≤ ha.cur_vars.toNat)
    (hmp : ∀ v < ha.max_vars.toNat, vsa.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vsa.mark[v]?.getD 0#8)
    (htp : ∀ k < ha.tmp_len.toNat, tmp'[k]? = vsa.tmp_lits[k]?)
    (hnm : ∀ v < ha.max_vars.toNat, vsa.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
      lit.toNat / 2 = v ∧ v < ha.cur_vars.toNat ∧ v ≠ (0xFFFFFFFF#32).toNat ∧
        0 < (vsa.level[v]?.getD 0#32).toNat ∧
        (vsa.level[v]?.getD 0#32).toNat ≤ ha.cur_level.toNat)
    (hnt : ∀ j, ha.tmp_len.toNat ≤ j → j < tl'.toNat → (tmp'[j]?.getD 0#32).toNat = lit.toNat ∧
      lit.toNat / 2 < ha.cur_vars.toNat ∧ lit.toNat / 2 ≠ (0xFFFFFFFF#32).toNat ∧
      vsa.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
      0 < (vsa.level[lit.toNat / 2]?.getD 0#32).toNat ∧
      (vsa.level[lit.toNat / 2]?.getD 0#32).toNat < ha.cur_level.toNat ∧
      mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hres_b : res' = ha.res_sz +
      if lit.toNat / 2 < ha.cur_vars.toNat ∧ vsa.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 then 1#64 else 0#64)
    (htc_b : tc' = ha.tmp_cnt +
      if lit.toNat / 2 < ha.cur_vars.toNat ∧ vsa.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
          (vsa.level[lit.toNat / 2]?.getD 0#32).toNat = ha.cur_level.toNat then 1#64 else 0#64)
    (hok : lit.toNat / 2 < ha.cur_vars.toNat ∧
      ((0 < (vsa.level[lit.toNat / 2]?.getD 0#32).toNat → mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
        (vsa.mark[lit.toNat / 2]?.getD 0#8 = 0#8 →
          (vsa.level[lit.toNat / 2]?.getD 0#32).toNat ≤ ha.cur_level.toNat ∧
          (0 < (vsa.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vsa.level[lit.toNat / 2]?.getD 0#32).toNat = ha.cur_level.toNat →
            tc' = ha.tmp_cnt + 1#64) ∧
          (0 < (vsa.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vsa.level[lit.toNat / 2]?.getD 0#32).toNat < ha.cur_level.toNat →
            tl' = ha.tmp_len + 1#64 ∧ tmp'[ha.tmp_len.toNat]? = some lit)))) :
    DeduceLengthsOk hb vsb ∧ DeduceCutCoreInvW F0 F_cur cut hb vsb ∧
      AnaMarksCov hb vsb.mark vsb.work_stk1 ∧ DedStaticEq h0 hb vs0 vsb ∧
      1 ≤ hb.tmp_len.toNat ∧ hb.tmp_len.toNat ≤ hb.cur_vars.toNat ∧
      hb.tmp_cnt.toNat = (dedCurTrailIdxs hb vsb hb.trail_end.toNat).length ∧
      DedLowerInv hb vsb ∧ DedMarksCov hb vsb ∧
      DedCurMarksBelow hb vsb hb.trail_end.toNat cut ∧
      ((cnfOfClauses F_cur).EntailsClause
        (cnfClause (dedLowerLits vsa.tmp_lits ha.tmp_len.toNat)) →
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause (dedLowerLits vsb.tmp_lits hb.tmp_len.toNat))) ∧
      (lit.toNat ∈ dedActiveResolvent hb vsb hb.trail_end.toNat ∨
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat ^^^ 1])) ∧
      hb.res_sz = BitVec.ofNat 64 ((hb.tmp_len.toNat - 1) + hb.tmp_cnt.toNat) ∧
      M6Geom hp exta ∧ M6ExtW2aRel ext0 exta := by
  have hmaxv := hlen_a.max_vars_lt; unfold dimacsBound at hmaxv
  have hcv_le := hlen_a.cur_vars_le
  have hhb_tl : hb.tmp_len = tl' := by rw [hhb_eq]; rfl
  have hhb_tc : hb.tmp_cnt = tc' := by rw [hhb_eq]; rfl
  have hhb_mcl : hb.min_clr_len = mcl' := by rw [hhb_eq]; rfl
  have hhb_res : hb.res_sz = res' := by rw [hhb_eq]; rfl
  have hhb_cv : hb.cur_vars = ha.cur_vars := by rw [hhb_eq]; rfl
  have hhb_cl : hb.cur_level = ha.cur_level := by rw [hhb_eq]; rfl
  have hhb_te : hb.trail_end = ha.trail_end := by rw [hhb_eq]; rfl
  have hhb_mv : hb.max_vars = ha.max_vars := by rw [hhb_eq]; rfl
  have hvsb_mrk : vsb.mark = mrk' := by rw [hvsb_eq]
  have hvsb_tmp : vsb.tmp_lits = tmp' := by rw [hvsb_eq]
  have hvsb_vals : vsb.values = vsa.values := by rw [hvsb_eq]
  have hvsb_lvl : vsb.level = vsa.level := by rw [hvsb_eq]
  have hvsb_trl : vsb.trail = vsa.trail := by rw [hvsb_eq]
  have hlen_d : DeduceLengthsOk hb vsb := by
    have hmcl_b : hb.min_clr_len.toNat ≤ ha.max_vars.toNat := by
      rw [← hhb_mv]; exact hlen_b.min_clr_len_le
    have hm_len : mrk'.length = ha.max_vars.toNat := by
      rw [← hhb_mv, ← hvsb_mrk]; exact hlen_b.mark_len
    have ht_len : tmp'.length = ha.max_vars.toNat := by
      rw [← hhb_mv, ← hvsb_tmp]; exact hlen_b.tmp_lits_len
    have hw_len : ws1'.length = 2 * ha.max_vars.toNat := by
      rw [← hhb_mv]; have h_ := hlen_b.work_stk1_len; rw [hvsb_eq] at h_; exact h_
    rw [hhb_eq, hvsb_eq]
    exact ded_lengthsOk_anaLit hlen_a (Nat.le_trans htl_b_cv hcv_le)
      (by rw [← hhb_mcl]; exact hmcl_b) hm_len ht_len hw_len
  have hw_b : DeduceCutCoreInvW F0 F_cur cut hb vsb := by
    rw [hhb_eq, hvsb_eq]
    exact ded_cutCoreInvW_congr hw_a rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hstat_b : DedStaticEq h0 hb vs0 vsb := by
    refine hstat_a.trans ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hhb_eq]; exact deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _
    · rw [hvsb_eq]
    · rw [hvsb_eq]
    · rw [hvsb_eq]
    · intro a ha; rw [hvsb_eq]; cases a <;> first | rfl | exact absurd ha (by decide)
    · rw [hhb_eq, hvsb_eq]; rfl
    · rw [hvsb_eq]
  have htl_b1 : 1 ≤ tl'.toNat := Nat.le_trans htl_a1 htl_b_ge
  have hlow_b : DedLowerInv hb vsb := by
    unfold DedLowerInv
    rw [hhb_tl, hhb_cv, hhb_cl, hvsb_tmp, hvsb_vals, hvsb_lvl, hvsb_mrk]
    refine ⟨fun j hj1 hj2 => ?_, fun j1 j2 hj1 hj12 hj2 => ?_⟩
    · by_cases hja : j < ha.tmp_len.toNat
      · have hj_t := hlow_a.1 j hj1 hja
        have hltp : tmp'[j]?.getD 0#32 = vsa.tmp_lits[j]?.getD 0#32 := by rw [htp j hja]
        have hv_lt : (vsa.tmp_lits[j]?.getD 0#32).toNat / 2 < ha.max_vars.toNat := by omega
        rw [hltp]; refine ⟨hj_t.1, hj_t.2.1, hj_t.2.2.1, hj_t.2.2.2.1, ?_⟩
        rw [hmp _ hv_lt hj_t.2.2.2.2]; exact hj_t.2.2.2.2
      · obtain ⟨heq, _, _, _, hp_, hlt, hmnz⟩ := hnt j (by omega) hj2
        rw [heq]; exact ⟨hlit_lt, hlit_f, hp_, hlt, hmnz⟩
    · by_cases hj2a : j2 < ha.tmp_len.toNat
      · have h1 := htp j1 (by omega); have h2 := htp j2 hj2a
        have h12 := hlow_a.2 j1 j2 hj1 hj12 hj2a
        rwa [← h1, ← h2] at h12
      · by_cases hj1a : j1 < ha.tmp_len.toNat
        · have hj1_m := (hlow_a.1 j1 hj1 hj1a).2.2.2.2
          have hj1_p := htp j1 hj1a
          have hj2_nt := hnt j2 (by omega) hj2
          intro heq; rw [hj1_p, hj2_nt.1] at heq
          rw [heq] at hj1_m; exact absurd hj2_nt.2.2.2.1 hj1_m
        · omega
  have hmcov_b : DedMarksCov hb vsb := by
    unfold DedMarksCov
    rw [hhb_cv, hhb_cl, hhb_tl, hvsb_mrk, hvsb_lvl, hvsb_tmp]
    intro v hv hmnz
    by_cases hm0 : vsa.mark[v]?.getD 0#8 = 0#8
    · obtain ⟨hveq, _, _, hp_, hle⟩ := hnm v (by omega) hm0 hmnz
      refine ⟨hp_, hle, fun hlt => ⟨ha.tmp_len.toNat, htl_a1, ?_, ?_⟩⟩
      · have htl_eq := ((hok.2.2 (by rwa [hveq])).2.2 (by rwa [hveq]) (by rwa [hveq])).1
        rw [htl_eq, bv64_add1_toNat (by omega)]; omega
      · have ht_some := ((hok.2.2 (by rwa [hveq])).2.2 (by rwa [hveq]) (by rwa [hveq])).2
        rw [ht_some, Option.getD_some, hveq]
    · obtain ⟨hp_, hle, hmem⟩ := hmcov_a v hv hm0
      refine ⟨hp_, hle, fun hlt => ?_⟩
      obtain ⟨j, hj1, hj2, hjeq⟩ := hmem hlt
      exact ⟨j, hj1, Nat.lt_of_lt_of_le hj2 htl_b_ge, by rw [htp j hj2, hjeq]⟩
  have hcm_b : DedCurMarksBelow hb vsb hb.trail_end.toNat cut := by
    unfold DedCurMarksBelow
    rw [hhb_te, hhb_cl, hvsb_mrk, hvsb_trl, hvsb_lvl]
    intro j hj hmnz hlev
    by_cases hm0 : vsa.mark[(vsa.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8
    · have hv := hw_a.trail_lits_lt j hj
      have hdiv := (hnm _ (by omega) hm0 hmnz).1
      obtain ⟨m, hm_cut, hmeq⟩ := hlit_cut (by rwa [hdiv])
      have hjeq := hw_a.trail_vars_nodup j m hj (Nat.lt_of_lt_of_le hm_cut hw_a.cut_le)
        (by rw [hmeq, nat_xor1_div2, hdiv])
      rwa [hjeq]
    · exact hcm_a j hj hm0 hlev
  have htc_nat : tc'.toNat = ha.tmp_cnt.toNat +
      if lit.toNat / 2 < ha.cur_vars.toNat ∧ vsa.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
          (vsa.level[lit.toNat / 2]?.getD 0#32).toNat = ha.cur_level.toNat then 1 else 0 := by
    have hlt_tc : ha.tmp_cnt.toNat + 1 < 2 ^ 64 := by
      have hle_te : (dedCurTrailIdxs ha vsa ha.trail_end.toNat).length ≤ ha.trail_end.toNat := by
        unfold dedCurTrailIdxs
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
      have := hlen_a.trail_end_le; omega
    rw [htc_b]
    split
    · exact bv64_add1_toNat hlt_tc
    · simp
  have hok_nat : lit.toNat / 2 < ha.cur_vars.toNat ∧
      ((0 < (vsa.level[lit.toNat / 2]?.getD 0#32).toNat → mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
        (vsa.mark[lit.toNat / 2]?.getD 0#8 = 0#8 →
          (vsa.level[lit.toNat / 2]?.getD 0#32).toNat ≤ ha.cur_level.toNat ∧
          (0 < (vsa.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vsa.level[lit.toNat / 2]?.getD 0#32).toNat = ha.cur_level.toNat →
            tc'.toNat = ha.tmp_cnt.toNat + 1) ∧
          (0 < (vsa.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vsa.level[lit.toNat / 2]?.getD 0#32).toNat < ha.cur_level.toNat →
            tl'.toNat = ha.tmp_len.toNat + 1 ∧ tmp'[ha.tmp_len.toNat]? = some lit))) := by
    refine ⟨hok.1, hok.2.1, fun hm0 => ?_⟩
    obtain ⟨hle, heq, hlt⟩ := hok.2.2 hm0
    refine ⟨hle, fun hp_ he => ?_, fun hp_ hl_ => ?_⟩
    · have := heq hp_ he; rw [this]; exact bv64_add1_toNat (by
        have hle_te : (dedCurTrailIdxs ha vsa ha.trail_end.toNat).length ≤ ha.trail_end.toNat := by
          unfold dedCurTrailIdxs
          exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
        have := hlen_a.trail_end_le; omega)
    · obtain ⟨htl1, htmp1⟩ := hlt hp_ hl_
      exact ⟨by rw [htl1, bv64_add1_toNat (by omega)], htmp1⟩
  have htc_res := ded_seed_lit_counts (res' := res') hlen_a hw_a htl_a1 htl_b_ge htca_eq
    (by simpa only [hres_a] using hres_b) htc_nat hmp hnm hnt hok_nat hlit_lt hlit_f
    hhb_cl hhb_te hvsb_trl hvsb_lvl hvsb_mrk
  have htl_len_b : hb.tmp_len.toNat ≤ vsb.tmp_lits.length := by
    rw [hhb_tl, hlen_d.tmp_lits_len, hhb_mv]
    exact Nat.le_trans htl_b_cv hcv_le
  have hlow_sub : ∀ l ∈ dedLowerLits vsa.tmp_lits ha.tmp_len.toNat,
      l ∈ dedLowerLits vsb.tmp_lits hb.tmp_len.toNat := fun l hl => by
    obtain ⟨j, hj1, hj2, hjeq⟩ := (dedLowerLits_mem_iff
      (by rw [hlen_a.tmp_lits_len]; exact hlen_a.tmp_len_le)).mp hl
    rw [hvsb_tmp, hhb_tl]
    exact (dedLowerLits_mem_iff (by rw [← hhb_tl, ← hvsb_tmp]; exact htl_len_b)).mpr
      ⟨j, hj1, Nat.lt_of_lt_of_le hj2 htl_b_ge, by rw [htp j hj2, hjeq]⟩
  have hlit_disj : lit.toNat ∈ dedActiveResolvent hb vsb hb.trail_end.toNat ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat ^^^ 1]) := by
    rcases Nat.eq_zero_or_pos (vsa.level[lit.toNat / 2]?.getD 0#32).toNat with h0 | hpos
    · right
      have hpos_v := (hw_a.vals_neg_iff lit.toNat hlit_lt).mp hlit_f
      have hxor_lt : lit.toNat ^^^ 1 < 2 * ha.cur_vars.toNat := by
        have := nat_xor1_div2 lit.toNat; omega
      exact hw_a.vals_level0_sound (lit.toNat ^^^ 1) hxor_lt hpos_v (by rwa [nat_xor1_div2])
    · left
      exact dedActiveResolvent_mem_of_pos_lvl hw_b hlow_b hmcov_b htl_len_b
        (by rw [hhb_cv]; exact hlit_lt)
        (by rw [hvsb_vals]; exact hlit_f)
        (by rw [hvsb_mrk]; exact hok.2.1 hpos)
        (fun hlv => by
          rw [hvsb_lvl, hhb_cl] at hlv
          obtain ⟨m, hm, hmeq⟩ := hlit_cut hlv
          exact ⟨m, Nat.lt_of_lt_of_le hm (by rw [hhb_te]; exact hw_a.cut_le),
            by rw [hvsb_trl]; exact hmeq⟩)
  refine ⟨hlen_d, hw_b, hcov_b, hstat_b, by rw [hhb_tl]; exact htl_b1,
    by rw [hhb_tl, hhb_cv]; exact htl_b_cv, by rw [hhb_tc]; exact htc_res.1, hlow_b, hmcov_b,
    hcm_b, fun hl => ded_clause_entails_of_subset hl hlow_sub, hlit_disj,
    by rw [hhb_res, hhb_tl, hhb_tc]; exact htc_res.2, hm6, hext_r⟩

public theorem ded_seed_bin_sem {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 ha hb : FullHdr} {ext0 extb : List (BitVec 64)} {vs0 vsa vsb : ArrVals}
    (hent_bin : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [h0.confl_lit0.toNat, h0.confl_lit1.toNat]))
    (hl0_res : h0.confl_lit0.toNat ∈ dedActiveResolvent ha vsa ha.trail_end.toNat ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [h0.confl_lit0.toNat ^^^ 1]))
    (hl1_res : h0.confl_lit1.toNat ∈ dedActiveResolvent hb vsb hb.trail_end.toNat ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [h0.confl_lit1.toNat ^^^ 1]))
    (hl0_mono : h0.confl_lit0.toNat ∈ dedActiveResolvent ha vsa ha.trail_end.toNat →
      h0.confl_lit0.toNat ∈ dedActiveResolvent hb vsb hb.trail_end.toNat)
    (hm6 : M6Geom hp extb) (hext_r : M6ExtW2aRel ext0 extb)
    (hlen : DeduceLengthsOk hb vsb) (hw : DeduceCutCoreInvW F0 F_cur cut hb vsb)
    (hlp : SparseWatchLargePairs0 hb vsb)
    (hcov : AnaMarksCov hb vsb.mark vsb.work_stk1) (hstat : DedStaticEq h0 hb vs0 vsb)
    (htl1 : 1 ≤ hb.tmp_len.toNat) (htl_cv : hb.tmp_len.toNat ≤ hb.cur_vars.toNat)
    (htc : hb.tmp_cnt.toNat = (dedCurTrailIdxs hb vsb hb.trail_end.toNat).length)
    (hlow : DedLowerInv hb vsb) (hmcov : DedMarksCov hb vsb)
    (hcm : DedCurMarksBelow hb vsb hb.trail_end.toNat cut)
    (hres : hb.res_sz = BitVec.ofNat 64 ((hb.tmp_len.toNat - 1) + hb.tmp_cnt.toNat)) :
    DedStateInv F0 F_cur cut hb.trail_end.toNat hp h0 hb ext0 extb vs0 vsb := by
  refine ⟨hm6, hext_r, hlen, hw, hcov, hstat, htl1, htl_cv, htc, hlow, hmcov, hcm, ?_, hres, hlp⟩
  refine ded_clause_entails_strip hent_bin fun l hl => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact hl0_res.imp hl0_mono id
  · exact hl1_res


public theorem ded_seed_rsn_pre {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals}
    (hlen : DeduceLengthsOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hconfl : DeduceConflictOkCut F_cur cut h vs) (hnbin : h.confl_type ≠ 1#64) :
    let rsn := h.confl_ref.setWidth 32
    h.confl_type = 2#64 ∧ h.confl_ref.toNat + 3 ≤ h.arena_len.toNat ∧
      rsn.toNat = h.confl_ref.toNat ∧ rsn ≠ 0xFFFFFFFF#32 ∧
      (rsn &&& pwBinFlag) = 0#32 ∧ rsn.toNat ∈ arenaClauseRefs h vs.arena ∧
      rsnLits vs.arena rsn = arenaClauseLits vs.arena h.confl_ref.toNat := by
  have hcok : h.confl_type = 2#64 ∧ h.confl_ref.toNat ∈ arenaClauseRefs h vs.arena ∧
      arenaClauseGarb vs.arena h.confl_ref.toNat = false ∧
      ∀ l ∈ arenaClauseLits vs.arena h.confl_ref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 := by
    rcases hconfl.1 with h1 | h2
    · exact absurd h1.1 hnbin
    · exact h2
  have href := hw.arena.refs_wf _ hcok.2.1
  have hare := hlen.arena_len_le
  have hcap := hlen.arena_cap_lt; unfold dimacsBound at hcap
  obtain ⟨htr, hne, hmask⟩ := ded_confl_ref_u32 (r := h.confl_ref) (by omega)
  have hlits : rsnLits vs.arena (h.confl_ref.setWidth 32) =
      arenaClauseLits vs.arena h.confl_ref.toNat := by
    unfold rsnLits
    rw [ite_eq_right hne, ite_eq_right (fun h_ => h_ hmask), htr]
  exact ⟨hcok.1, href.1, htr, hne, hmask, by rw [htr]; exact hcok.2.1, hlits⟩

public theorem ded_seed_rsn_sem {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h0 hl h2 : FullHdr} {ext0 ext2 : List (BitVec 64)}
    {vs0 vs2 : ArrVals} {mrk' : List (BitVec 8)} {tmp' mclr' arena' ws1' : List (BitVec 32)}
    {tc' tl' mcl' ant' res' : BitVec 64}
    (hlen0 : DeduceLengthsOk h0 vs0) (hw0 : DeduceCutCoreInvW F0 F_cur cut h0 vs0)
    (hlp0 : SparseWatchLargePairs0 h0 vs0) (hcur_pos : 0 < h0.cur_level.toNat)
    (hmrk0 : MrkZero h0 vs0.mark) (hconfl : DeduceConflictOkCut F_cur cut h0 vs0)
    (hhl_eq : hl = anaLitHdr h0 0#64 0#64 1#64 0#64 0#64)
    (hh2_eq : h2 = anaLitHdr hl mcl' tc' tl' ant' res')
    (hvs2_eq : vs2 = { vs0 with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                                arena := arena', work_stk1 := ws1' })
    (hm6_2 : M6Geom hp ext2) (hext_r2 : M6ExtW2aRel ext0 ext2)
    (hlen2 : AnalyzeRsnOk h2 vs2) (hw2 : DeduceCutCoreInvW F0 F_cur cut h2 vs2)
    (hcov2 : AnaMarksCov h2 mrk' ws1')
    (htl2_ge : 1 ≤ tl'.toNat) (htl2_cv : tl'.toNat ≤ hl.cur_vars.toNat)
    (hrefs2 : arenaClauseRefs h2 arena' = arenaClauseRefs hl vs0.arena)
    (hcl2 : ∀ r ∈ arenaClauseRefs hl vs0.arena,
      arenaClauseSize arena' r = arenaClauseSize vs0.arena r ∧
      arenaClauseGarb arena' r = arenaClauseGarb vs0.arena r ∧
      arenaClauseLits arena' r = arenaClauseLits vs0.arena r)
    (hmp : ∀ v < hl.max_vars.toNat, vs0.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vs0.mark[v]?.getD 0#8)
    (htp : ∀ k < 1, tmp'[k]? = vs0.tmp_lits[k]?)
    (hnm : ∀ v < hl.max_vars.toNat, vs0.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
      ∃ l ∈ rsnLits vs0.arena (hl.confl_ref.setWidth 32),
        l / 2 = v ∧ v < hl.cur_vars.toNat ∧ v ≠ (0xFFFFFFFF#32).toNat ∧
        0 < (vs0.level[v]?.getD 0#32).toNat ∧
        (vs0.level[v]?.getD 0#32).toNat ≤ hl.cur_level.toNat)
    (hnt : ∀ j, 1 ≤ j → j < tl'.toNat → let l := (tmp'[j]?.getD 0#32).toNat
      l ∈ rsnLits vs0.arena (hl.confl_ref.setWidth 32) ∧ l < 2 * hl.cur_vars.toNat ∧
      l / 2 ≠ (0xFFFFFFFF#32).toNat ∧ vs0.mark[l / 2]?.getD 0#8 = 0#8 ∧
      0 < (vs0.level[l / 2]?.getD 0#32).toNat ∧
      (vs0.level[l / 2]?.getD 0#32).toNat < hl.cur_level.toNat ∧
      mrk'[l / 2]?.getD 0#8 ≠ 0#8)
    (hnd_j : ∀ j1 j2, 1 ≤ j1 → j1 < j2 → j2 < tl'.toNat →
      (tmp'[j1]?.getD 0#32).toNat / 2 ≠ (tmp'[j2]?.getD 0#32).toNat / 2)
    (hcnt : tc'.toNat - 0 = ((List.range hl.cur_vars.toNat).filter fun w =>
      decide (vs0.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs0.level[w]?.getD 0#32).toNat = hl.cur_level.toNat)).length)
    (hres2 : res' = 0#64 + BitVec.ofNat 64 ((List.range hl.cur_vars.toNat).filter
      fun w => decide (vs0.mark[w]?.getD 0#8 = 0#8) &&
        decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length)
    (hok_lits : ∀ l ∈ rsnLits vs0.arena (hl.confl_ref.setWidth 32),
      l / 2 < hl.cur_vars.toNat ∧ (l / 2 ≠ (0xFFFFFFFF#32).toNat →
        (0 < (vs0.level[l / 2]?.getD 0#32).toNat → mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
        (vs0.mark[l / 2]?.getD 0#8 = 0#8 →
          (vs0.level[l / 2]?.getD 0#32).toNat ≤ hl.cur_level.toNat ∧
          (0 < (vs0.level[l / 2]?.getD 0#32).toNat →
            (vs0.level[l / 2]?.getD 0#32).toNat < hl.cur_level.toNat →
            ∃ j, 1 ≤ j ∧ j < tl'.toNat ∧ (tmp'[j]?.getD 0#32).toNat / 2 = l / 2))))
    (hnbin : hl.confl_type ≠ 1#64) :
    DedStateInv F0 F_cur cut h2.trail_end.toNat hp h0 h2 ext0 ext2 vs0 vs2 := by
  have hmaxv := hlen0.max_vars_lt; unfold dimacsBound at hmaxv
  have hcv_le := hlen0.cur_vars_le
  have h1_cv : 1 ≤ h0.cur_vars.toNat := by
    have := hw0.cur_level_le; have := hlen0.trail_end_le; omega
  have hlen_l : DeduceLengthsOk hl vs0 := by
    rw [hhl_eq]
    have h1_mv : 1 ≤ h0.max_vars.toNat := by omega
    exact { hlen0 with
      tmp_len_le := h1_mv
      min_clr_len_le := Nat.zero_le _ }
  have hw_l : DeduceCutCoreInvW F0 F_cur cut hl vs0 := by
    rw [hhl_eq]
    exact deduceCutCoreInvW_with_hdr hw0 rfl rfl rfl rfl rfl rfl rfl
  have hstat_l : DedStaticEq h0 hl vs0 vs0 := by
    rw [hhl_eq]
    exact ⟨deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have htl_l : hl.tmp_len.toNat = 1 := by rw [hhl_eq]; rfl
  have htc_l : hl.tmp_cnt.toNat = 0 := by rw [hhl_eq]; rfl
  have hres_l : hl.res_sz = 0#64 := by rw [hhl_eq]; rfl
  have hcr_l : hl.confl_ref = h0.confl_ref := by rw [hhl_eq]; rfl
  have hct_l : hl.confl_type = h0.confl_type := by rw [hhl_eq]; rfl
  have hcl_l : hl.cur_level = h0.cur_level := by rw [hhl_eq]; rfl
  have hconfl_l : DeduceConflictOkCut F_cur cut hl vs0 := by
    unfold DeduceConflictOkCut DeduceConflictOkW at hconfl ⊢
    rw [hhl_eq]; exact hconfl
  obtain ⟨_, _, htr_ref, _, _, hrsn_ref, hlits_eq⟩ := ded_seed_rsn_pre hlen_l hw_l hconfl_l hnbin
  have hrsn_garb : arenaClauseGarb vs0.arena hl.confl_ref.toNat = false := by
    rcases hconfl_l.1 with h1 | h2_
    · exact absurd h1.1 hnbin
    · exact h2_.2.2.1
  have hrsn_fals : ∀ l ∈ rsnLits vs0.arena (hl.confl_ref.setWidth 32),
      l / 2 ≠ (0xFFFFFFFF#32).toNat → vs0.values[l]?.getD 0#8 = 0xFF#8 := by
    intro l hl_ _
    rw [hlits_eq] at hl_
    rcases hconfl_l.1 with h1 | h2_
    · exact absurd h1.1 hnbin
    · exact h2_.2.2.2 l hl_
  have hcur_tr : ∀ l ∈ rsnLits vs0.arena (hl.confl_ref.setWidth 32),
      l / 2 ≠ (0xFFFFFFFF#32).toNat → vs0.mark[l / 2]?.getD 0#8 = 0#8 →
      (vs0.level[l / 2]?.getD 0#32).toNat = hl.cur_level.toNat →
      ∃ m < cut, (vs0.trail[m]?.getD 0#32).toNat / 2 = l / 2 := by
    intro l hl_ _ _ hlev
    rw [hlits_eq] at hl_
    have hc2 := hconfl_l.2
    rw [ite_eq_right hnbin] at hc2
    obtain ⟨m, hm, hmeq⟩ := hc2 l hl_ hlev
    exact ⟨m, hm, by rw [hmeq, nat_xor1_div2]⟩
  have htc_eq_l : hl.tmp_cnt.toNat = (dedCurTrailIdxs hl vs0 cut).length := by
    rw [htc_l]; symm; apply List.eq_nil_iff_length_eq_zero.mp
    exact dedCurTrailIdxs_nil_of_clear hw_l.cut_le hlen_l.cur_vars_le hw_l.trail_lits_lt
      (by rw [hhl_eq]; exact hmrk0)
  have hlow_l : DedLowerInv hl vs0 := by
    unfold DedLowerInv; rw [htl_l]
    exact ⟨fun _ hj1 hj2 => by omega, fun _ _ hj1 hj12 hj2 => by omega⟩
  have hmcov_l : DedMarksCov hl vs0 := by
    unfold DedMarksCov; intro v hv hnz
    have hcv_hl : hl.cur_vars.toNat ≤ hl.max_vars.toNat := hlen_l.cur_vars_le
    exact absurd (by rw [hhl_eq] at hv; exact hmrk0 v (Nat.lt_of_lt_of_le hv hcv_le)) hnz
  have hcm_l : DedCurMarksBelow hl vs0 cut cut := fun _ hj _ _ => hj
  have hh2_frm : DeduceHdrFrame hl h2 := by
    rw [hh2_eq]; exact deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _
  have hh2_tl : h2.tmp_len = tl' := by rw [hh2_eq]; rfl
  have hh2_tc : h2.tmp_cnt = tc' := by rw [hh2_eq]; rfl
  have hh2_res : h2.res_sz = res' := by rw [hh2_eq]; rfl
  have hvs2_m : vs2.mark = mrk' := by rw [hvs2_eq]
  have hvs2_tmp : vs2.tmp_lits = tmp' := by rw [hvs2_eq]
  have hvs2_ws1 : vs2.work_stk1 = ws1' := by rw [hvs2_eq]
  have hlen2_d : DeduceLengthsOk h2 vs2 := by
    rw [hh2_eq, hvs2_eq]
    exact ded_lengthsOk_analyzeRsn hlen_l (by rw [← hh2_eq, ← hvs2_eq]; exact hlen2)
  have hlp_l : SparseWatchLargePairs0 hl vs0 :=
    SparseWatchLargePairs0.congr (by rw [hhl_eq]; rfl) (by rw [hhl_eq]; rfl)
      (by rw [hhl_eq]; rfl) rfl rfl rfl hlp0
  obtain ⟨_, _, hlen2', hw2', hcov2', hstat2', htl2_ge1', htl2_cv', htc2_eq', hlow2', hmcov2',
      _, hres2', hall_mrk, hlp2'⟩ :=
    ded_rsn_inv_step (extra := 0) hm6_2 hext_r2 hlen_l hw_l hlp_l hstat_l
      (by rw [htl_l]; exact Nat.le_refl 1) (by rw [htl_l]; exact Nat.le_trans htl2_ge htl2_cv)
      htc_eq_l hw_l.cut_le (Nat.le_refl cut) hlow_l hmcov_l hcm_l
      (by rw [hres_l, htl_l, htc_l]) hh2_frm (by rw [hvs2_eq]) (by rw [hvs2_eq])
      (by rw [hvs2_eq])
      (fun a ha => by rw [hvs2_eq]; cases a <;> first | rfl | exact absurd ha (by decide))
      (by rw [hvs2_eq]) (by rw [hvs2_eq])
      (by unfold arenaClauseRefs at hrefs2 ⊢; rw [hvs2_eq]; exact hrefs2) (by rw [hvs2_eq])
      (fun r hr => by rw [hvs2_eq]; exact ⟨(hcl2 r hr).2.1, (hcl2 r hr).2.2⟩)
      hlen2_d hw2 (by rw [hvs2_m, hvs2_ws1]; exact hcov2)
      (by rw [hh2_tl, htl_l]; exact htl2_ge) (by rw [hh2_tl]; exact htl2_cv)
      (by rw [hh2_tc, htc_l]; exact Nat.zero_le _) (by rw [hvs2_m]; exact hmp)
      (by rw [htl_l, hvs2_tmp]; exact htp)
      (by rw [hvs2_m]; exact hnm) (by rw [htl_l, hh2_tl, hvs2_tmp, hvs2_m]; exact hnt)
      (by rw [htl_l, hh2_tl, hvs2_tmp]; exact hnd_j)
      (by rw [hh2_tc, htc_l, hvs2_m]; exact hcnt)
      (by rw [hh2_res, hres_l, hvs2_m]; exact hres2)
      (by rw [hvs2_m, htl_l, hh2_tl, hvs2_tmp]; exact hok_lits)
      hrsn_fals hcur_tr
  have hres_s2 := ded_rsn_lit_resolved_or_falsified hw2' hlow2' hmcov2'
    (by rw [hlen2'.tmp_lits_len]; exact hlen2'.tmp_len_le)
    (fun l hl_ => by rw [hstat2'.cur_vars, ← hstat_l.cur_vars]; exact (hok_lits l hl_).1)
    (fun l hl_ hne => by
      refine ⟨by rw [hstat2'.values]; exact hrsn_fals l hl_ hne, fun hlv => ?_⟩
      rw [hstat2'.level, hstat2'.cur_level, ← hstat_l.cur_level] at hlv
      have hc2 := hconfl_l.2; rw [ite_eq_right hnbin] at hc2
      rw [hlits_eq] at hl_
      obtain ⟨m, hm_cut, hmeq⟩ := hc2 l hl_ hlv
      exact ⟨m, hm_cut, by rw [hstat2'.trail]; exact hmeq⟩)
    hall_mrk hw2'.cut_le
  have hent_cut : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (dedActiveResolvent h2 vs2 cut)) := by
    have hcr_ref : hl.confl_ref.toNat ∈ arenaClauseRefs hl vs0.arena := by
      rw [← htr_ref]; exact hrsn_ref
    refine ded_clause_entails_strip
      (hw_l.arena.entails hl.confl_ref.toNat hcr_ref hrsn_garb) (fun l hl_ => ?_)
    change l ∈ arenaClauseLits vs0.arena hl.confl_ref.toNat at hl_
    have hl' : l ∈ rsnLits vs0.arena (hl.confl_ref.setWidth 32) := by rwa [hlits_eq]
    have hdiv_lt : l / 2 < h0.cur_vars.toNat := hstat_l.cur_vars ▸ (hok_lits l hl').1
    have hne : l / 2 ≠ (0xFFFFFFFF#32).toNat := by
      intro heq; have hv : (0xFFFFFFFF#32).toNat = 4294967295 := rfl; omega
    exact hres_s2 l hl' hne
  have hcm2_te : DedCurMarksBelow h2 vs2 h2.trail_end.toNat cut := by
    intro j hj hnz hlev
    have hv := hw2'.trail_lits_lt j hj
    have hcv2 : h2.cur_vars.toNat ≤ h2.max_vars.toNat := hlen2'.cur_vars_le
    have hmv0 : h2.max_vars.toNat = h0.max_vars.toNat :=
      congrArg BitVec.toNat (congrArg FullHdrCfg.max_vars hstat2'.hdr.cfg)
    have hmv_l : hl.max_vars = h0.max_vars := by rw [hhl_eq]; rfl
    have hte_l : hl.trail_end = h0.trail_end := by rw [hhl_eq]; rfl
    have hm0 : vs0.mark[(vs2.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8 :=
      hmrk0 _ (by rw [← hmv0]; have := hstat2'.cur_vars; omega)
    have hnz' : mrk'[(vs2.trail[j]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8 := by
      rwa [← hvs2_m]
    obtain ⟨l, hl_, hlv, _, hne, _, _⟩ := hnm _ (by rw [hmv_l, ← hmv0]; omega) hm0 hnz'
    have hlev' : (vs0.level[l / 2]?.getD 0#32).toNat = hl.cur_level.toNat := by
      rw [hlv, hcl_l, ← hstat2'.level, ← hstat2'.cur_level]; exact hlev
    obtain ⟨m, hm, hmeq⟩ := hcur_tr l hl_ (by rwa [hlv]) (by rwa [hlv]) hlev'
    have hmj := hw_l.trail_vars_nodup m j (Nat.lt_of_lt_of_le hm hw_l.cut_le)
      (by rw [hte_l, ← hstat2'.trail_end]; exact hj)
      (by rw [hmeq, hlv, hstat2'.trail])
    omega
  have hcur_eq : dedCurTrailIdxs h2 vs2 h2.trail_end.toNat = dedCurTrailIdxs h2 vs2 cut :=
    dedCurTrailIdxs_cut_eq hw2'.cut_le hcm2_te
  have hent_te : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (dedActiveResolvent h2 vs2 h2.trail_end.toNat)) := by
    unfold dedActiveResolvent dedCurLits at hent_cut ⊢; rw [hcur_eq]; exact hent_cut
  exact ⟨hm6_2, hext_r2, hlen2', hw2', hcov2', hstat2', htl2_ge1', htl2_cv',
    by rw [hcur_eq]; exact htc2_eq', hlow2', hmcov2', hcm2_te, hent_te,
    by rw [hres2', Nat.add_zero], hlp2'⟩

public theorem ded_loop_rsn_pre {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx' : Nat}
    {h1 : FullHdr} {vs1 : ArrVals}
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h1 vs1)
    (hcm1 : DedCurMarksBelow h1 vs1 (idx' + 1) cut)
    (hm_p : vs1.mark[(vs1.trail[idx']?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl_p : (vs1.level[(vs1.trail[idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      h1.cur_level.toNat) :
    let p_bv := vs1.trail[idx']?.getD 0#32
    let rsn := vs1.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32
    idx' < cut ∧ (rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs h1 vs1.arena) := by
  have hcut : idx' < cut := hcm1 idx' (Nat.lt_succ_self _) hm_p hl_p
  refine ⟨hcut, fun hrsn hnb => ?_⟩
  have hinv := hw1.reason_inv_cut idx' hcut hrsn
  rw [ite_eq_right (fun h => h hnb)] at hinv
  exact hinv.1

private theorem ded_rsn_ant_sz_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx' : Nat} {hl h2 : FullHdr} {vsl vs2 : ArrVals} {rsn p_bv : BitVec 32}
    (hlen_l : DeduceLengthsOk hl vsl) (hw_l : DeduceCutCoreInvW F0 F_cur cut hl vsl)
    (hnd_l : ArenaVarsNodup hl vsl.arena) (hidx_cut : idx' < cut)
    (hp_get : (vsl.trail[idx']?.getD 0#32).toNat = p_bv.toNat)
    (hrsn_get : vsl.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn)
    (hant_l : hl.ant_sz = 0#64) (h2_lv : vs2.level = vsl.level)
    (h2_refs : arenaClauseRefs h2 vs2.arena = arenaClauseRefs hl vsl.arena)
    (h2_cl : ∀ r ∈ arenaClauseRefs hl vsl.arena,
      arenaClauseSize vs2.arena r = arenaClauseSize vsl.arena r ∧
      arenaClauseGarb vs2.arena r = arenaClauseGarb vsl.arena r ∧
      arenaClauseLits vs2.arena r = arenaClauseLits vsl.arena r)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32) (hnb : (rsn &&& pwBinFlag) = 0#32)
    (hant_spec : h2.ant_sz = hl.ant_sz + BitVec.ofNat 64
      ((rsnLits vsl.arena rsn).countP fun l =>
        decide (l / 2 < hl.cur_vars.toNat ∧ 0 < (vsl.level[l / 2]?.getD 0#32).toNat ∧
          (vsl.level[l / 2]?.getD 0#32).toNat ≤ hl.cur_level.toNat))) :
    rsn.toNat ∈ arenaClauseRefs h2 vs2.arena ∧
    arenaClauseGarb vs2.arena rsn.toNat = false ∧
    h2.ant_sz.toNat = ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
      decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).length := by
  have hmaxv := hlen_l.max_vars_lt; unfold dimacsBound at hmaxv
  have hcv_le := hlen_l.cur_vars_le
  have hinv := hw_l.reason_inv_cut idx' hidx_cut (by rw [hp_get, hrsn_get]; exact hrsn_ne)
  rw [hp_get, hrsn_get, ite_eq_right (fun h => h hnb)] at hinv
  have hrsn_ref : rsn.toNat ∈ arenaClauseRefs hl vsl.arena := hinv.1
  have hrsn_garb : arenaClauseGarb vsl.arena rsn.toNat = false := hinv.2.1
  have hlits_eq : rsnLits vsl.arena rsn = arenaClauseLits vsl.arena rsn.toNat := by
    unfold rsnLits; rw [ite_eq_right hrsn_ne, ite_eq_right (fun h => h hnb)]
  have hcl_eq := h2_cl rsn.toNat hrsn_ref
  refine ⟨by rw [h2_refs]; exact hrsn_ref,
    by unfold arenaClauseGarb arenaHdr at hcl_eq ⊢; rw [hcl_eq.2.1]; exact hrsn_garb, ?_⟩
  have hfilt : (rsnLits vsl.arena rsn).filter (fun l =>
      decide (l / 2 < hl.cur_vars.toNat ∧ 0 < (vsl.level[l / 2]?.getD 0#32).toNat ∧
        (vsl.level[l / 2]?.getD 0#32).toNat ≤ hl.cur_level.toNat)) =
      (arenaClauseLits vs2.arena rsn.toNat).filter
        (fun l => decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)) := by
    rw [hlits_eq, hcl_eq.2.2, h2_lv]
    apply List.filter_congr; intro l hl_
    have hl_lt : l < 2 * hl.cur_vars.toNat :=
      hw_l.arena.lits_lt rsn.toNat hrsn_ref hrsn_garb l hl_
    have hl_le : (vsl.level[l / 2]?.getD 0#32).toNat ≤ hl.cur_level.toNat := by
      rcases hinv.2.2 l hl_ with rfl | ⟨hf0, _⟩ | ⟨m, hm_lt, hm_eq, _⟩
      · have hle := hw_l.vals_lvl_le p_bv.toNat
          (by rw [← hp_get]
              exact hw_l.trail_lits_lt idx' (Nat.lt_of_lt_of_le hidx_cut hw_l.cut_le))
          (by rw [← hp_get]
              exact hw_l.trail_vals_true idx' (Nat.lt_of_lt_of_le hidx_cut hw_l.cut_le))
        exact hle
      · omega
      · have hle := hw_l.vals_lvl_le (l ^^^ 1)
          (by have := nat_xor1_div2 l; omega)
          (by rw [← hm_eq]
              exact hw_l.trail_vals_true m
                (Nat.lt_trans hm_lt (Nat.lt_of_lt_of_le hidx_cut hw_l.cut_le)))
        rwa [nat_xor1_div2] at hle
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun h => h.2.1, fun h => ⟨by omega, h, hl_le⟩⟩
  have hnd_vars := hnd_l rsn.toNat hrsn_ref hrsn_garb
  have hlen_sub : ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
      decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).length ≤ hl.cur_vars.toNat := by
    have hsub : ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
        decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).map (· / 2) ⊆
        List.range hl.cur_vars.toNat := by
      intro v hv
      obtain ⟨l, hl_, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_filter, hcl_eq.2.2] at hl_
      have hlt := hw_l.arena.lits_lt rsn.toNat hrsn_ref hrsn_garb l hl_.1
      rw [List.mem_range]; omega
    have hnd_f : (((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
        decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).map (· / 2)).Nodup := by
      rw [hcl_eq.2.2]; exact ded_nodup_map_filter _ hnd_vars
    have hle := List.Nodup.length_le_of_subset hnd_f hsub
    rwa [List.length_map, List.length_range] at hle
  rw [hant_spec, hant_l, BitVec.zero_add, List.countP_eq_length_filter, hfilt,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem ded_loop_rsn_sem {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx' : Nat}
    {hp : BitVec 64} {h0 h1 hl h2 : FullHdr} {ext0 ext1 ext2 : List (BitVec 64)}
    {vs0 vs1 vs2 : ArrVals} {rsn p_bv : BitVec 32}
    {mrk' : List (BitVec 8)} {tmp' mclr' arena' ws1' : List (BitVec 32)}
    {tc' tl' mcl' ant' res' : BitVec 64}
    (hs1 : DedStateInv F0 F_cur cut (idx' + 1) hp h0 h1 ext0 ext1 vs0 vs1)
    (hidx_te : idx' < h1.trail_end.toNat)
    (hp_get : (vs1.trail[idx']?.getD 0#32).toNat = p_bv.toNat)
    (hm_p : vs1.mark[p_bv.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hl_p : (vs1.level[p_bv.toNat / 2]?.getD 0#32).toNat = h1.cur_level.toNat)
    (hrsn_get : vs1.reason[p_bv.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn)
    (hhl_eq : hl = (h1.set_tmp_cnt (h1.tmp_cnt - 1#64)).set_ant_sz 0#64)
    (hh2_eq : h2 = anaLitHdr hl mcl' tc' tl' ant' res')
    (hvs2_eq : vs2 = { vs1 with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                                arena := arena', work_stk1 := ws1' })
    (hm6_2 : M6Geom hp ext2) (hext_r12 : M6ExtW2aRel ext1 ext2)
    (hlen2 : AnalyzeRsnOk h2 vs2) (hw2 : DeduceCutCoreInvW F0 F_cur cut h2 vs2)
    (hcov2 : AnaMarksCov h2 mrk' ws1')
    (htl2_ge : hl.tmp_len.toNat ≤ tl'.toNat) (htl2_cv : tl'.toNat ≤ hl.cur_vars.toNat)
    (htc2_ge : hl.tmp_cnt.toNat ≤ tc'.toNat)
    (hrefs2 : arenaClauseRefs h2 arena' = arenaClauseRefs hl vs1.arena)
    (hcl2 : ∀ r ∈ arenaClauseRefs hl vs1.arena,
      arenaClauseSize arena' r = arenaClauseSize vs1.arena r ∧
      arenaClauseGarb arena' r = arenaClauseGarb vs1.arena r ∧
      arenaClauseLits arena' r = arenaClauseLits vs1.arena r)
    (hmp : ∀ v < hl.max_vars.toNat, vs1.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vs1.mark[v]?.getD 0#8)
    (htp : ∀ k < hl.tmp_len.toNat, tmp'[k]? = vs1.tmp_lits[k]?)
    (hnm : ∀ v < hl.max_vars.toNat, vs1.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
      ∃ l ∈ rsnLits vs1.arena rsn, l / 2 = v ∧ v < hl.cur_vars.toNat ∧ v ≠ p_bv.toNat / 2 ∧
        0 < (vs1.level[v]?.getD 0#32).toNat ∧
        (vs1.level[v]?.getD 0#32).toNat ≤ hl.cur_level.toNat)
    (hnt : ∀ j, hl.tmp_len.toNat ≤ j → j < tl'.toNat → let l := (tmp'[j]?.getD 0#32).toNat
      l ∈ rsnLits vs1.arena rsn ∧ l < 2 * hl.cur_vars.toNat ∧ l / 2 ≠ p_bv.toNat / 2 ∧
      vs1.mark[l / 2]?.getD 0#8 = 0#8 ∧ 0 < (vs1.level[l / 2]?.getD 0#32).toNat ∧
      (vs1.level[l / 2]?.getD 0#32).toNat < hl.cur_level.toNat ∧ mrk'[l / 2]?.getD 0#8 ≠ 0#8)
    (hnd_j : ∀ j1 j2, hl.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < tl'.toNat →
      (tmp'[j1]?.getD 0#32).toNat / 2 ≠ (tmp'[j2]?.getD 0#32).toNat / 2)
    (hcnt : tc'.toNat - hl.tmp_cnt.toNat = ((List.range hl.cur_vars.toNat).filter fun w =>
      decide (vs1.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs1.level[w]?.getD 0#32).toNat = hl.cur_level.toNat)).length)
    (hres2 : res' = hl.res_sz + BitVec.ofNat 64 ((List.range hl.cur_vars.toNat).filter
      fun w => decide (vs1.mark[w]?.getD 0#8 = 0#8) &&
        decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hant_spec : ant' = hl.ant_sz + BitVec.ofNat 64
      ((rsnLits vs1.arena rsn).countP fun l =>
        decide (l / 2 < hl.cur_vars.toNat ∧ 0 < (vs1.level[l / 2]?.getD 0#32).toNat ∧
          (vs1.level[l / 2]?.getD 0#32).toNat ≤ hl.cur_level.toNat)))
    (hok_lits : ∀ l ∈ rsnLits vs1.arena rsn, l / 2 < hl.cur_vars.toNat ∧ (l / 2 ≠ p_bv.toNat / 2 →
      (0 < (vs1.level[l / 2]?.getD 0#32).toNat → mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
      (vs1.mark[l / 2]?.getD 0#8 = 0#8 →
        (vs1.level[l / 2]?.getD 0#32).toNat ≤ hl.cur_level.toNat ∧
        (0 < (vs1.level[l / 2]?.getD 0#32).toNat →
          (vs1.level[l / 2]?.getD 0#32).toNat < hl.cur_level.toNat →
          ∃ j, hl.tmp_len.toNat ≤ j ∧ j < tl'.toNat ∧ (tmp'[j]?.getD 0#32).toNat / 2 = l / 2)))) :
    let h3 := h2.set_res_sz (h2.res_sz - 1#64)
    idx' < cut ∧ 0#64 < h2.res_sz ∧
    DedStateInv F0 F_cur cut idx' hp h0 h3 ext0 ext2 vs0 vs2 ∧
    ((rsn &&& pwBinFlag) = 0#32 → rsn.toNat ∈ arenaClauseRefs h3 vs2.arena ∧
      arenaClauseGarb vs2.arena rsn.toNat = false ∧
      h3.ant_sz.toNat = ((arenaClauseLits vs2.arena rsn.toNat).filter fun l =>
        decide (0 < (vs2.level[l / 2]?.getD 0#32).toNat)).length) ∧
    (∀ l ∈ rsnLits vs1.arena rsn, l / 2 ≠ p_bv.toNat / 2 →
      0 < (vs2.level[l / 2]?.getD 0#32).toNat → vs2.mark[l / 2]?.getD 0#8 ≠ 0#8) := by
  intro h3
  have hmaxv := hs1.len.max_vars_lt; unfold dimacsBound at hmaxv
  have hcv_le := hs1.len.cur_vars_le
  have hidx_cut : idx' < cut :=
    hs1.cmcut idx' (Nat.lt_succ_self idx') (by rw [hp_get]; exact hm_p)
      (by rw [hp_get]; exact hl_p)
  have hsucc_eq : dedCurTrailIdxs h1 vs1 (idx' + 1) = dedCurTrailIdxs h1 vs1 idx' ++ [idx'] :=
    dedCurTrailIdxs_succ_true (by rw [hp_get]; exact hm_p) (by rw [hp_get]; exact hl_p)
  have htc1_eq : h1.tmp_cnt.toNat = (dedCurTrailIdxs h1 vs1 idx').length + 1 := by
    rw [hs1.tc_eq, hsucc_eq, List.length_append, List.length_singleton]
  have htc1_le : h1.tmp_cnt.toNat ≤ h1.cur_vars.toNat := by
    have hle_te : (dedCurTrailIdxs h1 vs1 (idx' + 1)).length ≤ h1.trail_end.toNat := by
      unfold dedCurTrailIdxs
      exact Nat.le_trans (List.length_filter_le _ _)
        (by rw [List.length_range]; exact hidx_te)
    have := hs1.tc_eq; have := hs1.len.trail_end_le; omega
  have hstat_l : DedStaticEq h0 hl vs0 vs1 := by
    refine hs1.stat.trans ⟨?_, rfl, rfl, rfl, fun _ _ => rfl, by rw [hhl_eq]; rfl, rfl⟩
    rw [hhl_eq]; exact ⟨rfl, rfl⟩
  have hlen_l : DeduceLengthsOk hl vs1 := by rw [hhl_eq]; exact { hs1.len with }
  have hw_l : DeduceCutCoreInvW F0 F_cur cut hl vs1 := by
    rw [hhl_eq]; exact deduceCutCoreInvW_with_hdr hs1.hw rfl rfl rfl rfl rfl rfl rfl
  have htl_l : hl.tmp_len.toNat = h1.tmp_len.toNat := by rw [hhl_eq]; rfl
  have htc_l : hl.tmp_cnt.toNat = h1.tmp_cnt.toNat - 1 := by
    rw [hhl_eq]; change (h1.tmp_cnt - 1#64).toNat = _
    rw [ded_bv64_sub_toNat (by change 1 ≤ h1.tmp_cnt.toNat; omega)]; rfl
  have hte_l : hl.trail_end = h1.trail_end := by rw [hhl_eq]; rfl
  have hcl_l : hl.cur_level = h1.cur_level := by rw [hhl_eq]; rfl
  have hcv_l : hl.cur_vars = h1.cur_vars := by rw [hhl_eq]; rfl
  have htc_eq_l : hl.tmp_cnt.toNat = (dedCurTrailIdxs hl vs1 idx').length := by
    rw [htc_l, htc1_eq]; unfold dedCurTrailIdxs; rw [hcl_l]; omega
  have hlow_l : DedLowerInv hl vs1 := by
    have hl1 := hs1.low; unfold DedLowerInv at hl1 ⊢; rw [htl_l, hcv_l, hcl_l]; exact hl1
  have hmcov_l : DedMarksCov hl vs1 := by
    have hm1 := hs1.mcov; unfold DedMarksCov at hm1 ⊢; rw [hcv_l, hcl_l, htl_l]; exact hm1
  have hcm_l : DedCurMarksBelow hl vs1 idx' cut := fun j hj hm hl_ => by
    have hc1 := hs1.cmcut j (Nat.lt_succ_of_lt hj)
    rw [← hcl_l] at hc1; exact hc1 hm hl_
  have hres_l : hl.res_sz = BitVec.ofNat 64 ((hl.tmp_len.toNat - 1) + hl.tmp_cnt.toNat + 1) := by
    have hre1 : hl.res_sz = h1.res_sz := by rw [hhl_eq]; rfl
    rw [hre1, hs1.res_eq, htl_l, htc_l]; congr 1; omega
  have hinv_idx := hw_l.reason_inv_cut idx' hidx_cut (by rw [hp_get, hrsn_get]; exact hrsn_ne)
  have hp_lt_hl : p_bv.toNat < 2 * hl.cur_vars.toNat := by
    rw [← hp_get]; exact hw_l.trail_lits_lt idx' (Nat.lt_of_lt_of_le hidx_cut hw_l.cut_le)
  have hp_val_hl : vs1.values[p_bv.toNat]?.getD 0#8 = 1#8 := by
    rw [← hp_get]; exact hw_l.trail_vals_true idx' (Nat.lt_of_lt_of_le hidx_cut hw_l.cut_le)
  have hp_lvl_pos : 0 < (vs1.level[p_bv.toNat / 2]?.getD 0#32).toNat := by
    by_cases hp_pos : 0 < (vs1.level[p_bv.toNat / 2]?.getD 0#32).toNat
    · exact hp_pos
    · exfalso
      have h0' : (vs1.level[p_bv.toNat / 2]?.getD 0#32).toNat = 0 := by omega
      have hr := hw_l.vals_level0_rsn_none p_bv.toNat hp_lt_hl hp_val_hl h0'
      rw [hrsn_get] at hr; exact hrsn_ne hr
  have hcl_pos : 0 < hl.cur_level.toNat := by
    have := hw_l.vals_lvl_le p_bv.toNat hp_lt_hl hp_val_hl; omega
  have hcur_tr_ex : ∀ l ∈ rsnLits vs1.arena rsn, l / 2 ≠ p_bv.toNat / 2 →
      vs1.values[l]?.getD 0#8 = 0xFF#8 ∧
      ((vs1.level[l / 2]?.getD 0#32).toNat = hl.cur_level.toNat →
        ∃ m < idx', (vs1.trail[m]?.getD 0#32).toNat = l ^^^ 1) := by
    intro l hl_ hne
    have hlt_l : l < 2 * hl.cur_vars.toNat := by have := (hok_lits l hl_).1; omega
    by_cases hnb : (rsn &&& pwBinFlag) = 0#32
    · rw [hp_get, hrsn_get, ite_eq_right (fun h => h hnb)] at hinv_idx
      unfold rsnLits at hl_
      rw [ite_eq_right hrsn_ne, ite_eq_right (fun h => h hnb)] at hl_
      rcases hinv_idx.2.2 l hl_ with hpeq | ⟨hf0, hfv⟩ | ⟨m, hm, hmeq, _⟩
      · exact absurd (by rw [hpeq]) hne
      · exact ⟨hfv, fun hcur => absurd (hf0.symm.trans hcur) (Nat.ne_of_lt hcl_pos)⟩
      · have hm_val := hw_l.trail_vals_true m (Nat.lt_trans hm (by rw [hte_l]; exact hidx_te))
        rw [hmeq] at hm_val
        exact ⟨(hw_l.vals_neg_iff l hlt_l).mpr hm_val, fun _ => ⟨m, hm, hmeq⟩⟩
    · rw [hp_get, hrsn_get, ite_eq_left hnb] at hinv_idx
      unfold rsnLits at hl_
      rw [ite_eq_right hrsn_ne, ite_eq_left hnb, List.mem_singleton] at hl_
      subst hl_
      rcases hinv_idx.2.2 with ⟨hf0, hfv⟩ | ⟨m, hm, hmeq, _⟩
      · exact ⟨hfv, fun hcur => absurd (hf0.symm.trans hcur) (Nat.ne_of_lt hcl_pos)⟩
      · have hm_val := hw_l.trail_vals_true m (Nat.lt_trans hm (by rw [hte_l]; exact hidx_te))
        rw [hmeq] at hm_val
        exact ⟨(hw_l.vals_neg_iff (rsn &&& pwLitMask).toNat hlt_l).mpr hm_val,
          fun _ => ⟨m, hm, hmeq⟩⟩
  have hrsn_fals : ∀ l ∈ rsnLits vs1.arena rsn, l / 2 ≠ p_bv.toNat / 2 →
      vs1.values[l]?.getD 0#8 = 0xFF#8 := fun l hl_ hne => (hcur_tr_ex l hl_ hne).1
  have hcur_tr : ∀ l ∈ rsnLits vs1.arena rsn, l / 2 ≠ p_bv.toNat / 2 →
      vs1.mark[l / 2]?.getD 0#8 = 0#8 →
      (vs1.level[l / 2]?.getD 0#32).toNat = hl.cur_level.toNat →
      ∃ m < idx', (vs1.trail[m]?.getD 0#32).toNat / 2 = l / 2 := by
    intro l hl_ hne _ hcur; obtain ⟨m, hm, hmeq⟩ := (hcur_tr_ex l hl_ hne).2 hcur
    exact ⟨m, hm, by rw [hmeq, nat_xor1_div2]⟩
  have hh2_frm : DeduceHdrFrame hl h2 := by
    rw [hh2_eq]; exact deduceHdrFrame_of_anaLitHdr _ _ _ _ _ _
  have hh2_tl : h2.tmp_len = tl' := by rw [hh2_eq]; rfl
  have hh2_tc : h2.tmp_cnt = tc' := by rw [hh2_eq]; rfl
  have hh2_res : h2.res_sz = res' := by rw [hh2_eq]; rfl
  have hvs2_m : vs2.mark = mrk' := by rw [hvs2_eq]
  have hvs2_tmp : vs2.tmp_lits = tmp' := by rw [hvs2_eq]
  have hvs2_ws1 : vs2.work_stk1 = ws1' := by rw [hvs2_eq]
  have hlen2_d : DeduceLengthsOk h2 vs2 := by
    rw [hh2_eq, hvs2_eq]
    exact ded_lengthsOk_analyzeRsn hlen_l (by rw [← hh2_eq, ← hvs2_eq]; exact hlen2)
  have hsk : (p_bv >>> 1#32).toNat = p_bv.toNat / 2 := bv32_lshr1_toNat p_bv
  have hlp_l : SparseWatchLargePairs0 hl vs1 :=
    SparseWatchLargePairs0.congr (by rw [hhl_eq]; rfl) (by rw [hhl_eq]; rfl)
      (by rw [hhl_eq]; rfl) rfl rfl rfl hs1.lp
  obtain ⟨_, _, hlen2', hw2', hcov2', hstat2', htl2_ge1', htl2_cv',
      htc2_eq', hlow2', hmcov2', hcm2', hres2', hall_mrk, hlp2'⟩ :=
    ded_rsn_inv_step (extra := 1) (skip_var := p_bv >>> 1#32) hm6_2 (hs1.ext_rel.trans hext_r12)
      hlen_l hw_l hlp_l hstat_l (by rw [htl_l]; exact hs1.tl_ge)
      (by rw [htl_l, hcv_l]; exact hs1.tl_cv) htc_eq_l
      (by rw [hte_l]; exact Nat.le_of_lt hidx_te) (Nat.le_of_lt hidx_cut) hlow_l hmcov_l hcm_l
      hres_l hh2_frm (by rw [hvs2_eq]) (by rw [hvs2_eq]) (by rw [hvs2_eq])
      (fun a ha => by rw [hvs2_eq]; cases a <;> first | rfl | exact absurd ha (by decide))
      (by rw [hvs2_eq]) (by rw [hvs2_eq])
      (by unfold arenaClauseRefs at hrefs2 ⊢; rw [hvs2_eq]; exact hrefs2) (by rw [hvs2_eq])
      (fun r hr => by rw [hvs2_eq]; exact ⟨(hcl2 r hr).2.1, (hcl2 r hr).2.2⟩)
      hlen2_d hw2 (by rw [hvs2_m, hvs2_ws1]; exact hcov2)
      (by rw [hh2_tl]; exact htl2_ge) (by rw [hh2_tl]; exact htl2_cv)
      (by rw [hh2_tc]; exact htc2_ge) (by rw [hvs2_m]; exact hmp)
      (by rw [hvs2_tmp]; exact htp)
      (by rw [hvs2_m, hsk]; exact hnm) (by rw [hh2_tl, hvs2_tmp, hvs2_m, hsk]; exact hnt)
      (by rw [hh2_tl, hvs2_tmp]; exact hnd_j) (by rw [hh2_tc, hvs2_m]; exact hcnt)
      (by rw [hh2_res, hvs2_m]; exact hres2) (by rw [hvs2_m, hh2_tl, hvs2_tmp, hsk]; exact hok_lits)
      (by rw [hsk]; exact hrsn_fals) (by rw [hsk]; exact hcur_tr)
  have hres_s2 := ded_rsn_lit_resolved_or_falsified (lim := idx') (skip_var := p_bv >>> 1#32)
    hw2' hlow2' hmcov2' (by rw [hlen2'.tmp_lits_len]; exact hlen2'.tmp_len_le)
    (fun l hl_ => by rw [hstat2'.cur_vars, ← hstat_l.cur_vars]; exact (hok_lits l hl_).1)
    (fun l hl_ hne => by
      rw [hsk] at hne
      refine ⟨by rw [hstat2'.values, ← hstat_l.values]; exact hrsn_fals l hl_ hne, fun hcur => ?_⟩
      obtain ⟨m, hm, hmeq⟩ := (hcur_tr_ex l hl_ hne).2
        (by rw [hstat2'.level, ← hstat_l.level, hstat2'.cur_level, ← hstat_l.cur_level] at hcur
            exact hcur)
      exact ⟨m, hm, by rw [hstat2'.trail, ← hstat_l.trail]; exact hmeq⟩)
    hall_mrk (by rw [hstat2'.trail_end, ← hstat_l.trail_end, hte_l]; exact Nat.le_of_lt hidx_te)
  have hs1_to_s2 : ∀ l ∈ dedActiveResolvent h1 vs1 (idx' + 1), l = p_bv.toNat ^^^ 1 ∨
      l ∈ dedActiveResolvent h2 vs2 idx' := by
    intro l hl_
    unfold dedActiveResolvent at hl_ ⊢; rw [List.mem_append] at hl_
    rcases hl_ with hcur | hlow
    · have hsucc := dedCurLits_succ_true (by rw [hp_get]; exact hm_p)
        (by rw [hp_get]; exact hl_p)
      rw [hsucc, hp_get, List.mem_append, List.mem_singleton] at hcur
      rcases hcur with hl' | rfl
      · right; rw [List.mem_append]; left
        unfold dedCurLits at hl' ⊢; rw [List.mem_map] at hl' ⊢
        obtain ⟨j, hj, hjeq⟩ := hl'
        obtain ⟨hj_lt, hj_m, hj_l⟩ := dedCurTrailIdxs_mem_iff.mp hj
        have hj_te := Nat.lt_trans hj_lt hidx_te
        have hj_v := hs1.hw.trail_lits_lt j hj_te
        have hmv1 : h1.max_vars = hl.max_vars := by rw [hhl_eq]; rfl
        refine ⟨j, dedCurTrailIdxs_mem_iff.mpr ⟨hj_lt, ?_, ?_⟩, ?_⟩
        · have hj_lt_m : (vs1.trail[j]?.getD 0#32).toNat / 2 < hl.max_vars.toNat := by
            rw [← hmv1]; omega
          rw [hvs2_m, hstat2'.trail, ← hstat_l.trail, hmp _ hj_lt_m hj_m]; exact hj_m
        · rw [hstat2'.level, ← hstat_l.level, hstat2'.cur_level, ← hstat_l.cur_level, hcl_l,
            hstat2'.trail, ← hstat_l.trail]; exact hj_l
        · rw [hstat2'.trail, ← hstat_l.trail]; exact hjeq
      · exact Or.inl rfl
    · right; rw [List.mem_append]; right
      have htl1' : h1.tmp_len.toNat ≤ vs1.tmp_lits.length := by
        rw [hs1.len.tmp_lits_len]; exact hs1.len.tmp_len_le
      obtain ⟨j, hj1, hj2, hjeq⟩ := (dedLowerLits_mem_iff htl1').mp hlow
      have htl2' : h2.tmp_len.toNat ≤ vs2.tmp_lits.length := by
        rw [hlen2'.tmp_lits_len]; exact hlen2'.tmp_len_le
      refine (dedLowerLits_mem_iff htl2').mpr ⟨j, hj1, Nat.lt_of_lt_of_le hj2
        (by rw [hh2_tl, ← htl_l]; exact htl2_ge), ?_⟩
      rw [hvs2_tmp, htp j (by rw [htl_l]; exact hj2), hjeq]
  have hs1_to_s2' : ∀ l ∈ dedActiveResolvent h1 vs1 (idx' + 1), l = p_bv.toNat ^^^ 1 ∨
      l ∈ dedActiveResolvent h2 vs2 idx' ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := fun l hl_ =>
    match hs1_to_s2 l hl_ with
    | Or.inl h => Or.inl h
    | Or.inr h => Or.inr (Or.inl h)
  have hent_s2 :
      (cnfOfClauses F_cur).EntailsClause (cnfClause (dedActiveResolvent h2 vs2 idx')) := by
    by_cases hnb : (rsn &&& pwBinFlag) = 0#32
    · rw [hp_get, hrsn_get, ite_eq_right (fun h => h hnb)] at hinv_idx
      refine ded_clause_entails_resolve_step (p := p_bv.toNat) hs1.ent
        (hw_l.arena.entails rsn.toNat hinv_idx.1 hinv_idx.2.1) hs1_to_s2' (fun q hq => ?_)
      by_cases hqp : q / 2 = p_bv.toNat / 2
      · rcases hinv_idx.2.2 q hq with hq_eq | ⟨hf0, _⟩ | ⟨m, hm, hmeq, _⟩
        · exact Or.inl hq_eq
        · rw [hqp] at hf0; omega
        · have hidx_eq := hw_l.trail_vars_nodup m idx'
            (Nat.lt_trans hm (by rw [hte_l]; exact hidx_te)) (by rw [hte_l]; exact hidx_te)
            (by rw [hmeq, nat_xor1_div2, hqp, hp_get])
          omega
      · right
        have hq' : q ∈ rsnLits vs1.arena rsn := by
          unfold rsnLits; rw [ite_eq_right hrsn_ne, ite_eq_right (fun h => h hnb)]; exact hq
        exact hres_s2 q hq' (by rw [hsk]; exact hqp)
    · rw [hp_get, hrsn_get, ite_eq_left hnb] at hinv_idx
      let ot := (rsn &&& pwLitMask).toNat
      refine ded_clause_entails_resolve_step (p := p_bv.toNat) hs1.ent hinv_idx.2.1
        hs1_to_s2' (fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hqp | hqot
      · exact Or.inl hqp
      · right; subst hqot
        rcases hinv_idx.2.2 with ⟨hf0, _⟩ | ⟨m, hm, hmeq, _⟩
        · have hot_pos : (vs1.level[ot / 2]?.getD 0#32).toNat = 0 → ot / 2 ≠ p_bv.toNat / 2 :=
            fun h0 heq => by rw [heq] at h0; omega
          have hne := hot_pos hf0
          have hot' : ot ∈ rsnLits vs1.arena rsn := by
            unfold rsnLits; rw [ite_eq_right hrsn_ne, ite_eq_left hnb, List.mem_singleton]
          exact hres_s2 ot hot' (by rw [hsk]; exact hne)
        · have hne : ot / 2 ≠ p_bv.toNat / 2 := fun heq => by
            have hidx_eq := hw_l.trail_vars_nodup m idx'
              (Nat.lt_trans hm (by rw [hte_l]; exact hidx_te)) (by rw [hte_l]; exact hidx_te)
              (by rw [hmeq, nat_xor1_div2, heq, hp_get])
            omega
          have hot' : ot ∈ rsnLits vs1.arena rsn := by
            unfold rsnLits; rw [ite_eq_right hrsn_ne, ite_eq_left hnb, List.mem_singleton]
          exact hres_s2 ot hot' (by rw [hsk]; exact hne)
  have hsum_le : (h2.tmp_len.toNat - 1) + h2.tmp_cnt.toNat ≤ h2.cur_vars.toNat := by
    rw [htc2_eq']
    refine dedActiveResolvent_le_cur_vars
      (by rw [hstat2'.trail_end, ← hstat_l.trail_end, hte_l]; exact Nat.le_of_lt hidx_te)
      htl2_ge1' (by rw [hlen2'.tmp_lits_len]; exact hlen2'.tmp_len_le)
      hlow2' hw2'.trail_lits_lt hw2'.trail_vars_nodup
  have hsum_lt : (h2.tmp_len.toNat - 1) + h2.tmp_cnt.toNat + 1 < 2 ^ 64 := by
    have := hlen2'.max_vars_lt; unfold dimacsBound at this
    have := hlen2'.cur_vars_le; omega
  have hpos_res : 0#64 < h2.res_sz := by
    rw [hres2']
    simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt]
    omega
  have hres_s3 : h3.res_sz = BitVec.ofNat 64 ((h3.tmp_len.toNat - 1) + h3.tmp_cnt.toNat) := by
    have hh3_tl : h3.tmp_len = h2.tmp_len := rfl
    have hh3_tc : h3.tmp_cnt = h2.tmp_cnt := rfl
    have hh3_res : h3.res_sz = h2.res_sz - 1#64 := rfl
    rw [hh3_tl, hh3_tc, hh3_res, hres2']
    apply BitVec.eq_of_toNat_eq
    have h1_le : (1#64 : BitVec 64).toNat ≤
        (BitVec.ofNat 64 (h2.tmp_len.toNat - 1 + h2.tmp_cnt.toNat + 1)).toNat := by
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsum_lt]; omega
    rw [ded_bv64_sub_toNat h1_le]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt,
      Nat.mod_eq_of_lt (by omega : h2.tmp_len.toNat - 1 + h2.tmp_cnt.toNat < 2 ^ 64)]
    omega
  have hh3_frm : DeduceHdrFrame h2 h3 := ⟨rfl, rfl⟩
  have hlp3 : SparseWatchLargePairs0 h3 vs2 :=
    SparseWatchLargePairs0.congr rfl rfl rfl rfl rfl rfl hlp2'
  have hs3_inv : DedStateInv F0 F_cur cut idx' hp h0 h3 ext0 ext2 vs0 vs2 :=
    ⟨hm6_2, hs1.ext_rel.trans hext_r12, ded_lengthsOk_with_res hlen2' _,
     deduceCutCoreInvW_with_hdr hw2' rfl rfl rfl rfl rfl rfl rfl,
     hcov2', hstat2'.trans ⟨hh3_frm, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩,
     htl2_ge1', htl2_cv', htc2_eq', hlow2', hmcov2', hcm2', hent_s2, hres_s3, hlp3⟩
  refine ⟨hidx_cut, hpos_res, hs3_inv, fun hnb => ?_, fun l hl_ hne hp_ => ?_⟩
  · have hrefs_hl : arenaClauseRefs hl vs1.arena = arenaClauseRefs h1 vs1.arena := by
      unfold arenaClauseRefs; rw [hhl_eq]; rfl
    have hnd_hl : ArenaVarsNodup hl vs1.arena := fun r hr hg =>
      hs1.hw.arena_nodup r (hrefs_hl ▸ hr) hg
    have hants := ded_rsn_ant_sz_eq (p_bv := p_bv) (vs2 := vs2) hlen_l hw_l hnd_hl hidx_cut
      hp_get hrsn_get (by rw [hhl_eq]; rfl) (by rw [hvs2_eq])
      (by unfold arenaClauseRefs at hrefs2 ⊢; rw [hvs2_eq]; exact hrefs2)
      (by rw [hvs2_eq]; exact hcl2) hrsn_ne hnb (by rw [hh2_eq]; exact hant_spec)
    have hrefs3 : arenaClauseRefs h3 vs2.arena = arenaClauseRefs h2 vs2.arena := rfl
    have hant3 : h3.ant_sz = h2.ant_sz := rfl
    rw [hrefs3, hant3]; exact hants
  · rw [hsk] at hall_mrk; exact hall_mrk l hl_ hne hp_

/-! ## 5. OTFS Pigeonhole, Entailment & Conflict Preservation -/

public theorem otfs_active_subset_rsn {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx' : Nat} {hp : BitVec 64} {h0 h3 : FullHdr} {ext0 ext3 : List (BitVec 64)}
    {vs0 vs3 : ArrVals} {cref uip : BitVec 32}
    (hs3 : DedStateInv F0 F_cur cut idx' hp h0 h3 ext0 ext3 vs0 vs3)
    (hcur_pos : 0 < h0.cur_level.toNat)
    (hidx_te : idx' < h3.trail_end.toNat) (hidx_cut : idx' < cut)
    (hp_get : (vs3.trail[idx']?.getD 0#32).toNat = uip.toNat)
    (hrsn_get : vs3.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlvl_u : (vs3.level[uip.toNat / 2]?.getD 0#32).toNat = h3.cur_level.toNat)
    (hnb : (cref &&& pwBinFlag) = 0#32)
    (hcref : cref.toNat ∈ arenaClauseRefs h3 vs3.arena)
    (hng : arenaClauseGarb vs3.arena cref.toNat = false)
    (hall_mrk : ∀ l ∈ arenaClauseLits vs3.arena cref.toNat, l / 2 ≠ uip.toNat / 2 →
      0 < (vs3.level[l / 2]?.getD 0#32).toNat → vs3.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hant_eq : h3.ant_sz.toNat = ((arenaClauseLits vs3.arena cref.toNat).filter fun l =>
      decide (0 < (vs3.level[l / 2]?.getD 0#32).toNat)).length)
    (hlt_ant : h3.res_sz < h3.ant_sz) :
    (∀ l ∈ dedActiveResolvent h3 vs3 idx',
      l ∈ (arenaClauseLits vs3.arena cref.toNat).filter fun q =>
        decide (q ≠ uip.toNat ∧ 0 < (vs3.level[q / 2]?.getD 0#32).toNat)) ∧
    ((arenaClauseLits vs3.arena cref.toNat).filter fun q =>
      decide (q ≠ uip.toNat ∧ 0 < (vs3.level[q / 2]?.getD 0#32).toNat)).length =
        h3.res_sz.toNat := by
  have hmaxv := hs3.len.max_vars_lt; unfold dimacsBound at hmaxv
  have hcv_le := hs3.len.cur_vars_le
  have hrsn_ne : cref ≠ 0xFFFFFFFF#32 := fun h => by subst h; simp [pwBinFlag] at hnb
  have hinv := hs3.hw.reason_inv_cut idx' hidx_cut (by rw [hp_get, hrsn_get]; exact hrsn_ne)
  rw [hp_get, hrsn_get, ite_eq_right (fun h => h hnb)] at hinv
  have huip_mem : uip.toNat ∈ arenaClauseLits vs3.arena cref.toNat := by
    have hm := hs3.hw.reason_lit_mem_cut idx' hidx_cut (by rw [hp_get, hrsn_get]; exact hrsn_ne)
      (by rw [hp_get, hrsn_get]; exact hnb)
    rw [hp_get, hrsn_get] at hm; exact hm
  let lits := arenaClauseLits vs3.arena cref.toNat
  let act := lits.filter fun l => decide (0 < (vs3.level[l / 2]?.getD 0#32).toNat)
  let actNoU := lits.filter fun l =>
    decide (l ≠ uip.toNat ∧ 0 < (vs3.level[l / 2]?.getD 0#32).toNat)
  let res := dedActiveResolvent h3 vs3 idx'
  have hnd_lits_vars : (lits.map (· / 2)).Nodup := hs3.hw.arena_nodup cref.toNat hcref hng
  have hnd_lits : lits.Nodup := ded_nodup_of_map_nodup hnd_lits_vars
  have hnd_act : act.Nodup := List.Pairwise.filter _ hnd_lits
  have hnd_actNoU : actNoU.Nodup := List.Pairwise.filter _ hnd_lits
  have huip_pos : 0 < (vs3.level[uip.toNat / 2]?.getD 0#32).toNat := by
    rw [hlvl_u, hs3.stat.cur_level]; exact hcur_pos
  have huip_act : uip.toNat ∈ act := by
    rw [List.mem_filter, decide_eq_true_iff]; exact ⟨huip_mem, huip_pos⟩
  have hcongr_act : act.filter (fun x => decide (x ≠ uip.toNat)) = actNoU := by
    rw [List.filter_filter]
    apply List.filter_congr; intro l _
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff]
  have hlen_act : act.length = actNoU.length + 1 := by
    rw [← hcongr_act]; exact ded_nodup_filter_ne_length uip.toNat hnd_act huip_act
  have hact_sub_res : actNoU ⊆ res := by
    intro q hq
    rw [List.mem_filter, decide_eq_true_iff] at hq
    obtain ⟨hq_mem, hq_ne, hq_pos⟩ := hq
    have hq_div : q / 2 ≠ uip.toNat / 2 :=
      ded_mem_div2_ne_of_map_nodup hnd_lits_vars hq_mem huip_mem hq_ne
    have hq_lt : q < 2 * h3.cur_vars.toNat := hs3.hw.arena.lits_lt cref.toNat hcref hng q hq_mem
    have hq_tr : ∃ m < idx', (vs3.trail[m]?.getD 0#32).toNat = q ^^^ 1 := by
      rcases hinv.2.2 q hq_mem with hq_u | ⟨hf0, _⟩ | ⟨m, hm, hmeq, _⟩
      · exact absurd hq_u hq_ne
      · omega
      · exact ⟨m, hm, hmeq⟩
    obtain ⟨m0, hm0, hm0_eq⟩ := hq_tr
    have hq_f : vs3.values[q]?.getD 0#8 = 0xFF#8 := by
      have hm_val := hs3.hw.trail_vals_true m0 (Nat.lt_trans hm0 hidx_te)
      rw [hm0_eq] at hm_val
      exact (hs3.hw.vals_neg_iff q hq_lt).mpr hm_val
    have htl_len : h3.tmp_len.toNat ≤ vs3.tmp_lits.length := by
      rw [hs3.len.tmp_lits_len]; exact hs3.len.tmp_len_le
    exact dedActiveResolvent_mem_of_pos_lvl hs3.hw hs3.low hs3.mcov htl_len hq_lt hq_f
      (hall_mrk q hq_mem hq_div hq_pos) (fun _ => ⟨m0, hm0, hm0_eq⟩)
  have hle_act_res : actNoU.length ≤ res.length :=
    List.Nodup.length_le_of_subset hnd_actNoU hact_sub_res
  have hres_len_eq : res.length = h3.res_sz.toNat := by
    have htl_len : h3.tmp_len.toNat ≤ vs3.tmp_lits.length := by
      rw [hs3.len.tmp_lits_len]; exact hs3.len.tmp_len_le
    have hres_n : res.length = (h3.tmp_len.toNat - 1) + h3.tmp_cnt.toNat := by
      unfold res dedActiveResolvent dedCurLits
      rw [List.length_append, List.length_map, dedLowerLits_length htl_len, ← hs3.tc_eq]; omega
    have hsum_le : (h3.tmp_len.toNat - 1) + h3.tmp_cnt.toNat ≤ h3.cur_vars.toNat := by
      rw [hs3.tc_eq]
      exact dedActiveResolvent_le_cur_vars (Nat.le_of_lt hidx_te) hs3.tl_ge htl_len
        hs3.low hs3.hw.trail_lits_lt hs3.hw.trail_vars_nodup
    have hsum_lt : (h3.tmp_len.toNat - 1) + h3.tmp_cnt.toNat < 2 ^ 64 := by omega
    rw [hs3.res_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt, hres_n]
  have hlt_nat : h3.res_sz.toNat < act.length := by
    rw [← hant_eq]; exact BitVec.lt_def.mp hlt_ant
  have hact_len_eq : actNoU.length = h3.res_sz.toNat := by omega
  have hnd_res : res.Nodup := by
    have htl_len : h3.tmp_len.toNat ≤ vs3.tmp_lits.length := by
      rw [hs3.len.tmp_lits_len]; exact hs3.len.tmp_len_le
    have hndL := dedLowerLits_vars_nodup hs3.low htl_len
    have hndC : ((dedCurLits h3 vs3 idx').map (· / 2)).Nodup := by
      unfold dedCurLits; rw [List.map_map]
      refine ded_nodup_map_on (fun i hi j hj heq => ?_)
        (List.Pairwise.filter _ List.nodup_range)
      have hi1 := (dedCurTrailIdxs_mem_iff.mp hi).1
      have hj1 := (dedCurTrailIdxs_mem_iff.mp hj).1
      simp only [Function.comp_apply, nat_xor1_div2] at heq
      exact hs3.hw.trail_vars_nodup i j (Nat.lt_trans hi1 hidx_te) (Nat.lt_trans hj1 hidx_te) heq
    have hdisj : ∀ v ∈ (dedLowerLits vs3.tmp_lits h3.tmp_len.toNat).map (· / 2),
        v ∉ (dedCurLits h3 vs3 idx').map (· / 2) := by
      intro v hvL hvC
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hvL
      obtain ⟨j, hj1, hj2, hjeq⟩ := (dedLowerLits_mem_iff htl_len).mp hl
      obtain ⟨l2, hl2, hl2eq⟩ := List.mem_map.mp hvC
      unfold dedCurLits at hl2; obtain ⟨i, hi, hieq⟩ := List.mem_map.mp hl2
      have hci := dedCurTrailIdxs_mem_iff.mp hi
      have hlt := (hs3.low.1 j hj1 hj2).2.2.2.1
      rw [hjeq, ← hl2eq, ← hieq, nat_xor1_div2, hci.2.2] at hlt; omega
    have hnd_vars : (res.map (· / 2)).Nodup := by
      unfold res dedActiveResolvent; rw [List.map_append]
      exact List.nodup_append.mpr ⟨hndC, hndL, fun v hvC w hvL heq => hdisj w hvL (heq ▸ hvC)⟩
    exact ded_nodup_of_map_nodup hnd_vars
  refine ⟨fun x hx => ?_, hact_len_eq⟩
  exact Classical.byContradiction fun hnx => by
    have hsub_er : actNoU ⊆ res.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun heq => hnx (by rw [← heq]; exact hy))).mpr (hact_sub_res hy)
    have hle_er := List.Nodup.length_le_of_subset hnd_actNoU hsub_er
    have her_len := List.length_erase_of_mem hx
    rw [her_len, hact_len_eq, hres_len_eq] at hle_er
    have hx_pos : 0 < res.length := List.length_pos_of_mem hx
    rw [hres_len_eq] at hx_pos
    omega

public theorem otfs_entails_large_of_res_lt_ant {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx' : Nat} {hp : BitVec 64} {h0 h3 : FullHdr} {ext0 ext3 : List (BitVec 64)}
    {vs0 vs3 : ArrVals} {cref uip : BitVec 32}
    (hs3 : DedStateInv F0 F_cur cut idx' hp h0 h3 ext0 ext3 vs0 vs3)
    (hcur_pos : 0 < h0.cur_level.toNat)
    (hidx_te : idx' < h3.trail_end.toNat) (hidx_cut : idx' < cut)
    (hp_get : (vs3.trail[idx']?.getD 0#32).toNat = uip.toNat)
    (hrsn_get : vs3.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlvl_u : (vs3.level[uip.toNat / 2]?.getD 0#32).toNat = h3.cur_level.toNat)
    (hnb : (cref &&& pwBinFlag) = 0#32)
    (hcref : cref.toNat ∈ arenaClauseRefs h3 vs3.arena)
    (hng : arenaClauseGarb vs3.arena cref.toNat = false)
    (hall_mrk : ∀ l ∈ arenaClauseLits vs3.arena cref.toNat, l / 2 ≠ uip.toNat / 2 →
      0 < (vs3.level[l / 2]?.getD 0#32).toNat → vs3.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hant_eq : h3.ant_sz.toNat = ((arenaClauseLits vs3.arena cref.toNat).filter fun l =>
      decide (0 < (vs3.level[l / 2]?.getD 0#32).toNat)).length)
    (hlt_ant : h3.res_sz < h3.ant_sz) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vs3.arena cref.toNat).filter fun l =>
        decide (l ≠ uip.toNat ∧ (0 < (vs3.level[l / 2]?.getD 0#32).toNat ∨
          l = (vs3.arena[cref.toNat + 3]?.getD 0#32).toNat ∨
          l = (vs3.arena[cref.toNat + 4]?.getD 0#32).toNat)))) := by
  obtain ⟨hsub, _⟩ := otfs_active_subset_rsn hs3 hcur_pos hidx_te hidx_cut hp_get hrsn_get hlvl_u
    hnb hcref hng hall_mrk hant_eq hlt_ant
  refine ded_clause_entails_of_subset hs3.ent fun l hl => ?_
  have hmem := hsub l hl
  rw [List.mem_filter, decide_eq_true_iff] at hmem ⊢
  exact ⟨hmem.1, hmem.2.1, Or.inl hmem.2.2⟩

public theorem otfs_entails_bin_of_res_lt_ant {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx' : Nat} {hp : BitVec 64} {h0 h3 : FullHdr} {ext0 ext3 : List (BitVec 64)}
    {vs0 vs3 : ArrVals} {cref uip : BitVec 32}
    (hs3 : DedStateInv F0 F_cur cut idx' hp h0 h3 ext0 ext3 vs0 vs3)
    (hcur_pos : 0 < h0.cur_level.toNat)
    (hidx_te : idx' < h3.trail_end.toNat) (hidx_cut : idx' < cut)
    (hp_get : (vs3.trail[idx']?.getD 0#32).toNat = uip.toNat)
    (hrsn_get : vs3.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlvl_u : (vs3.level[uip.toNat / 2]?.getD 0#32).toNat = h3.cur_level.toNat)
    (hnb : (cref &&& pwBinFlag) = 0#32)
    (hcref : cref.toNat ∈ arenaClauseRefs h3 vs3.arena)
    (hng : arenaClauseGarb vs3.arena cref.toNat = false)
    (hall_mrk : ∀ l ∈ arenaClauseLits vs3.arena cref.toNat, l / 2 ≠ uip.toNat / 2 →
      0 < (vs3.level[l / 2]?.getD 0#32).toNat → vs3.mark[l / 2]?.getD 0#8 ≠ 0#8)
    (hant_eq : h3.ant_sz.toNat = ((arenaClauseLits vs3.arena cref.toNat).filter fun l =>
      decide (0 < (vs3.level[l / 2]?.getD 0#32).toNat)).length)
    (hant3 : h3.ant_sz = 3#64) (hlt_ant : h3.res_sz < h3.ant_sz)
    (f0 f1 : BitVec 32)
    (hf0_mem : f0.toNat ∈ arenaClauseLits vs3.arena cref.toNat)
    (hf1_mem : f1.toNat ∈ arenaClauseLits vs3.arena cref.toNat)
    (hf0_ne : f0 ≠ uip) (hf1_ne : f1 ≠ uip) (hf_ne : f0 ≠ f1)
    (hf0_pos : 0 < (vs3.level[f0.toNat / 2]?.getD 0#32).toNat)
    (hf1_pos : 0 < (vs3.level[f1.toNat / 2]?.getD 0#32).toNat) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat]) := by
  obtain ⟨hsub, hlen⟩ := otfs_active_subset_rsn hs3 hcur_pos hidx_te hidx_cut hp_get hrsn_get hlvl_u
    hnb hcref hng hall_mrk hant_eq hlt_ant
  have hlt3 : h3.res_sz.toNat < 3 := by
    have := BitVec.lt_def.mp hlt_ant; rwa [hant3] at this
  have hne0 : f0.toNat ≠ uip.toNat := fun h => hf0_ne (BitVec.eq_of_toNat_eq h)
  have hne1 : f1.toNat ≠ uip.toNat := fun h => hf1_ne (BitVec.eq_of_toNat_eq h)
  have hne01 : f0.toNat ≠ f1.toNat := fun h => hf_ne (BitVec.eq_of_toNat_eq h)
  let actNoU := (arenaClauseLits vs3.arena cref.toNat).filter fun q =>
    decide (q ≠ uip.toNat ∧ 0 < (vs3.level[q / 2]?.getD 0#32).toNat)
  have hf0_in : f0.toNat ∈ actNoU := by
    rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hf0_mem, hne0, hf0_pos⟩
  have hf1_in : f1.toNat ∈ actNoU := by
    rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hf1_mem, hne1, hf1_pos⟩
  refine ded_clause_entails_of_subset hs3.ent fun l hl => ?_
  have hl_in := hsub l hl
  rcases Classical.em (l = f0.toNat ∨ l = f1.toNat) with heq | hne
  · simpa [List.mem_cons] using heq
  · have hnd3 : ([f0.toNat, f1.toNat, l] : List Nat).Nodup := by
      simp [hne01, Ne.symm (fun h => hne (Or.inl h)), Ne.symm (fun h => hne (Or.inr h))]
    have hsub3 : [f0.toNat, f1.toNat, l] ⊆ actNoU := by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hlen3 : 3 ≤ actNoU.length := List.Nodup.length_le_of_subset hnd3 hsub3
    rw [hlen] at hlen3; omega

/-! ## 4. Callee `DedFocusMem` Call Wrappers -/

public theorem ded_lit_call_wp {Γ : Env}
    (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    {hp : BitVec 64} {lit skip_var : BitVec 32} {h_ptr h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hok : AnaLitOk h vs) (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (htc_lt : h.tmp_cnt.toNat + 1 < 2 ^ 64) (hcfg : h_ptr.CfgEq h)
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (mrk' : List (BitVec 8)) (tmp' ws1' : List (BitVec 32))
      (tc' tl' mcl' ant' res' : BitVec 64) (m' : Mem 64),
      let h' := anaLitHdr h mcl' tc' tl' ant' res'
      let vs' := { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' }
      AnaLitOk h' vs' → AnaMarksCov h' mrk' ws1' →
      h.tmp_len.toNat ≤ tl'.toNat → tl'.toNat ≤ h.tmp_len.toNat + 1 →
      tl'.toNat ≤ h.cur_vars.toNat → h.tmp_cnt.toNat ≤ tc'.toNat →
      ant' = h.ant_sz +
        (if lit.toNat / 2 < h.cur_vars.toNat ∧
            0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
         then 1#64 else 0#64) →
      res' = h.res_sz +
        (if lit.toNat / 2 < h.cur_vars.toNat ∧
            vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
            mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8
         then 1#64 else 0#64) →
      tc' = h.tmp_cnt +
        (if lit.toNat / 2 < h.cur_vars.toNat ∧
            vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
            mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
         then 1#64 else 0#64) →
      (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
        mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) →
      (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) →
      (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
        lit.toNat / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
        0 < (vs.level[v]?.getD 0#32).toNat ∧
        (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) →
      (∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
        (tmp'[j]?.getD 0#32).toNat = lit.toNat ∧ lit.toNat / 2 < h.cur_vars.toNat ∧
        lit.toNat / 2 ≠ skip_var.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
        0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
        (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
        mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) →
      (ok = true → lit.toNat / 2 < h.cur_vars.toNat ∧
        (lit.toNat / 2 ≠ skip_var.toNat →
          (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
            mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
          (vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 →
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
            (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
              tc' = h.tmp_cnt + 1#64) ∧
            (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat →
              tl' = h.tmp_len + 1#64 ∧ tmp'[h.tmp_len.toNat]? = some lit)))) →
      (DedFocusMem hp h_ptr h' ext vs' ⋆ R) m' → Q (ok, ()) m') :
    Γ "kissat_analyze_literal" [i64, i32, i32] [.bool] (hp, lit, skip_var, ()) m Q X :=
  hLit _ m Q X ⟨h, vs,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (deduceArrs.filter (· ∉ anaLitArrs)) vs ⋆ R,
    hok, hcov, htc_lt,
    dedFocusMem_carve_sub anaLitArrs anaLitArrs_sub_deduce anaLitArrs_nodup hcfg hm,
    fun ok mrk' tmp' ws1' tc' tl' mcl' ant' res' m'
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hm' =>
      hk ok mrk' tmp' ws1' tc' tl' mcl' ant' res' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        (dedFocusMem_merge_sub anaLitArrs anaLitArrs_sub_deduce anaLitArrs_nodup hcfg rfl
          (fun a _ hnot => by
            cases a <;> first | rfl | exact absurd (by decide : _ ∈ anaLitArrs) hnot) hm')⟩

public theorem ded_rsn_call_wp {Γ : Env}
    (hRsn : Γ.Has "kissat_analyze_reason" analyzeReasonSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {rsn skip_var : BitVec 32} {h_ptr h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hm6 : M6Geom hp ext) (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (htc_lt : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (href : rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 →
      rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hcfg : h_ptr.CfgEq h) (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (mrk' : List (BitVec 8)) (tmp' mclr' arena' ws1' : List (BitVec 32))
      (tc' tl' mcl' ant' res' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
      let h' := anaLitHdr h mcl' tc' tl' ant' res'
      let vs' := { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                            arena := arena', work_stk1 := ws1' }
      M6Geom hp ext' → M6ExtW2aRel ext ext' →
      AnalyzeRsnOk h' vs' → DeduceCutCoreInvW F0 F_cur cut h' vs' →
      AnaMarksCov h' mrk' ws1' →
      h.tmp_len.toNat ≤ tl'.toNat → tl'.toNat ≤ h.cur_vars.toNat →
      h.tmp_cnt.toNat ≤ tc'.toNat →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      (∀ r ∈ arenaClauseRefs h vs.arena,
        arenaClauseSize arena' r = arenaClauseSize vs.arena r ∧
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r ∧
        arenaClauseLits arena' r = arenaClauseLits vs.arena r) →
      (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
        mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) →
      (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) →
      (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
        ∃ l ∈ rsnLits vs.arena rsn,
          l / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
          0 < (vs.level[v]?.getD 0#32).toNat ∧
          (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) →
      (∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
        let l := (tmp'[j]?.getD 0#32).toNat
        l ∈ rsnLits vs.arena rsn ∧ l < 2 * h.cur_vars.toNat ∧
        l / 2 ≠ skip_var.toNat ∧ vs.mark[l / 2]?.getD 0#8 = 0#8 ∧
        0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
        (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
        mrk'[l / 2]?.getD 0#8 ≠ 0#8) →
      (∀ j1 j2, h.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < tl'.toNat →
        (tmp'[j1]?.getD 0#32).toNat / 2 ≠ (tmp'[j2]?.getD 0#32).toNat / 2) →
      (tc'.toNat - h.tmp_cnt.toNat = ((List.range h.cur_vars.toNat).filter fun w =>
        decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
        decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length) →
      (res' = h.res_sz + BitVec.ofNat 64 ((List.range h.cur_vars.toNat).filter fun w =>
        decide (vs.mark[w]?.getD 0#8 = 0#8) &&
          decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length) →
      (ok = true → rsn ≠ 0xFFFFFFFF#32 ∧
        ant' = h.ant_sz + BitVec.ofNat 64 ((rsnLits vs.arena rsn).countP fun l =>
          decide (l / 2 < h.cur_vars.toNat ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
            (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)) ∧
        ∀ l ∈ rsnLits vs.arena rsn, l / 2 < h.cur_vars.toNat ∧
          (l / 2 ≠ skip_var.toNat →
            (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
            (vs.mark[l / 2]?.getD 0#8 = 0#8 →
              (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
              (0 < (vs.level[l / 2]?.getD 0#32).toNat →
                (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
                ∃ j, h.tmp_len.toNat ≤ j ∧ j < tl'.toNat ∧
                  (tmp'[j]?.getD 0#32).toNat / 2 = l / 2)))) →
      (DedFocusMem hp h_ptr h' ext' vs' ⋆ R) m' → Q (ok, ()) m') :
    Γ "kissat_analyze_reason" [i64, i32, i32] [.bool] (hp, rsn, skip_var, ()) m Q X :=
  hRsn _ m Q X ⟨F0, F_cur, cut, h, ext, vs,
    ArrSet h (deduceArrs.filter (· ∉ analyzeRsnArrs)) vs ⋆ R,
    hm6, hok, hw, hcov, htc_lt, href,
    dedFocusMem_carve_ext_sub analyzeRsnArrs analyzeRsnArrs_sub_deduce analyzeRsnArrs_nodup hcfg hm,
    fun ok mrk' tmp' mclr' arena' ws1' tc' tl' mcl' ant' res' ext' m'
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hm' =>
      hk ok mrk' tmp' mclr' arena' ws1' tc' tl' mcl' ant' res' ext' m'
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
        (dedFocusMem_merge_ext_sub analyzeRsnArrs analyzeRsnArrs_sub_deduce analyzeRsnArrs_nodup
          hcfg rfl (fun a _ hnot => by
            cases a <;> first | rfl | exact absurd (by decide : _ ∈ analyzeRsnArrs) hnot) hm')⟩

public theorem ded_clear_call_wp {Γ : Env}
    (hClr : Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec)
    {hp : BitVec 64} {h_ptr h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hok : ResetAnaOk h vs) (hcfg : h_ptr.CfgEq h)
    (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m)
    (hk : ∀ (mrk' : List (BitVec 8)) (m' : Mem 64),
      let h' := h.set_min_clr_len 0#64
      let vs' := { vs with mark := mrk' }
      mrk'.length = h.max_vars.toNat →
      (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 = 0#8) →
      (∀ i < h.min_clr_len.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < h.cur_vars.toNat →
        mrk'[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#8 = 0#8) →
      (AnaMarksCov h vs.mark vs.work_stk1 → MrkZero h mrk') →
      (DedFocusMem hp h_ptr h' ext vs' ⋆ R) m' → Q () m') :
    Γ "kissat_reset_analyzed" [i64] [] (hp, ()) m Q X :=
  hClr _ m Q X ⟨h, vs,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (deduceArrs.filter (· ∉ resetAnaArrs)) vs ⋆ R,
    hok, dedFocusMem_carve_sub resetAnaArrs resetAnaArrs_sub_deduce resetAnaArrs_nodup hcfg hm,
    fun mrk' m' h1 h2 h3 h4 hm' =>
      hk mrk' m' h1 h2 h3 h4 (dedFocusMem_merge_sub resetAnaArrs resetAnaArrs_sub_deduce
        resetAnaArrs_nodup hcfg rfl (fun a _ hnot => by
          cases a <;> first | rfl | exact absurd (by decide : _ ∈ resetAnaArrs) hnot) hm')⟩

public theorem ded_otfs_bin_call_wp {Γ : Env}
    (hBin : Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {hp : BitVec 64} {cref uip : BitVec 32} {h_ptr h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat) (hiu_cut : idx_u < cut)
    (htrl_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hrsn_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlvl_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hent : ∀ f0 f1 : BitVec 32,
      f0.toNat ∈ arenaClauseLits vs.arena cref.toNat →
      f1.toNat ∈ arenaClauseLits vs.arena cref.toNat →
      f0 ≠ uip → f1 ≠ uip → f0 ≠ f1 →
      0 < (vs.level[f0.toNat / 2]?.getD 0#32).toNat →
      0 < (vs.level[f1.toNat / 2]?.getD 0#32).toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat]))
    (hcfg : h_ptr.CfgEq h) (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr)
      (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)) (m' : Mem 64),
      let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort', glue_used := gu' }
      OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      gu'[23]? = vs.glue_used[23]? →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
      (DedFocusMem hp h_ptr h' ext vs' ⋆ R) m' → Q (ok, ()) m') :
    Γ "kissat_binary_on_the_fly_strengthen" [i64, i32, i32] [.bool] (hp, cref, uip, ()) m Q X :=
  hBin _ m Q X ⟨F0, F_cur, cut, idx_u, h, vs,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (deduceArrs.filter (· ∉ otfsBinArrs)) vs ⋆ R,
    hok, hw, hcref, hng, huip_lt, hiu_cut, htrl_u, hrsn_u, hlvl_u, hent,
    dedFocusMem_carve_sub otfsBinArrs otfsBinArrs_sub_deduce otfsBinArrs_nodup hcfg hm,
    fun ok h' flags' arena' wvec' wstk' wsort' gu' m' h1 h2 h3 h4 hgu h5 h6 h7 hm' =>
      hk ok h' flags' arena' wvec' wstk' wsort' gu' m' h1 h2 h3 h4 hgu h5 h6 h7
        (dedFocusMem_merge_sub otfsBinArrs otfsBinArrs_sub_deduce otfsBinArrs_nodup
          (hcfg.trans h1.cfg) h1.cfg (fun a _ hnot => by
            cases a <;> first | rfl | exact absurd (by decide : _ ∈ otfsBinArrs) hnot) hm')⟩

public theorem ded_otfs_large_call_wp {Γ : Env}
    (hLarge : Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {hp : BitVec 64} {cref uip : BitVec 32} {h_ptr h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hok : OtfsLargeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hlp : SparseWatchLargePairs0 h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat) (hiu_cut : idx_u < cut)
    (htrl_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hrsn_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlvl_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits vs.arena cref.toNat).filter fun l =>
        decide (l ≠ uip.toNat ∧ (0 < (vs.level[l / 2]?.getD 0#32).toNat ∨
          l = (vs.arena[cref.toNat + 3]?.getD 0#32).toNat ∨
          l = (vs.arena[cref.toNat + 4]?.getD 0#32).toNat)))))
    (hcfg : h_ptr.CfgEq h) (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr)
      (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)) (m' : Mem 64),
      let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort', glue_used := gu' }
      OtfsLargeHdrPres h h' → OtfsLargeOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      gu'[23]? = vs.glue_used[23]? →
      SparseWatchLargePairs0 h' vs' →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → cref.toNat ∈ arenaClauseRefs h' arena' ∧
        arenaClauseGarb arena' cref.toNat = false ∧
        ∀ l ∈ arenaClauseLits arena' cref.toNat,
          vs'.values[l]?.getD 0#8 = 0xFF#8 ∧
          ((vs'.level[l / 2]?.getD 0#32).toNat = h'.cur_level.toNat →
            ∃ m < idx_u, (vs'.trail[m]?.getD 0#32).toNat = l ^^^ 1)) →
      (DedFocusMem hp h_ptr h' ext vs' ⋆ R) m' → Q (ok, ()) m') :
    Γ "kissat_large_on_the_fly_strengthen" [i64, i32, i32] [.bool] (hp, cref, uip, ()) m Q X :=
  hLarge _ m Q X ⟨F0, F_cur, cut, idx_u, h, vs,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (deduceArrs.filter (· ∉ otfsLargeArrs)) vs ⋆ R,
    hok, hw, hlp, hcref, hng, huip_lt, hiu_cut, htrl_u, hrsn_u, hlvl_u, hent,
    dedFocusMem_carve_sub otfsLargeArrs otfsLargeArrs_sub_deduce otfsLargeArrs_nodup hcfg hm,
    fun ok h' flags' arena' wvec' wstk' wsort' gu' m' h1 h2 h3 h4 hgu h5 h6 h7 hm' =>
      hk ok h' flags' arena' wvec' wstk' wsort' gu' m' h1 h2 h3 h4 hgu h5 h6 h7
        (dedFocusMem_merge_sub otfsLargeArrs otfsLargeArrs_sub_deduce otfsLargeArrs_nodup
          (hcfg.trans h1.cfg) h1.cfg (fun a _ hnot => by
            cases a <;> first | rfl | exact absurd (by decide : _ ∈ otfsLargeArrs) hnot) hm')⟩

public theorem ded_otfs_subsume_call_wp {Γ : Env}
    (hSub : Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp old_ctype old_cref : BitVec 64} {new_confl : BitVec 32} {to_bin : Bool}
    {h_ptr h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hok : OtfsSubsumeOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hlp : SparseWatchLargePairs0 h vs)
    (hng_old : old_ctype = 2#64 → old_cref ≠ 0xFFFFFFFF#64 →
      arenaClauseGarb vs.arena old_cref.toNat = false)
    (hpre : old_ctype = 2#64 → old_cref ≠ 0xFFFFFFFF#64 →
      old_cref.toNat ∈ arenaClauseRefs h vs.arena ∧
      (to_bin = false → new_confl.toNat ∈ arenaClauseRefs h vs.arena) ∧
      ∀ idx < h.trail_end.toNat,
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        let rsn := vs.reason[v]?.getD 0xFFFFFFFF#32
        (idx < cut ∨ (vs.level[v]?.getD 0#32).toNat < h.cur_level.toNat) →
        rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ old_cref.toNat)
    (hcfg : h_ptr.CfgEq h) (hm : (DedFocusMem hp h_ptr h ext vs ⋆ R) m)
    (hk : ∀ (arena' : List (BitVec 32)) (ag' ni' nr' : BitVec 64) (m' : Mem 64),
      let h' := otfsSubsumeHdr h ag' nr' ni'
      let vs' := { vs with arena := arena' }
      OtfsSubsumeOk h' vs' → DeduceCutCoreInvW F0 F_cur cut h' vs' →
      SparseWatchLargePairs0 h' vs' →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      (∀ r ∈ arenaClauseRefs h vs.arena,
        arenaClauseLits arena' r = arenaClauseLits vs.arena r ∧
        ((old_ctype = 2#64 → r ≠ old_cref.toNat) →
          arenaClauseGarb arena' r = arenaClauseGarb vs.arena r)) →
      (DedFocusMem hp h_ptr h' ext vs' ⋆ R) m' → Q () m') :
    Γ "kissat_on_the_fly_subsume" [i64, i32, i64, i64, .bool] []
      (hp, new_confl, old_ctype, old_cref, to_bin, ()) m Q X :=
  hSub _ m Q X ⟨F0, F_cur, cut, h, vs,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (deduceArrs.filter (· ∉ otfsSubsumeArrs)) vs ⋆ R,
    hok, hw, hpre,
    dedFocusMem_carve_sub otfsSubsumeArrs otfsSubsumeArrs_sub_deduce otfsSubsumeArrs_nodup hcfg hm,
    fun arena' ag' ni' nr' m' h1 h2 h3 h4 hm' =>
      let h' := otfsSubsumeHdr h ag' nr' ni'
      let vs' := { vs with arena := arena' }
      have hlp' : SparseWatchLargePairs0 h' vs' :=
        ded_sparseWatchLargePairs0_of_lits hlp hw h2
          (Nat.le_trans hok.arena_len_le (Nat.le_of_eq hok.arena_len_arr.symm))
          (Nat.le_trans h1.arena_len_le (Nat.le_of_eq h1.arena_len_arr.symm))
          rfl rfl rfl rfl h3 fun r hr hng' => by
            by_cases hcond : old_ctype = 2#64 ∧ r = old_cref.toNat
            · rcases hcond with ⟨hct2, rfl⟩
              have hwf := h2.arena.refs_wf old_cref.toNat (h3 ▸ hr)
              have hcap := h1.arena_cap_lt; unfold dimacsBound at hcap
              have hne : old_cref ≠ 0xFFFFFFFF#64 := fun heq => by
                dsimp only [h', vs'] at hwf h1
                have h42 : old_cref.toNat = 4294967295 :=
                  heq ▸ (rfl : (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295)
                have hlt : old_cref.toNat < (otfsSubsumeHdr h ag' nr' ni').arena_len.toNat := by
                  have := hwf.2.1; have := hwf.2.2.1; omega
                have := Nat.lt_of_lt_of_le hlt h1.arena_len_le
                omega
              exact ⟨hng_old hct2 hne, (h4 old_cref.toNat hr).1⟩
            · refine ⟨?_, (h4 r hr).1⟩
              rw [← (h4 r hr).2 (fun hct2 heq => hcond ⟨hct2, heq⟩)]
              exact hng'
      hk arena' ag' ni' nr' m' h1 h2 hlp' h3 h4
        (dedFocusMem_merge_sub otfsSubsumeArrs otfsSubsumeArrs_sub_deduce otfsSubsumeArrs_nodup
          hcfg rfl (fun a _ hnot => by
            cases a <;> first | rfl | exact absurd (by decide : _ ∈ otfsSubsumeArrs) hnot) hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
