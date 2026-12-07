/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClauseCtx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Src.Learn
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Modular Phases for `kissat_learn_clause` (`Proofs.Learn.LearnClausePhases`)

FrameCalc (`framecalc.check = true`) proofs for:
1. `learn_unit_wp`: `tmp_len == 1` unit chrono-backtrack, assignment, `iterating = 1`, and eager
   subsumption.
2. `learn_ins_body_wp`: inner insertion-sort loop body moving the maximum-level tail literal to
   slot `1`.
3. `learn_pre_gc_wp`: pre-add headroom check with optional `defrag` and `kissat_reduce(h, true)`.
4. `learn_retry_step_wp`: single step of the 3-step `defrag` / `reduce(true)` / `reduce_purge`
   retry ladder.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, zero hub imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_mul4_div4
open LeanQbe.T.FC.Ext LeanQbe.T.Examples.Kissat.Src.Learn

c0_subexpr! learnUnitSub from kissat_learn_clause_body at [to_jnz, jnzT]
c0_subexpr_slice! learnScanSub from kissat_learn_clause_body at
  [to_jnz, jnzF]
  cut [raw k at [to_group, body 0, to_group, body 0]]
c0_subexpr_slice! learnPreGcSub from kissat_learn_clause_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_group]
  cut [raw k at [body 0]]
c0_subexpr! learnRetryStepSub from kissat_learn_clause_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_group, body 0, to_group,
    body 0, entry, to_jnz, jnzT, to_jnz, jnzT, entry]
private c0_subexpr! learnGcCheckSub from learnRetryStepSub at [to_jnz, jnzF, body 0]
private c0_subexpr! learnOptDefragSub from learnRetryStepSub at [to_jnz, jnzT, entry]

/-! ## 1. Unit Branch (`tmp_len == 1`: `learn_unit_wp`) -/

private theorem hdr_set_iterating_self (h : FullHdr) : h.set_iterating h.iterating = h := by
  cases h; rfl

private theorem hdr_set_wusable_zero {h : FullHdr} (hz : h.wusable = 0#64) :
    h.set_wusable 0#64 = h := by
  cases h; dsimp only at hz; subst hz; rfl

public theorem learn_unit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {uip : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hDnl : ∀ a m Q X, learnDnlSpecWith F a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, learnBtSpecWith F a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAsgn : ∀ a m Q X, learnAsgnSpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hEsub : ∀ a m Q X, learnEsubSpecWith F a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X)
    (hinv : LearnClauseOtfsInvW F0 F_cur hp h ext vs)
    (hcur_pos : 0 < h.cur_level.toNat) (htl_is1 : h.tmp_len.toNat = 1)
    (huip_0 : vs.tmp_lits[0]? = some uip) (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take h.tmp_len.toNat).map BitVec.toNat)))
    (hm : (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' → Q (r, ()) m') :
    wp Γ Q X (learnUnitSub hp h.values uip) m := by
  have hlen := hinv.lengths
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hlen.cur_vars_le
  have huip_in : 1 ≤ vs.tmp_lits.length := by
    rw [hlen.tmp_lits_len]; have := hlen.tmp_len_le; omega
  have hent_unit : (cnfOfClauses F_cur).EntailsClause (cnfClause [uip.toNat]) := by
    rwa [htl_is1, list_take1_eq huip_in huip_0] at hent
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  refine hDnl _ _ _ _ ⟨h, ext, vs, R, hlen, hm, fun nlvl_u m' _ hnlvl_bds hm' => ?_⟩
  have hnlvl_lt : nlvl_u.toNat < h.cur_level.toNat :=
    (hnlvl_bds hcur_pos (by simpa using hcur_pos)).2
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  refine hBt _ _ _ _ ⟨F0, F_cur, h, ext, vs, R, hinv,
    fun _ => by have := hinv.core.cur_level_le; have := hlen.trail_end_le; omega, hm', ?_⟩
  intro te' prop' cl' unass' ta' ba' hl' qsi' qss' vs_bt m_bt _ hbt hm_bt
  let h_bt := backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss'
  have hbt_sp := learnSparse_of_backtrack hinv hbt hnlvl_lt
  have hcl_lt : h_bt.cur_level.toNat < h.cur_level.toNat := by
    rw [hbt.cur_level_eq]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hnlvl_lt
  have hws1_bt : vs_bt.work_stk1 = vs.work_stk1 := hbt.unowned_eq .work_stk1 (by decide)
  have hws2_bt : vs_bt.work_stk2 = vs.work_stk2 := hbt.unowned_eq .work_stk2 (by decide)
  have hgu_bt : vs_bt.glue_used[23]? = vs.glue_used[23]? :=
    congrArg (·[23]?) (hbt.unowned_eq .glue_used (by decide))
  have htmp_bt : vs_bt.tmp_lits = vs.tmp_lits := hbt.unowned_eq .tmp_lits (by decide)
  have hm_bt' : (LearnClauseMem hp h_bt ext vs_bt ⋆ (F hp h_bt ⋆ R)) m_bt := hm_bt
  clear hm_bt
  have huip_vbd : (uip.setWidth 64).toNat < vs_bt.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := uip.isLt; omega),
      hbt_sp.lengths.values_len]
    change uip.toNat < 2 * h.max_vars.toNat; omega
  have hbt_vp : h_bt.values = h.values := rfl
  replace hm_bt' := learnMem_extract_values hm_bt'
  rw [hbt_vp] at hm_bt'
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [← hbt_vp] at hm_bt'
        exact hQ 0#64 h_bt ext vs_bt m_bt
          ⟨rfl, Or.inl rfl, rfl, Nat.le_refl _, rfl, rfl, hws1_bt, hws2_bt, hgu_bt,
            (fun hc => by cases hc), (fun _ => hbt_sp), (fun hc => by cases hc)⟩
          (learnMem_repack_values hm_bt')
    · ftactic =>
        have huip_z : vs_bt.values[uip.toNat]?.getD 0#8 = 0#8 := by
          have hraw : (vs_bt.values[(uip.setWidth 64).toNat]'huip_vbd).signExtend 32 = 0#32 := by
            assumption
          have h0 := (i8_sext32_eq0 _).mp hraw
          have hidx : (uip.setWidth 64).toNat = uip.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := uip.isLt; omega)]
          rw [List.getElem?_eq_getElem (by rwa [← hidx]), Option.getD_some]
          rwa [getElem_congr_idx hidx] at h0
        rw [← hbt_vp] at hm_bt'
        replace hm_bt' := learnMem_repack_values hm_bt'
        have hte_lt : h_bt.trail_end.toNat < h_bt.cur_vars.toNat :=
          learnOtfs_trail_end_lt_of_unassigned
            (ReduceSparseCoreInvW.toLearnSparse hbt_sp.core).toLearnOtfsCoreInvW huip_lt huip_z
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        refine hAsgn _ _ _ _ ⟨h_bt, ext, vs_bt, R, hbt_sp.lengths, hm_bt', ?_⟩
        rw [ite_eq_right (fun hbad => by
          simp only [huip_z, ne_eq, not_true_eq_false, or_false] at hbad
          change h.cur_vars.toNat ≤ uip.toNat / 2 ∨ h.max_vars.toNat ≤ h_bt.trail_end.toNat at hbad
          change h_bt.trail_end.toNat < h.cur_vars.toNat at hte_lt; omega)]
        intro unass' unfl' qsi' qss' qf' ql' hl' flags' qp' qn' hp' ps' phases' m_f
          hfl' hph' hqp' hqn' hhp' hps' _ _ _ hm_f
        let h_fin := assignLvlDeactHdr h_bt unass' unfl' qsi' qss' qf' ql' hl'
        let vs_fin :=
          assignLvlDeactArrVals h_bt vs_bt uip 0xFFFFFFFF#32 0#32 flags' qp' qn' hp' ps' phases'
        have hfin_sp := learnSparse_of_assignLvl hbt_sp (rsn := 0xFFFFFFFF#32) (alvl := 0#32)
          (unass' := unass') (unfl' := unfl') (qsi' := qsi') (qss' := qss') (qf' := qf')
          (ql' := ql') (hl' := hl') hfl' hph' hqp' hqn' hhp' hps' huip_lt huip_z (Nat.zero_le _)
          (fun h0 => by simp at h0) (fun _ => hent_unit)
          (fun h0 _ => by simp at h0) (fun h0 _ _ => by simp at h0)
        have hm_f' : (LearnClauseMem hp h_fin ext vs_fin ⋆ (F hp h_fin ⋆ R)) m_f := hm_f
        clear hm_f
        refine wp_join_state0 (fun it_v : BitVec 64 => fun m_it =>
          (LearnClauseMem hp (h_fin.set_iterating it_v) ext vs_fin ⋆ (F hp h_fin ⋆ R)) m_it) ?_ ?_
        · intro _ it_v m_it hm_it
          rw [Blocks.get_here]
          let h_it := h_fin.set_iterating it_v
          have hit_sp := learnSparse_of_set_iterating hfin_sp it_v
          have htmp_lt : ∀ k < h_it.tmp_len.toNat,
              (vs_fin.tmp_lits[k]?.getD 0#32).toNat < 2 * h_it.max_vars.toNat := fun k hk => by
            have hk0 : k = 0 := by change k < h.tmp_len.toNat at hk; omega
            subst hk0
            change (vs_bt.tmp_lits[0]?.getD 0#32).toNat < 2 * h.max_vars.toNat
            rw [htmp_bt, huip_0, Option.getD_some]; omega
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          refine hEsub _ _ _ _ ⟨F0, F_cur, h_it, ext, vs_fin, R, hit_sp, htmp_lt,
            fun hlt => absurd hlt (by decide), by rwa [← hF hp h_fin h_it ⟨rfl, rfl, rfl⟩], ?_⟩
          intro h_sub vs_sub m_sub hpst_es hm_sub
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hQ 1#64 h_sub ext vs_sub m_sub
                ⟨(show h.CfgEq h_sub from hpst_es.cfg_eq), Or.inr (Or.inl rfl), hpst_es.cur_vars_eq,
                  hpst_es.fuel_eq ▸ Nat.le_refl _, hpst_es.probing_eq, hpst_es.min_clr_len_eq,
                  hpst_es.work_stk1_eq.trans hws1_bt, hpst_es.work_stk2_eq.trans hws2_bt,
                  hpst_es.glue_used23_eq.trans hgu_bt,
                  (fun hc => by cases hc), (fun hc => by cases hc),
                  (fun _ => ⟨hpst_es.sparse, hpst_es.cur_level_eq.symm ▸ hcl_lt⟩)⟩
                hm_sub
        · intro Jit hJit
          replace hm_f' := learnMem_focus_hdr hm_f'
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine hJit 1#64 _ (learnMem_unfocus_hdr ?_)
                change (Eq ((h_fin.set_iterating 1#64).toBytes.At hp) ⋆
                  (array64 (hp - 2304#64) ext ⋆ ArrSet h_fin learnClauseArrays vs_fin ⋆
                    (F hp h_fin ⋆ R))) _
                clear hm_f'; simp only [sep_assoc]; assumption
            · ftactic =>
                exact hJit h_fin.iterating m_f
                  (by rw [hdr_set_iterating_self]; exact learnMem_unfocus_hdr hm_f')

/-! ## 2. O(n) Max-Level Tail Scan & Swap (`learn_scan_wp`) -/

private theorem bv64_mul4_div4 {k : BitVec 64} (hk : k.toNat < 2 ^ 60) :
    (k * 4#64).toNat / 4 = k.toNat := by
  have h4 : (k * 4#64).toNat = 4 * k.toNat := by
    rw [BitVec.toNat_mul]; simp only [BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h4]; omega

private theorem lc_zext_lshr1_mul4_div4 (y : BitVec 32) :
    ((y.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4 = y.toNat / 2 := by
  have hy := y.isLt
  have h1 : (1#32 : BitVec 32).signExtend 64 = 1#64 := by decide
  rw [h1]
  have hsh := bv32_zext64_lshr_1 y
  rw [bv64_mul4_div4 (by rw [hsh]; omega), hsh]

private theorem lc_swap1_perm_lt {α : Type} (xs : List α) {b : Nat}
    (hb0 : 0 < b) (hb : b < xs.length) :
    List.Perm ((xs.set 0 (xs[b]'hb)).set b (xs[0]'(by omega))) xs := by
  let mid := (xs.drop 1).take (b - 1)
  let suf := xs.drop (b + 1)
  have hmid : mid.length = b - 1 := by simp [mid]; omega
  have hsuf : suf.length = xs.length - b - 1 := by simp [suf]; omega
  have hsplit : ∀ (ys : List α) (x y : α) (_hl : ys.length = xs.length),
      ys[0]'(by omega) = x → ys[b]'(by omega) = y →
      (∀ j (hj : j < ys.length), j ≠ 0 → j ≠ b → ys[j]'hj = xs[j]'(by omega)) →
      ys = (x :: (mid ++ [y])) ++ suf := by
    intro ys x y hl hy0 hyb hoth
    refine List.ext_getElem (by
      simp only [List.length_append, List.length_cons, List.length_nil, hmid, hsuf]; omega)
      fun j hj1 _ => ?_
    by_cases h0 : j = 0
    · subst j
      rw [List.getElem_append_left (by simp only [List.length_cons, List.length_append]; omega)]
      simp [hy0]
    · by_cases h3 : j < b
      · cases j with
        | zero => exact absurd rfl h0
        | succ j' =>
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_cons, List.length_nil, hmid]; omega)]
          rw [List.getElem_cons_succ, List.getElem_append_left (by simp only [hmid]; omega)]
          simp only [mid, List.getElem_take, List.getElem_drop, show 1 + j' = j' + 1 by omega]
          exact hoth (j' + 1) hj1 h0 (by omega)
      · by_cases h4 : j = b
        · subst j
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_cons, List.length_nil, hmid]; omega)]
          rw [List.getElem_cons_succ, List.getElem_append_right (by simp only [hmid]; omega)]
          simp only [hmid, Nat.succ_sub_one, Nat.sub_self, List.getElem_cons_zero, hyb]
        · rw [List.getElem_append_right (by
            simp only [List.length_append, List.length_cons, List.length_nil, hmid]; omega)]
          simp only [suf, List.getElem_drop, List.length_cons, List.length_append,
            List.length_nil, hmid, show b + 1 + (j - (b - 1 + 1 + 1)) = j by omega]
          exact hoth j hj1 h0 h4
  have hxs := hsplit xs (xs[0]'(by omega)) (xs[b]'hb) rfl rfl rfl (fun _ _ _ _ => rfl)
  have hsw := hsplit ((xs.set 0 (xs[b]'hb)).set b (xs[0]'(by omega))) (xs[b]'hb)
    (xs[0]'(by omega)) (by simp)
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega)])
    (by rw [List.getElem_set_self (by simp; omega)])
    (fun j _ hj0 hjb => by
      rw [List.getElem_set_ne (Ne.symm hjb), List.getElem_set_ne (Ne.symm hj0)])
  have h1 : List.Perm (mid ++ [xs[0]'(by omega)]) (xs[0]'(by omega) :: mid) := by simp
  have h2 : List.Perm (xs[b]'hb :: mid) (mid ++ [xs[b]'hb]) := by
    simpa using (List.perm_middle (l₁ := mid) (l₂ := []) (a := xs[b]'hb)).symm
  have hp : List.Perm ((xs[b]'hb :: (mid ++ [xs[0]'(by omega)])) ++ suf)
      ((xs[0]'(by omega) :: (mid ++ [xs[b]'hb])) ++ suf) :=
    ((h1.cons _).trans ((List.Perm.swap _ _ mid).trans (h2.cons _))).append_right suf
  exact (List.Perm.of_eq hsw).trans (hp.trans (List.Perm.of_eq hxs.symm))

private theorem lc_swap1_tpi {xs : List (BitVec 32)} {n q : Nat}
    (hq1 : 1 < q) (hqn : q < n) (hn : n ≤ xs.length) :
    LcTpi xs ((xs.set q (xs[1]'(by omega))).set 1 (xs[q]'(by omega))) n := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · cases xs with
    | nil => simp at hn; omega
    | cons x0 tail =>
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hq0 : 0 < q' := by omega
      have hqn' : q' < n' := by omega
      have hn' : n' ≤ tail.length := by simp at hn; omega
      have htl : (tail.take n').length = n' := List.length_take_of_le hn'
      have hb_t : q' < (tail.take n').length := by omega
      change (x0 :: ((tail.set q' (tail[0]'(by omega))).set 0 (tail[q']'(by omega))).take n').Perm
        (x0 :: tail.take n')
      refine List.Perm.cons x0 ?_
      have heq : ((tail.set q' (tail[0]'(by omega))).set 0 (tail[q']'(by omega))).take n' =
          (((tail.take n').set 0 ((tail.take n')[q']'hb_t)).set q'
            ((tail.take n')[0]'(by omega))) := by
        refine List.ext_getElem (by simp [htl]; omega) fun j hj1 _ => ?_
        simp only [List.length_take, List.length_set] at hj1
        have hj_n : j < n' := by omega
        rw [List.getElem_take]
        by_cases hj0 : j = 0
        · subst hj0
          rw [List.getElem_set_self (by simp; omega), List.getElem_set_ne (by omega),
            List.getElem_set_self (by simp; omega), List.getElem_take]
        · by_cases hjq : j = q'
          · subst hjq
            rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega),
              List.getElem_set_self (by simp; omega), List.getElem_take]
          · rw [List.getElem_set_ne (Ne.symm hj0), List.getElem_set_ne (Ne.symm hjq),
              List.getElem_set_ne (Ne.symm hjq), List.getElem_set_ne (Ne.symm hj0),
              List.getElem_take]
      rw [heq]
      exact lc_swap1_perm_lt (tail.take n') hq0 hb_t

public theorem learn_scan_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R_tl : Mem 64 → Prop} {m : Mem 64}
    (htl_ge2 : 2 ≤ h.tmp_len.toNat) (htl_cv : h.tmp_len.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hcur_pos : 0 < h.cur_level.toNat)
    (htmp_len_arr : vs.tmp_lits.length = h.max_vars.toNat)
    (hll : vs.level.length = h.max_vars.toNat)
    (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hlits : ∀ k < h.tmp_len.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (htail_lv : ∀ k, 1 ≤ k → k < h.tmp_len.toNat →
      lcLv vs.level (vs.tmp_lits[k]?.getD 0#32) < h.cur_level.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.level vs.level ⋆ R_tl) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ (t2 : List (BitVec 32)) (ml_bv : BitVec 64) (m2 : Mem 64),
      LcTpi vs.tmp_lits t2 h.tmp_len.toNat →
      (∀ j, 1 ≤ j → j < h.tmp_len.toNat →
        lcLv vs.level (t2[j]?.getD 0#32) ≤ lcLv vs.level (t2[1]?.getD 0#32)) →
      ml_bv.toNat = lcLv vs.level (t2[1]?.getD 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t2 ⋆
        array (t := i32) h.level vs.level ⋆ R_tl) m2 →
      wp Γ Q X (k (ml_bv, ())) m2) :
    wp Γ Q X (learnScanSub hp h.tmp_lits h.level k) m := by
  unfold dimacsBound at hmv
  have hback : (h.cur_level - 1#64).toNat = h.cur_level.toNat - 1 :=
    bv64_sub1_toNat_of_pos hcur_pos
  have h1_t : 1 < vs.tmp_lits.length := by omega
  let x1 := vs.tmp_lits[1]'h1_t
  have hx1_4 : vs.tmp_lits[4 / 4]'(by omega) = x1 := rfl
  have hx1_lt : x1.toNat < 2 * h.cur_vars.toNat := by
    have h1 := hlits 1 (by omega)
    rwa [List.getElem?_eq_getElem h1_t, Option.getD_some] at h1
  have hx1_lidx := lc_zext_lshr1_mul4_div4 x1
  have hx1_lbd : ((x1.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4 <
      vs.level.length := by rw [hx1_lidx, hll]; omega
  have hx1_v : x1.toNat / 2 < vs.level.length := by rw [hll]; omega
  let lv1_32 := vs.level[((x1.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) *
    4#64).toNat / 4]'hx1_lbd
  have hlv1_nat : (lv1_32.setWidth 64).toNat = lcLv vs.level x1 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := lv1_32.isLt; omega)]
    dsimp only [lv1_32]
    rw [getElem_congr_idx (hj := hx1_v) hx1_lidx]
    unfold lcLv; rw [List.getElem?_eq_getElem hx1_v, Option.getD_some]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i64, i32, i64])
        (α := BitVec 64 × BitVec 32 × BitVec 64 × List (BitVec 32))
        (fun st => (st.1, st.2.1, st.2.2.1, ()))
        (fun (_q_v, _jl_v, ml_v, t2) m2 =>
          LcTpi vs.tmp_lits t2 h.tmp_len.toNat ∧
          (∀ j, 1 ≤ j → j < h.tmp_len.toNat →
            lcLv vs.level (t2[j]?.getD 0#32) ≤ lcLv vs.level (t2[1]?.getD 0#32)) ∧
          ml_v.toNat = lcLv vs.level (t2[1]?.getD 0#32) ∧
          ml_v.toNat < h.cur_level.toNat ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t2 ⋆
            array (t := i32) h.level vs.level ⋆ R_tl) m2)
        ?_ ?_
      · rintro _ ⟨_q_v, _jl_v, ml_v, t2⟩ m2 ⟨ht2, hmax, hml_eq, hml_lt, hm2⟩
        rw [Blocks.get_here]
        refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
          (fun ml_out m_out => m_out = m2 ∧ ml_out = ml_v)
          (fun _ ml_out m_out ⟨hm_out, hml_o⟩ => by
            rcases hm_out.symm with rfl; rcases hml_o.symm with rfl; rw [Blocks.get_here]
            exact hk t2 ml_v m2 ht2 hmax hml_eq hm2)
          fun _ _hJml => ?_
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨rfl, rfl⟩
      · intro Jsc hJsc
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_state (ts := [i64, i32, i64, i64])
                (α := BitVec 64 × BitVec 32 × BitVec 64 × BitVec 64)
                (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
                (fun (qF, jlF, mlF, _iF) mF =>
                  mF = m ∧ 1 ≤ qF.toNat ∧ qF.toNat < h.tmp_len.toNat ∧
                  jlF = vs.tmp_lits[qF.toNat]?.getD 0#32 ∧
                  mlF.toNat = lcLv vs.level jlF ∧
                  ∀ j, 1 ≤ j → j < h.tmp_len.toNat →
                    lcLv vs.level (vs.tmp_lits[j]?.getD 0#32) ≤ mlF.toNat)
                ?_ ?_
              · rintro _ ⟨qF, jlF, mlF, _iF⟩ mF ⟨hmF, hqF1, hqFn, hjlF, hmlF, hmaxF⟩
                rcases hmF.symm with rfl; rw [Blocks.get_here]; dsimp only
                have hqF_len : qF.toNat < vs.tmp_lits.length := by omega
                have hjlF_idx : jlF = vs.tmp_lits[qF.toNat]'hqF_len := by
                  rw [hjlF, List.getElem?_eq_getElem hqF_len, Option.getD_some]
                have hqF_lt_c : mlF.toNat < h.cur_level.toNat := by
                  have h1 := htail_lv qF.toNat hqF1 hqFn
                  rwa [← hjlF, ← hmlF] at h1
                refine wp_join_state0
                  (fun t2 : List (BitVec 32) => fun m2 =>
                    LcTpi vs.tmp_lits t2 h.tmp_len.toNat ∧
                    (∀ j, 1 ≤ j → j < h.tmp_len.toNat →
                      lcLv vs.level (t2[j]?.getD 0#32) ≤ lcLv vs.level (t2[1]?.getD 0#32)) ∧
                    mlF.toNat = lcLv vs.level (t2[1]?.getD 0#32) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t2 ⋆
                      array (t := i32) h.level vs.level ⋆ R_tl) m2)
                  (fun _ t2 m2 ⟨ht2, hmax, hml_t2, hm2⟩ => by
                    rw [Blocks.get_here, wp_jump]
                    exact hJsc (qF, jlF, mlF, t2) m2 ⟨ht2, hmax, hml_t2, hqF_lt_c, hm2⟩)
                  fun _ hJsw => ?_
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hq_ne1 : qF ≠ 1#64 := by assumption
                      have hq_gt1 : 1 < qF.toNat := by
                        have : qF.toNat ≠ 1 := fun h1 => hq_ne1 (BitVec.eq_of_toNat_eq h1)
                        omega
                      have hq_idx : (qF * 4#64).toNat / 4 = qF.toNat := bv64_mul4_div4 (by omega)
                      let t_sw := (vs.tmp_lits.set qF.toNat x1).set 1 jlF
                      have htpi : LcTpi vs.tmp_lits t_sw h.tmp_len.toNat := by
                        dsimp only [t_sw, x1]; rw [hjlF_idx]
                        exact lc_swap1_tpi hq_gt1 hqFn (by omega)
                      have ht1_eq : t_sw[1]?.getD 0#32 = jlF := by
                        dsimp only [t_sw]
                        rw [List.getElem?_set_self (by simp; omega), Option.getD_some]
                      have hmax_sw : ∀ j, 1 ≤ j → j < h.tmp_len.toNat →
                          lcLv vs.level (t_sw[j]?.getD 0#32) ≤
                            lcLv vs.level (t_sw[1]?.getD 0#32) := fun j hj1 hjn => by
                        rw [ht1_eq, ← hmlF]
                        by_cases hj_is1 : j = 1
                        · subst hj_is1; rw [ht1_eq, hmlF]; exact Nat.le_refl _
                        · dsimp only [t_sw]
                          rw [List.getElem?_set_ne (Ne.symm hj_is1)]
                          by_cases hj_isq : j = qF.toNat
                          · subst hj_isq
                            rw [List.getElem?_set_self (by omega), Option.getD_some]
                            have h1 := hmaxF 1 (Nat.le_refl _) (by omega)
                            rwa [List.getElem?_eq_getElem h1_t, Option.getD_some] at h1
                          · rw [List.getElem?_set_ne (Ne.symm hj_isq)]
                            exact hmaxF j hj1 hjn
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hJsw t_sw _
                            ⟨htpi, hmax_sw, by rw [ht1_eq]; exact hmlF, ?_⟩
                          dsimp only [t_sw, x1]
                          rw [← hq_idx]
                          framecalc
                  · ftactic =>
                      have hq_eq1 : qF = 1#64 := by assumption
                      have hq_nat1 : qF.toNat = 1 := by rw [hq_eq1]; rfl
                      have h1_get : vs.tmp_lits[1]?.getD 0#32 = jlF := by
                        rw [hjlF]; simp only [hq_nat1]
                      exact hJsw vs.tmp_lits m
                        ⟨lcTpi_refl _ _, fun j hj1 hjn => by
                          rw [h1_get, ← hmlF]; exact hmaxF j hj1 hjn,
                         by rw [h1_get]; exact hmlF, hm⟩
              · intro Jbrk hJbrk
                refine wp_while_state (ts := [i64, i32, i64, i64])
                  (α := BitVec 64 × BitVec 32 × BitVec 64 × BitVec 64)
                  (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
                  (fun st => h.tmp_len.toNat - st.2.2.2.toNat)
                  (fun (qI, jlI, mlI, i) mI =>
                    mI = m ∧ 2 ≤ i.toNat ∧ i.toNat ≤ h.tmp_len.toNat ∧
                    1 ≤ qI.toNat ∧ qI.toNat < i.toNat ∧
                    jlI = vs.tmp_lits[qI.toNat]?.getD 0#32 ∧
                    mlI.toNat = lcLv vs.level jlI ∧
                    ∀ k, 1 ≤ k → k < i.toNat →
                      lcLv vs.level (vs.tmp_lits[k]?.getD 0#32) ≤ mlI.toNat)
                  ?_ ?_
                · intro _ hLi
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have h1_get0 : x1 = vs.tmp_lits[(1#64).toNat]?.getD 0#32 := by
                        change x1 = vs.tmp_lits[1]?.getD 0#32
                        rw [List.getElem?_eq_getElem h1_t, Option.getD_some]
                      refine hLi (1#64, x1, lv1_32.setWidth 64, 2#64) m
                        ⟨rfl, by decide, htl_ge2, by decide, by decide, h1_get0, hlv1_nat,
                          fun k hk1 hk2 => ?_⟩
                      have hk : k = 1 := by simp only [BitVec.reduceToNat] at hk2; omega
                      subst hk
                      rw [hlv1_nat, List.getElem?_eq_getElem h1_t, Option.getD_some]
                      exact Nat.le_refl _
                · rintro _ ⟨qI, jlI, mlI, i⟩ mI
                    ⟨hmI, hi2, hi_le, hqI1, hqI_lt, hjlI, hmlI, hmaxI⟩ hLi
                  rcases hmI.symm with rfl; rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hi_lt : i.toNat < h.tmp_len.toNat := by assumption
                        have hi_t : i.toNat < vs.tmp_lits.length := by omega
                        have hi_idx : (i * 4#64).toNat / 4 = i.toNat := bv64_mul4_div4 (by omega)
                        have hi_bd : (i * 4#64).toNat / 4 < vs.tmp_lits.length := by rwa [hi_idx]
                        let xi := vs.tmp_lits[(i * 4#64).toNat / 4]'hi_bd
                        have hxi_eq : xi = vs.tmp_lits[i.toNat]'hi_t := getElem_congr_idx hi_idx
                        have hxi_lt : xi.toNat < 2 * h.cur_vars.toNat := by
                          have h1 := hlits i.toNat hi_lt
                          rw [List.getElem?_eq_getElem hi_t, Option.getD_some] at h1
                          rwa [hxi_eq]
                        have hxi_lidx := lc_zext_lshr1_mul4_div4 xi
                        have hxi_lbd : ((xi.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) *
                            4#64).toNat / 4 < vs.level.length := by rw [hxi_lidx, hll]; omega
                        have hxi_v : xi.toNat / 2 < vs.level.length := by rw [hll]; omega
                        let lxi_32 := vs.level[((xi.setWidth 64 >>>
                          (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4]'hxi_lbd
                        have hlxi_nat : (lxi_32.setWidth 64).toNat = lcLv vs.level xi := by
                          rw [BitVec.toNat_setWidth,
                            Nat.mod_eq_of_lt (by have := lxi_32.isLt; omega)]
                          dsimp only [lxi_32]
                          rw [getElem_congr_idx (hj := hxi_v) hxi_lidx]
                          unfold lcLv; rw [List.getElem?_eq_getElem hxi_v, Option.getD_some]
                        have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
                        have hxi_get : xi = vs.tmp_lits[i.toNat]?.getD 0#32 := by
                          rw [List.getElem?_eq_getElem hi_t, Option.getD_some, hxi_eq]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state (ts := [i64, i32, i64])
                              (α := BitVec 64 × BitVec 32 × BitVec 64)
                              (fun st => (st.1, st.2.1, st.2.2, ()))
                              (fun (qN, jlN, mlN) mN =>
                                mN = m ∧ 1 ≤ qN.toNat ∧ qN.toNat < i.toNat + 1 ∧
                                jlN = vs.tmp_lits[qN.toNat]?.getD 0#32 ∧
                                mlN.toNat = lcLv vs.level jlN ∧
                                ∀ k, 1 ≤ k → k < i.toNat + 1 →
                                  lcLv vs.level (vs.tmp_lits[k]?.getD 0#32) ≤ mlN.toNat)
                              ?_ ?_
                            · rintro _ ⟨qN, jlN, mlN⟩ mN ⟨hmN, hqN1, hqNn, hjlN, hmlN, hmaxN⟩
                              rcases hmN.symm with rfl; rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hLi (qN, jlN, mlN, i + 1#64) m
                                    (by dsimp only; rw [hi1]; omega)
                                    ⟨rfl, by rw [hi1]; omega, by rw [hi1]; omega,
                                      hqN1, by rw [hi1]; exact hqNn, hjlN, hmlN,
                                      by rw [hi1]; exact hmaxN⟩
                            · intro _ hJnx
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hge_back : (h.cur_level - 1#64).toNat ≤
                                        (lxi_32.setWidth 64).toNat := by grind (instances := 0)
                                    exact hJbrk (i, xi, lxi_32.setWidth 64, i) m
                                      ⟨rfl, by omega, hi_lt, hxi_get, hlxi_nat, fun j hj1 hjn => by
                                        have hlt := htail_lv j hj1 hjn; omega⟩
                                · ftactic =>
                                    have hgt_ml : mlI.toNat < (lxi_32.setWidth 64).toNat := by
                                      grind (instances := 0)
                                    exact hJnx (i, xi, lxi_32.setWidth 64) m
                                      ⟨rfl, by omega, by omega, hxi_get, hlxi_nat,
                                        fun k hk1 hk2 => by
                                          by_cases hki : k = i.toNat
                                          · subst hki
                                            rw [List.getElem?_eq_getElem hi_t, Option.getD_some,
                                              ← hxi_eq, hlxi_nat]
                                            exact Nat.le_refl _
                                          · exact Nat.le_trans (hmaxI k hk1 (by omega))
                                              (Nat.le_of_lt hgt_ml)⟩
                                · ftactic =>
                                    have hle_ml : ¬ mlI.toNat < (lxi_32.setWidth 64).toNat := by
                                      grind (instances := 0)
                                    exact hJnx (qI, jlI, mlI) m
                                      ⟨rfl, hqI1, by omega, hjlI, hmlI,
                                        fun k hk1 hk2 => by
                                          by_cases hki : k = i.toNat
                                          · subst hki
                                            rw [List.getElem?_eq_getElem hi_t, Option.getD_some,
                                              ← hxi_eq, ← hlxi_nat]
                                            omega
                                          · exact hmaxI k hk1 (by omega)⟩
                    · ftactic =>
                        have hi_ge : ¬ i.toNat < h.tmp_len.toNat := by assumption
                        have hi_eq : i.toNat = h.tmp_len.toNat := by omega
                        rw [hi_eq] at hqI_lt hmaxI
                        exact hJbrk (qI, jlI, mlI, i) m
                          ⟨rfl, hqI1, hqI_lt, hjlI, hmlI, hmaxI⟩
          · ftactic =>
              have h1_get : vs.tmp_lits[1]?.getD 0#32 = x1 := by
                rw [List.getElem?_eq_getElem h1_t, Option.getD_some]
              have h1_lt_c : (lv1_32.setWidth 64).toNat < h.cur_level.toNat := by
                rw [hlv1_nat, ← h1_get]; exact htail_lv 1 (Nat.le_refl _) htl_ge2
              exact hJsc (1#64, x1, lv1_32.setWidth 64, vs.tmp_lits) m
                ⟨lcTpi_refl _ _, fun j hj1 hjn => by
                  rw [h1_get, ← hlv1_nat]
                  have hlt := htail_lv j hj1 hjn
                  grind (instances := 0),
                 by rw [h1_get]; exact hlv1_nat, h1_lt_c, hm⟩

/-! ## 3. Pre-Add Headroom GC (`learn_pre_gc_wp`) -/

/-- Shared post-`reduce`/`reduce_purge` exit-and-guard proof used by both pre-GC and retry loop. -/
private theorem learn_gc_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt rr : BitVec 64}
    {h h_r : FullHdr} {ext_r : List (BitVec 64)} {vs vs_r : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_r : Mem 64} (J_ok : Cont [])
    (hcfg : h.CfgEq h_r) (hr_sp : LearnClauseSparseInvW F0 F_cur hp h_r ext_r vs_r)
    (_hr_dom : rr = 0#64 ∨ rr = 1#64 ∨ rr = 20#64) (hr_20 : rr = 20#64 → F0.Unsat)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (hr_cl_le : h_r.cur_level.toNat ≤ nlvl.toNat)
    (hr_cv : h_r.cur_vars = h.cur_vars) (hr_fu : h_r.fuel.toNat ≤ h.fuel.toNat)
    (hr_tmp : vs_r.tmp_lits = tmp_sw) (hr_tl : h_r.tmp_len = h.tmp_len)
    (hr_prb : h_r.probing = h.probing) (hr_mcl : h_r.min_clr_len = h.min_clr_len)
    (hr_ws1 : vs_r.work_stk1 = vs.work_stk1) (hr_ws2 : vs_r.work_stk2 = vs.work_stk2)
    (hr_gu : vs_r.glue_used[23]? = vs.glue_used[23]?)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hr_pos : 0 < h_r.cur_level.toNat →
      h_r.cur_level = nlvl ∧ vs_r.values = vals_bt ∧ vs_r.level = lvl_bt ∧
      vs_r.trail = trl_bt ∧ h_r.trail_end = te_bt)
    (hm_r : (LearnClauseMem hp h_r ext_r vs_r ⋆ (F hp h ⋆ R)) m_r)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' → Q (r, ()) m')
    (hJ_ok : ∀ m', (LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_r ext_r vs_r ∧ (LearnClauseMem hp h_r ext_r vs_r ⋆ (F hp h ⋆ R)) m') → J_ok () m') :
    wp Γ Q X (learnGcCheckSub hp h.values uip nlvl (J_ok, ()) rr) m_r := by
  have hcl_lt_h : h_r.cur_level.toNat < h.cur_level.toNat := Nat.lt_of_le_of_lt hr_cl_le hnlvl_lt
  have hvals_ptr : h_r.values = h.values := congrArg FullHdrCfg.values hcfg
  have huip_vbd : (uip.setWidth 64).toNat < vs_r.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := uip.isLt; omega),
      hr_sp.lengths.values_len]
    have hcv_le := hr_sp.lengths.cur_vars_le; rw [hr_cv] at hcv_le; omega
  replace hm_r := learnMem_focus_hdr hm_r
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h20 : rr = 20#64 := by assumption
        exact hQ 20#64 h_r ext_r vs_r m_r
          ⟨hcfg, Or.inr (Or.inr rfl), hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu,
            (fun _ => ⟨hr_20 h20, hr_sp, hcl_lt_h⟩),
            (fun hc => by cases hc), (fun hc => by cases hc)⟩
          (by rw [← hF hp h h_r ⟨hcfg, hr_cv, hr_mcl⟩]; exact learnMem_unfocus_hdr hm_r)
    · ftactic =>
        exact hQ 0#64 h_r ext_r vs_r m_r
          ⟨hcfg, Or.inl rfl, hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu,
            (fun hc => by cases hc), (fun _ => hr_sp), (fun hc => by cases hc)⟩
          (by rw [← hF hp h h_r ⟨hcfg, hr_cv, hr_mcl⟩]; exact learnMem_unfocus_hdr hm_r)
    · ftactic =>
        exact hQ 1#64 h_r ext_r vs_r m_r
          ⟨hcfg, Or.inr (Or.inl rfl), hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu,
            (fun hc => by cases hc), (fun hc => by cases hc), (fun _ => ⟨hr_sp, hcl_lt_h⟩)⟩
          (by rw [← hF hp h h_r ⟨hcfg, hr_cv, hr_mcl⟩]; exact learnMem_unfocus_hdr hm_r)
    · ftactic =>
        have hcl_eq : h_r.cur_level = nlvl := by assumption
        replace hm_r := learnMem_extract_values (learnMem_unfocus_hdr hm_r)
        rw [hvals_ptr] at hm_r
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← hvals_ptr] at hm_r
              exact hQ 1#64 h_r ext_r vs_r m_r
                ⟨hcfg, Or.inr (Or.inl rfl), hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu,
                  (fun hc => by cases hc), (fun hc => by cases hc), (fun _ => ⟨hr_sp, hcl_lt_h⟩)⟩
                (by rw [← hF hp h h_r ⟨hcfg, hr_cv, hr_mcl⟩]; exact learnMem_repack_values hm_r)
          · ftactic =>
              rw [← hvals_ptr] at hm_r
              obtain ⟨_, hr_vals, hr_lvl, hr_trl, hr_te⟩ := hr_pos (hcl_eq ▸ hnlvl_pos)
              exact ⟨⟨hcfg, hr_sp, hcl_eq, hr_cv, hr_fu, hr_tmp, hr_tl, hr_vals, hr_lvl, hr_trl,
                hr_te, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu⟩, learnMem_repack_values hm_r⟩

/-- Helper executing `if (h->wusable > 0) kissat_defrag_vectors(h);` and jumping to `Jd`. -/
private theorem learn_opt_defrag_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt : BitVec 64}
    {h h_c : FullHdr} {ext_c : List (BitVec 64)} {vs vs_c : ArrVals}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_c : Mem 64} (Jd : Cont [])
    (hDefrag : ∀ a m Q X, learnDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hpre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_c ext_c vs_c)
    (hm_c : (LearnClauseMem hp h_c ext_c vs_c ⋆ (F hp h ⋆ R)) m_c)
    (hJd : ∀ h_d vs_d m_d,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_d ext_c vs_d →
      (LearnClauseMem hp h_d ext_c vs_d ⋆ (F hp h ⋆ R)) m_d → Jd () m_d) :
    wp Γ Q X (learnOptDefragSub hp (Jd, ())) m_c := by
  replace hm_c := learnMem_focus_hdr hm_c
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        refine hDefrag _ _ _ _ ⟨h_c, ext_c, vs_c, R, hpre.sparse.lengths,
          SparseWatchesInv.toLayout hpre.sparse.core.watches,
          by
            rw [← hF hp h h_c ⟨hpre.cfg_eq, hpre.cur_vars_eq, hpre.min_clr_len_eq⟩]
            exact learnMem_unfocus_hdr hm_c, ?_⟩
        intro wvec' wstk' wsort' wlen' m_d _ _ hwl' hlay' _ hsame' hm_d
        let h_d := defragHdr h_c wlen'
        let vs_d : ArrVals :=
          { vs_c with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        have hd_sp := learnSparse_of_defrag hpre.sparse hwl' hlay' hsame'
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hJd h_d vs_d m_d
              ⟨hpre.cfg_eq, hd_sp, hpre.cur_level_eq, hpre.cur_vars_eq, hpre.fuel_le, hpre.tmp_eq,
                hpre.tmp_len_eq, hpre.vals_eq, hpre.lvl_eq, hpre.trl_eq, hpre.te_eq,
                hpre.probing_eq, hpre.min_clr_len_eq, hpre.work_stk1_eq, hpre.work_stk2_eq,
                hpre.glue_used23_eq⟩
              (by
                rwa [← hF hp h h_d ⟨hpre.cfg_eq, hpre.cur_vars_eq, hpre.min_clr_len_eq⟩] at hm_d)
    · ftactic => exact hJd h_c vs_c m_c hpre (learnMem_unfocus_hdr hm_c)

public theorem learn_pre_gc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt : BitVec 64}
    {h h_bt : FullHdr} {ext : List (BitVec 64)} {vs vs_bt : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_bt : Mem 64}
    (hDefrag : ∀ a m Q X, learnDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hRed : ∀ a m Q X, learnRedSpecWith F a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X)
    (hbt_pre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_bt ext vs_bt)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (hm_bt : (LearnClauseMem hp h_bt ext vs_bt ⋆ (F hp h ⋆ R)) m_bt)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' → Q (r, ()) m')
    {k : Expr Val Cont [i64]}
    (hk : ∀ h_gc ext_gc vs_gc m_gc,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_gc ext_gc vs_gc →
      (LearnClauseMem hp h_gc ext_gc vs_gc ⋆ (F hp h ⋆ R)) m_gc → wp Γ Q X k m_gc) :
    wp Γ Q X (learnPreGcSub hp h.values uip nlvl k) m_bt := by
  refine wp_join_state0 (fun st : FullHdr × List (BitVec 64) × ArrVals => fun m_gc =>
    LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 st.2.1 st.2.2 ∧
    (LearnClauseMem hp st.1 st.2.1 st.2.2 ⋆ (F hp h ⋆ R)) m_gc) ?_ ?_
  · intro _ ⟨h_gc, ext_gc, vs_gc⟩ m_gc ⟨hgc_pre, hm_gc⟩
    dsimp only at hgc_pre hm_gc; rw [Blocks.get_here]
    exact hk h_gc ext_gc vs_gc m_gc hgc_pre hm_gc
  · intro Jgc hJgc
    refine wp_join_state0 (fun _ : Unit => fun m_in => m_in = m_bt) ?_ ?_
    · intro _ _ m_in hmin
      rcases hmin.symm with rfl; rw [Blocks.get_here]
      refine wp_join_state0 (fun st : FullHdr × ArrVals => fun m_d =>
        LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 ext st.2 ∧
        (LearnClauseMem hp st.1 ext st.2 ⋆ (F hp h ⋆ R)) m_d) ?_ ?_
      · intro _ ⟨h_d, vs_d⟩ m_d ⟨hd_pre, hm_d⟩
        dsimp only at hd_pre hm_d; rw [Blocks.get_here]
        refine wp_join_state0 (fun st : FullHdr × List (BitVec 64) × ArrVals => fun m_3 =>
          LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 st.2.1 st.2.2 ∧
          (LearnClauseMem hp st.1 st.2.1 st.2.2 ⋆ (F hp h ⋆ R)) m_3) ?_ ?_
        · intro _ ⟨h_3, ext_3, vs_3⟩ m_3 ⟨h3_pre, hm_3⟩
          dsimp only at h3_pre hm_3; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hJgc (h_3, ext_3, vs_3) m_3 ⟨h3_pre, hm_3⟩
        · intro J3 hJ3
          replace hm_d := learnMem_focus_hdr hm_d
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                refine hRed _ _ _ _ ⟨rfl, F0, F_cur, h_d, ext, vs_d, R, hd_pre.sparse,
                  by
                    rw [← hF hp h h_d ⟨hd_pre.cfg_eq, hd_pre.cur_vars_eq, hd_pre.min_clr_len_eq⟩]
                    exact learnMem_unfocus_hdr hm_d, ?_⟩
                intro rr h_r ext_r vs_r m_r hpst hm_r
                exact learn_gc_check_wp hF J3 (hd_pre.cfg_eq.trans hpst.cfg_eq) hpst.sparse
                  hpst.ret_cases hpst.unsat_of_20 hnlvl_pos hnlvl_lt
                  (by rw [← hd_pre.cur_level_eq]; exact hpst.cur_level_le)
                  (hpst.cur_vars_eq.trans hd_pre.cur_vars_eq)
                  (Nat.le_trans hpst.fuel_le hd_pre.fuel_le)
                  (hpst.tmp_eq.trans hd_pre.tmp_eq) (hpst.tmp_len_eq.trans hd_pre.tmp_len_eq)
                  (hpst.probing_eq.trans hd_pre.probing_eq)
                  (hpst.min_clr_len_eq.trans hd_pre.min_clr_len_eq)
                  (hpst.work_stk1_eq.trans hd_pre.work_stk1_eq)
                  (hpst.work_stk2_eq.trans hd_pre.work_stk2_eq)
                  (hpst.glue_used23_eq.trans hd_pre.glue_used23_eq) huip_lt
                  (fun hpos => by
                    obtain ⟨h1, h2, h3, h4, h5⟩ := hpst.trail_pres hpos
                    exact ⟨h1.trans hd_pre.cur_level_eq, h2.trans hd_pre.vals_eq,
                      h3.trans hd_pre.lvl_eq, h4.trans hd_pre.trl_eq, h5.trans hd_pre.te_eq⟩)
                  (by
                    rwa [← hF hp h h_r ⟨hd_pre.cfg_eq.trans hpst.cfg_eq,
                      hpst.cur_vars_eq.trans hd_pre.cur_vars_eq,
                      hpst.min_clr_len_eq.trans hd_pre.min_clr_len_eq⟩] at hm_r)
                  hQ (fun m' hst => hJ3 (h_r, ext_r, vs_r) m' hst)
            · ftactic => exact hJ3 (h_d, ext, vs_d) m_d ⟨hd_pre, learnMem_unfocus_hdr hm_d⟩
      · intro Jdef hJdef
        exact learn_opt_defrag_wp hF Jdef hDefrag hbt_pre hm_bt
          (fun h_d vs_d m_d hd hm => hJdef (h_d, vs_d) m_d ⟨hd, hm⟩)
    · intro J_in hJ_in
      have hm_btf := learnMem_focus_hdr hm_bt
      clear hm_bt
      sym =>
        fsteps_nogrp
        · ftactic => exact hJ_in () m_bt rfl
        · ftactic => exact hJ_in () m_bt rfl
        · ftactic =>
            exact hJgc (h_bt, ext, vs_bt) m_bt ⟨hbt_pre, learnMem_unfocus_hdr hm_btf⟩

/-! ## 4. 3-Step Retry Loop Step (`learn_retry_step_wp`) -/

public theorem learn_retry_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl step te_bt : BitVec 64}
    {h h_lp : FullHdr} {ext_lp : List (BitVec 64)} {vs vs_lp : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hDefrag : ∀ a m Q X, learnDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hRed : ∀ a m Q X, learnRedSpecWith F a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X)
    (hRedPurge : ∀ a m Q X, learnRedPurgeSpecWith F a m Q X →
      Γ "kissat_reduce_purge" [i64] [i64] a m Q X)
    (hlp_pre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_lp ext_lp vs_lp)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (hmL : (LearnClauseMem hp h_lp ext_lp vs_lp ⋆ (F hp h ⋆ R)) mL)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' → Q (r, ()) m')
    (J1 : Cont [])
    (hJ1 : ∀ h_pre ext_pre vs_pre m_pre,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_pre ext_pre vs_pre →
      (LearnClauseMem hp h_pre ext_pre vs_pre ⋆ (F hp h ⋆ R)) m_pre → J1 () m_pre) :
    wp Γ Q X (learnRetryStepSub hp h.values uip nlvl step (J1, ())) mL := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_state0 (fun st : FullHdr × ArrVals => fun m_d =>
          LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 ext_lp st.2 ∧
          (LearnClauseMem hp st.1 ext_lp st.2 ⋆ (F hp h ⋆ R)) m_d) ?_ ?_
        · intro _ ⟨h_d, vs_d⟩ m_d ⟨hd_pre, hm_d⟩
          dsimp only at hd_pre hm_d; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hJ1 h_d ext_lp vs_d m_d hd_pre hm_d
        · intro Jd hJd
          exact learn_opt_defrag_wp hF Jd hDefrag hlp_pre hmL
            (fun h_d vs_d m_d hd hm => hJd (h_d, vs_d) m_d ⟨hd, hm⟩)
    · ftactic =>
        refine wp_join_state (ts := [i64])
          (fun st : BitVec 64 × FullHdr × List (BitVec 64) × ArrVals => (st.1, ()))
          (fun (gr, h_r, ext_r, vs_r) m_r =>
            h.CfgEq h_r ∧ LearnClauseSparseInvW F0 F_cur hp h_r ext_r vs_r ∧
            (gr = 0#64 ∨ gr = 1#64 ∨ gr = 20#64) ∧ (gr = 20#64 → F0.Unsat) ∧
            h_r.cur_level.toNat ≤ nlvl.toNat ∧ h_r.cur_vars = h.cur_vars ∧
            h_r.fuel.toNat ≤ h.fuel.toNat ∧ vs_r.tmp_lits = tmp_sw ∧ h_r.tmp_len = h.tmp_len ∧
            h_r.probing = h.probing ∧ h_r.min_clr_len = h.min_clr_len ∧
            vs_r.work_stk1 = vs.work_stk1 ∧ vs_r.work_stk2 = vs.work_stk2 ∧
            vs_r.glue_used[23]? = vs.glue_used[23]? ∧
            (0 < h_r.cur_level.toNat →
              h_r.cur_level = nlvl ∧ vs_r.values = vals_bt ∧ vs_r.level = lvl_bt ∧
              vs_r.trail = trl_bt ∧ h_r.trail_end = te_bt) ∧
            (LearnClauseMem hp h_r ext_r vs_r ⋆ (F hp h ⋆ R)) m_r) ?_ ?_
        · intro _ ⟨gr, h_r, ext_r, vs_r⟩ m_r
            ⟨hcfg, hr_sp, hr_dom, hr_20, hr_cl, hr_cv, hr_fu, hr_tmp, hr_tl, hr_prb, hr_mcl,
              hr_ws1, hr_ws2, hr_gu, hr_pos, hm_r⟩
          rw [Blocks.get_here]
          exact learn_gc_check_wp hF J1 hcfg hr_sp hr_dom hr_20 hnlvl_pos hnlvl_lt hr_cl hr_cv
            hr_fu hr_tmp hr_tl hr_prb hr_mcl hr_ws1 hr_ws2 hr_gu huip_lt hr_pos hm_r hQ
            (fun m' ⟨hpre', hm'⟩ => hJ1 h_r ext_r vs_r m' hpre' hm')
        · intro Jr hJr
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                refine hRed _ _ _ _ ⟨rfl, F0, F_cur, h_lp, ext_lp, vs_lp, R, hlp_pre.sparse,
                  by rwa [← hF hp h h_lp ⟨hlp_pre.cfg_eq, hlp_pre.cur_vars_eq,
                    hlp_pre.min_clr_len_eq⟩], ?_⟩
                intro rr h_r ext_r vs_r m_r hpst hm_r
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJr (rr, h_r, ext_r, vs_r) m_r
                      ⟨hlp_pre.cfg_eq.trans hpst.cfg_eq, hpst.sparse, hpst.ret_cases,
                        hpst.unsat_of_20,
                        by rw [← hlp_pre.cur_level_eq]; exact hpst.cur_level_le,
                        hpst.cur_vars_eq.trans hlp_pre.cur_vars_eq,
                        Nat.le_trans hpst.fuel_le hlp_pre.fuel_le,
                        hpst.tmp_eq.trans hlp_pre.tmp_eq,
                        hpst.tmp_len_eq.trans hlp_pre.tmp_len_eq,
                        hpst.probing_eq.trans hlp_pre.probing_eq,
                        hpst.min_clr_len_eq.trans hlp_pre.min_clr_len_eq,
                        hpst.work_stk1_eq.trans hlp_pre.work_stk1_eq,
                        hpst.work_stk2_eq.trans hlp_pre.work_stk2_eq,
                        hpst.glue_used23_eq.trans hlp_pre.glue_used23_eq,
                        fun hpos => by
                          obtain ⟨h1, h2, h3, h4, h5⟩ := hpst.trail_pres hpos
                          exact ⟨h1.trans hlp_pre.cur_level_eq, h2.trans hlp_pre.vals_eq,
                            h3.trans hlp_pre.lvl_eq, h4.trans hlp_pre.trl_eq,
                            h5.trans hlp_pre.te_eq⟩,
                        by
                          rwa [← hF hp h h_r ⟨hlp_pre.cfg_eq.trans hpst.cfg_eq,
                            hpst.cur_vars_eq.trans hlp_pre.cur_vars_eq,
                            hpst.min_clr_len_eq.trans hlp_pre.min_clr_len_eq⟩] at hm_r⟩
            · ftactic =>
                refine wp_call_of_spec _ _ ?_
                dsimp only [vals, Arg.val]
                refine hRedPurge _ _ _ _ ⟨F0, F_cur, h_lp, ext_lp, vs_lp, R, hlp_pre.sparse,
                  by rwa [← hF hp h h_lp ⟨hlp_pre.cfg_eq, hlp_pre.cur_vars_eq,
                    hlp_pre.min_clr_len_eq⟩], ?_⟩
                intro rr h_r ext_r vs_r m_r hpst hm_r
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJr (rr, h_r, ext_r, vs_r) m_r
                      ⟨hlp_pre.cfg_eq.trans hpst.cfg_eq, hpst.sparse, hpst.ret_cases,
                        hpst.unsat_of_20,
                        by rw [← hlp_pre.cur_level_eq]; exact hpst.cur_level_le,
                        hpst.cur_vars_eq.trans hlp_pre.cur_vars_eq,
                        Nat.le_trans hpst.fuel_le hlp_pre.fuel_le,
                        hpst.tmp_eq.trans hlp_pre.tmp_eq,
                        hpst.tmp_len_eq.trans hlp_pre.tmp_len_eq,
                        hpst.probing_eq.trans hlp_pre.probing_eq,
                        hpst.min_clr_len_eq.trans hlp_pre.min_clr_len_eq,
                        hpst.work_stk1_eq.trans hlp_pre.work_stk1_eq,
                        hpst.work_stk2_eq.trans hlp_pre.work_stk2_eq,
                        hpst.glue_used23_eq.trans hlp_pre.glue_used23_eq,
                        fun hpos => by
                          obtain ⟨h1, h2, h3, h4, h5⟩ := hpst.trail_pres hpos
                          exact ⟨h1.trans hlp_pre.cur_level_eq, h2.trans hlp_pre.vals_eq,
                            h3.trans hlp_pre.lvl_eq, h4.trans hlp_pre.trl_eq,
                            h5.trans hlp_pre.te_eq⟩,
                        by
                          rwa [← hF hp h h_r ⟨hlp_pre.cfg_eq.trans hpst.cfg_eq,
                            hpst.cur_vars_eq.trans hlp_pre.cur_vars_eq,
                            hpst.min_clr_len_eq.trans hlp_pre.min_clr_len_eq⟩] at hm_r⟩

end LeanQbe.T.Examples.Kissat.Proofs.Learn
