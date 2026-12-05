/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Gate Re-Evaluation AND-Gate WP (`EvalGateTag0`)

Proves `ev_write_pad_scr_wp` (shared by Tag 0 and Tag 1) and `ev_tag0_wp` for `evTag0Expr`
(AND / wide-AND gate simplification, substitution, deduplication, unit/equiv folding, and
in-place scratch rewrite in `kissat_congruence_eval_gate`).
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Pure AND-Fold Semantic & List Lemmas -/

private theorem t0_andFold_has_false {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} (hvs : CongValsSound F_cur cv vals)
    {lhs : Nat} {rhs : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hex : ∃ x ∈ rhs, ∃ r < 2 * cv,
      LitEquiv (cnfOfClauses F_cur) x r ∧ vals[r]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  obtain ⟨x, hx, r, hr_lt, heqv, hval⟩ := hex
  have hrf := cg_entails_neg_eval_false (hvs.false_sound r hr_lt hval) hα
  have hxf : evalLitVal α x = false := (litEquiv_eval hα heqv).trans hrf
  have hall_f : rhs.all (evalLitVal α) = false :=
    List.all_eq_false.mpr ⟨x, hx, by simp [hxf]⟩
  have hl0 := andGateDef_eval hα hand; rw [hall_f] at hl0
  exact ⟨litNeg lhs, List.mem_cons_self .., by rw [evalLitVal_litNeg, hl0]; rfl⟩

private theorem t0_andFold_all_true {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} (hvs : CongValsSound F_cur cv vals)
    {lhs : Nat} {rhs : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hall : ∀ x ∈ rhs, ∃ r < 2 * cv,
      LitEquiv (cnfOfClauses F_cur) x r ∧ vals[r]?.getD 0#8 = 1#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hall_t : rhs.all (evalLitVal α) = true := List.all_eq_true.mpr fun x hx => by
    obtain ⟨r, hr_lt, heqv, hval⟩ := hall x hx
    rw [litEquiv_eval hα heqv]; exact cg_entails_eval_true (hvs.true_sound r hr_lt hval) hα
  have hl0 := andGateDef_eval hα hand; rw [hall_t] at hl0
  exact ⟨lhs, List.mem_cons_self .., hl0⟩

private theorem t0_andFold_clash_lhs {F_cur : List (List Nat)} {lhs : Nat} {rhs : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hx : ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x (litNeg lhs)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ⟨litNeg lhs, List.mem_cons_self .., ?_⟩
  obtain ⟨x, hxm, heqv⟩ := hx
  rw [evalLitVal_litNeg]
  have hl0 := andGateDef_eval hα hand
  cases hl : evalLitVal α lhs
  · rfl
  · have hxf : evalLitVal α x = false := by
      rw [litEquiv_eval hα heqv, evalLitVal_litNeg, hl]; rfl
    have hf : rhs.all (evalLitVal α) = false := List.all_eq_false.mpr ⟨x, hxm, by simp [hxf]⟩
    rw [hl, hf] at hl0; cases hl0

private theorem t0_andFold_clash_pair {F_cur : List (List Nat)} {lhs : Nat}
    {rhs unass : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hsub : ∀ l ∈ unass, ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l)
    (hcl : ∃ z ∈ unass, litNeg z ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ⟨litNeg lhs, List.mem_cons_self .., ?_⟩
  obtain ⟨z, hz1, hz2⟩ := hcl
  obtain ⟨x1, hx1, he1⟩ := hsub z hz1
  obtain ⟨x2, hx2, he2⟩ := hsub (litNeg z) hz2
  have hboth : (evalLitVal α x1 && evalLitVal α x2) = false := by
    rw [litEquiv_eval hα he1, litEquiv_eval hα he2, evalLitVal_litNeg]
    cases evalLitVal α z <;> rfl
  have hall_f : rhs.all (evalLitVal α) = false := by
    cases h1 : evalLitVal α x1 with
    | false => exact List.all_eq_false.mpr ⟨x1, hx1, by simp [h1]⟩
    | true =>
      have h2 : evalLitVal α x2 = false := by simpa [h1] using hboth
      exact List.all_eq_false.mpr ⟨x2, hx2, by simp [h2]⟩
  have hl0 := andGateDef_eval hα hand; rw [hall_f] at hl0
  rw [evalLitVal_litNeg, hl0]; rfl

private theorem t0_andFold_eval_iff {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} (hvs : CongValsSound F_cur cv vals)
    {lhs : Nat} {rhs unass : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs rhs)
    (hfwd : ∀ x ∈ rhs, ∃ r < 2 * cv,
      LitEquiv (cnfOfClauses F_cur) x r ∧ (vals[r]?.getD 0#8 = 1#8 ∨ r ∈ unass))
    (hbwd : ∀ l ∈ unass, ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs = unass.all (evalLitVal α) := by
  intro α hα
  rw [andGateDef_eval hα hand]
  by_cases hu : unass.all (evalLitVal α) = true
  · rw [hu, List.all_eq_true]; intro x hx
    obtain ⟨r, hr_lt, heqv, hval | hmem⟩ := hfwd x hx
    · rw [litEquiv_eval hα heqv]; exact cg_entails_eval_true (hvs.true_sound r hr_lt hval) hα
    · rw [litEquiv_eval hα heqv]; exact List.all_eq_true.mp hu r hmem
  · have huf : unass.all (evalLitVal α) = false := Bool.eq_false_iff.mpr hu
    rw [huf, List.all_eq_false]; rw [List.all_eq_false] at huf
    obtain ⟨l, hl, hlf⟩ := huf; obtain ⟨x, hx, heqv⟩ := hbwd l hl
    exact ⟨x, hx, by rw [litEquiv_eval hα heqv]; exact hlf⟩

private theorem t0_raw_of_rhs {F_cur : List (List Nat)} {scr0 rawS : List (BitVec 32)}
    {g ar_n : Nat} (hscr_ge : g + 2 + ar_n ≤ scr0.length)
    (hraw_eqv : ∀ k < ar_n, LitEquiv (cnfOfClauses F_cur) (scr0[g + 2 + k]?.getD 0#32).toNat
      (rawS[k]?.getD 0#32).toNat) :
    (∀ x ∈ (((scr0.drop (g + 2)).take ar_n).map BitVec.toNat),
      ∃ k < ar_n, LitEquiv (cnfOfClauses F_cur) x (rawS[k]?.getD 0#32).toNat) ∧
    (∀ k < ar_n, ∃ x ∈ (((scr0.drop (g + 2)).take ar_n).map BitVec.toNat),
      LitEquiv (cnfOfClauses F_cur) x (rawS[k]?.getD 0#32).toNat) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hb
    rw [List.length_take, List.length_drop] at hk
    have hk' : k < ar_n := by omega
    refine ⟨k, hk', ?_⟩
    rw [List.getElem_take, List.getElem_drop] at hget
    have he := hraw_eqv k hk'
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some, hget] at he
  · have hlt : k < ((scr0.drop (g + 2)).take ar_n).length := by
      rw [List.length_take, List.length_drop]; omega
    have hmem : scr0[g + 2 + k]'(by omega) ∈ (scr0.drop (g + 2)).take ar_n := by
      simpa [List.getElem_take, List.getElem_drop] using List.getElem_mem hlt
    refine ⟨(scr0[g + 2 + k]'(by omega)).toNat, List.mem_map_of_mem hmem, ?_⟩
    have he := hraw_eqv k hk
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at he

private theorem t0_post_sort {F_cur : List (List Nat)} {vals : List (BitVec 8)}
    {cv0 ar_n na_n maxv : Nat} {rhs : List Nat} {tmpl tmps rawS : List (BitVec 32)}
    (htl_s : tmps.length = maxv) (htl_l : tmpl.length = maxv)
    (hna_le : na_n ≤ ar_n) (har_le : ar_n ≤ maxv)
    (hperm : List.Perm (tmps.take na_n) (tmpl.take na_n))
    (hsub_l : ∀ j < na_n, ∃ k < ar_n, tmpl[j]? = rawS[k]?)
    (hfwd_l : ∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ ∃ j < na_n, (tmpl[j]?.getD 0#32).toNat = r)) :
    (∀ j < na_n, ∃ k < ar_n, tmps[j]? = rawS[k]?) ∧
    (∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ ∃ j < na_n, (tmps[j]?.getD 0#32).toNat = r)) := by
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · have hmem : tmps[j]'(by omega) ∈ tmpl.take na_n :=
      hperm.mem_iff.mp (ev_mem_take_of_lt hj (by omega))
    obtain ⟨q, hq, hgetq⟩ := ev_lt_take_of_mem hmem
    simp only [Nat.lt_min] at hq
    obtain ⟨k, hk, hgetk⟩ := hsub_l q hq.1
    refine ⟨k, hk, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), ← hgetq]; exact hgetk
  · obtain ⟨r, hr_lt, heqv, h1 | ⟨j, hj, rfl⟩⟩ := hfwd_l x hx
    · exact ⟨r, hr_lt, heqv, Or.inl h1⟩
    · have hmem : tmpl[j]'(by omega) ∈ tmps.take na_n :=
        hperm.mem_iff.mpr (ev_mem_take_of_lt hj (by omega))
      obtain ⟨q, hq, hgetq⟩ := ev_lt_take_of_mem hmem
      simp only [Nat.lt_min] at hq
      refine ⟨_, hr_lt, heqv, Or.inr ⟨q, hq.1, ?_⟩⟩
      rw [hgetq, List.getElem?_eq_getElem (by omega)]

private theorem t0_dedup_eval {F_cur : List (List Nat)} {vals : List (BitVec 8)} {cv0 : Nat}
    (hvs : CongValsSound F_cur cv0 vals)
    {lhs : BitVec 32} {rhs : List Nat} {tmps tmpd : List (BitVec 32)}
    {ua_n na_n : Nat} (htld : ua_n ≤ tmpd.length)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs.toNat rhs)
    (hfwd_s : ∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ ∃ j < na_n, (tmps[j]?.getD 0#32).toNat = r))
    (hcov_d : ∀ j < na_n, ∃ q < ua_n, (tmpd[q]?.getD 0#32) = tmps[j]?.getD 0#32)
    (hsub_raw_d : ∀ j < ua_n, ∃ x ∈ rhs,
      LitEquiv (cnfOfClauses F_cur) x (tmpd[j]?.getD 0#32).toNat) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        (List.range ua_n).all (fun i => evalLitVal α (tmpd[i]?.getD 0#32).toNat) := by
  let unass_n := (tmpd.take ua_n).map BitVec.toNat
  have hfwd_n : ∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ r ∈ unass_n) := by
    intro x hx; obtain ⟨r, hr_lt, heqv, h1 | ⟨j, hj, rfl⟩⟩ := hfwd_s x hx
    · exact ⟨r, hr_lt, heqv, Or.inl h1⟩
    · obtain ⟨q, hq, hq_eq⟩ := hcov_d j hj
      refine ⟨_, hr_lt, heqv, Or.inr (List.mem_map.mpr ⟨tmpd[q]?.getD 0#32, ?_, ?_⟩)⟩
      · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact ev_mem_take_of_lt hq htld
      · exact congrArg BitVec.toNat hq_eq
  have hbwd_n : ∀ l ∈ unass_n, ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l := by
    intro l hl; rw [List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hb
    rw [List.length_take] at hj; rw [List.getElem_take] at hget
    obtain ⟨x, hx, heqv⟩ := hsub_raw_d j (by omega)
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hget] at heqv
    exact ⟨x, hx, heqv⟩
  intro α hα
  have h1 := t0_andFold_eval_iff hvs hand0 hfwd_n hbwd_n α hα
  rw [h1, List.all_map]
  have htake_eq : tmpd.take ua_n = (List.range ua_n).map (fun i => tmpd[i]?.getD 0#32) := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_map, List.length_range, Nat.min_eq_left htld]
    · intro i hi1 _
      have hi_d : i < tmpd.length := by rw [List.length_take] at hi1; omega
      simp [List.getElem_take, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi_d]
  rw [htake_eq, List.all_map]; rfl

private theorem t0_andGateDef_of_range {F_cur : List (List Nat)} {lhs : BitVec 32}
    {tmpd : List (BitVec 32)} {ua_n : Nat} (htld : ua_n ≤ tmpd.length)
    (hev : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        (List.range ua_n).all (fun i => evalLitVal α (tmpd[i]?.getD 0#32).toNat)) :
    AndGateDef (cnfOfClauses F_cur) lhs.toNat ((tmpd.take ua_n).map BitVec.toNat) := by
  have hev' : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat = ((tmpd.take ua_n).map BitVec.toNat).all (evalLitVal α) := by
    intro α hα
    have htake_eq : tmpd.take ua_n = (List.range ua_n).map (fun i => tmpd[i]?.getD 0#32) := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_map, List.length_range, Nat.min_eq_left htld]
      · intro i hi1 _
        have hi_d : i < tmpd.length := by rw [List.length_take] at hi1; omega
        simp [List.getElem_take, List.getElem_map, List.getElem_range,
          List.getElem?_eq_getElem hi_d]
    rw [htake_eq, List.map_map, List.all_map]; exact hev α hα
  refine ⟨cg_entails_of_eval_mem fun α hα => ?_, fun x hx => cg_entails_of_eval_mem fun α hα => ?_⟩
  · have h := hev' α hα
    cases hl : evalLitVal α lhs.toNat
    · rw [hl] at h
      obtain ⟨x, hx, hxf⟩ := List.all_eq_false.mp h.symm
      exact ⟨litNeg x, List.mem_cons_of_mem _ (List.mem_map_of_mem hx),
        by rw [evalLitVal_litNeg]; simpa using hxf⟩
    · exact ⟨lhs.toNat, List.mem_cons_self .., hl⟩
  · have h := hev' α hα
    cases hl : evalLitVal α lhs.toNat
    · exact ⟨litNeg lhs.toNat, List.mem_cons_self .., by rw [evalLitVal_litNeg, hl]; rfl⟩
    · rw [hl] at h
      exact ⟨x, by simp, List.all_eq_true.mp h.symm x hx⟩

private theorem t0_dedup_clash {tmpd tmps : List (BitVec 32)} {ua_n si_n na_n : Nat}
    {prev : BitVec 32} (htl : ua_n ≤ tmpd.length) (htmps_len : na_n ≤ tmps.length)
    (hua_pos : 0 < ua_n) (hsi_lt : si_n < na_n)
    (hprev_eq : prev = tmpd[ua_n - 1]'(by omega))
    (hsub_tmps : ∀ j < ua_n, ∃ k < na_n, tmpd[j]? = tmps[k]?)
    (hcur_xor : tmps[si_n]'(by omega) = prev ^^^ 1#32) :
    ∃ z ∈ (tmps.take na_n).map BitVec.toNat,
      litNeg z ∈ (tmps.take na_n).map BitVec.toNat := by
  obtain ⟨kp, hkp, hgetp⟩ := hsub_tmps (ua_n - 1) (by omega)
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hgetp
  have hp_tmps : prev = tmps[kp]'(by omega) := hprev_eq.trans (Option.some.inj hgetp)
  have hcur_mem : (tmps[si_n]'(by omega)).toNat ∈ (tmps.take na_n).map BitVec.toNat :=
    List.mem_map_of_mem (ev_mem_take_of_lt hsi_lt htmps_len)
  have hprev_mem : prev.toNat ∈ (tmps.take na_n).map BitVec.toNat := by
    rw [hp_tmps]; exact List.mem_map_of_mem (ev_mem_take_of_lt hkp htmps_len)
  refine ⟨prev.toNat, hprev_mem, ?_⟩
  rw [← cg_bv32_xor1_eq_litNeg, ← hcur_xor]; exact hcur_mem

private theorem t0_vals_ff_of_slt0 {vals : List (BitVec 8)} {rawS : List (BitVec 32)} {il : Nat}
    (hil : il < rawS.length) (hv : (rawS[il]'hil).toNat < vals.length)
    (hdom : vals[(rawS[il]'hil).toNat]?.getD 0#8 = 0#8 ∨
      vals[(rawS[il]'hil).toNat]?.getD 0#8 = 1#8 ∨ vals[(rawS[il]'hil).toNat]?.getD 0#8 = 0xFF#8)
    (hlt : ((vals[(rawS[il]'hil).toNat]'hv).signExtend 32).slt 0#32 = true) :
    vals[(rawS[il]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
  rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem?_eq_getElem hv, Option.getD_some]
  have hd : vals[(rawS[il]'hil).toNat]'hv = 0#8 ∨ vals[(rawS[il]'hil).toNat]'hv = 1#8 ∨
      vals[(rawS[il]'hil).toNat]'hv = 0xFF#8 := by simpa [List.getElem?_eq_getElem hv] using hdom
  rcases hd with h | h | h <;> rw [h] at hlt ⊢ <;> first | rfl | exact absurd hlt (by decide)

private theorem t0_vals_1_of_nslt0_ne0 {vals : List (BitVec 8)} {rawS : List (BitVec 32)}
    {il : Nat} (hil : il < rawS.length) (hv : (rawS[il]'hil).toNat < vals.length)
    (hdom : vals[(rawS[il]'hil).toNat]?.getD 0#8 = 0#8 ∨
      vals[(rawS[il]'hil).toNat]?.getD 0#8 = 1#8 ∨ vals[(rawS[il]'hil).toNat]?.getD 0#8 = 0xFF#8)
    (hnslt : ((vals[(rawS[il]'hil).toNat]'hv).signExtend 32).slt 0#32 = false)
    (hne : (vals[(rawS[il]'hil).toNat]'hv).signExtend 32 ≠ 0#32) :
    vals[(rawS[il]?.getD 0#32).toNat]?.getD 0#8 = 1#8 := by
  rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem?_eq_getElem hv, Option.getD_some]
  have hd : vals[(rawS[il]'hil).toNat]'hv = 0#8 ∨ vals[(rawS[il]'hil).toNat]'hv = 1#8 ∨
      vals[(rawS[il]'hil).toNat]'hv = 0xFF#8 := by simpa [List.getElem?_eq_getElem hv] using hdom
  rcases hd with h | h | h <;> rw [h] at hnslt hne ⊢ <;>
    first | rfl | exact absurd rfl hne | exact absurd hnslt (by decide)

private theorem t0_dedup_set_inv {tmpd tmps : List (BitVec 32)} {ua_n si_n na_n : Nat}
    (hua_le : ua_n ≤ si_n) (hsi_lt : si_n < na_n) (hua_d : ua_n < tmpd.length)
    (hsi_ts : si_n < tmps.length)
    (htail : ∀ j, si_n ≤ j → j < na_n → tmpd[j]? = tmps[j]?)
    (hsub : ∀ j < ua_n, ∃ k < na_n, tmpd[j]? = tmps[k]?)
    (hcov : ∀ j < si_n, ∃ q < ua_n, tmpd[q]?.getD 0#32 = tmps[j]?.getD 0#32) :
    let t' := tmpd.set ua_n (tmps[si_n]'hsi_ts)
    (∀ j, si_n + 1 ≤ j → j < na_n → t'[j]? = tmps[j]?) ∧
    (∀ j < ua_n + 1, ∃ k < na_n, t'[j]? = tmps[k]?) ∧
    (∀ j < si_n + 1, ∃ q < ua_n + 1, t'[q]?.getD 0#32 = tmps[j]?.getD 0#32) := by
  refine ⟨fun j hj1 hj2 => by rw [List.getElem?_set_ne (by omega)]; exact htail j (by omega) hj2,
    fun j hj => by
      by_cases hju : j = ua_n
      · subst hju; exact ⟨si_n, hsi_lt, by
          rw [List.getElem?_set_self hua_d, List.getElem?_eq_getElem hsi_ts]⟩
      · rw [List.getElem?_set_ne (Ne.symm hju)]; exact hsub j (by omega),
    fun j hj => by
      by_cases hjs : j = si_n
      · subst hjs; exact ⟨ua_n, by omega, by
          rw [List.getElem?_set_self hua_d, Option.getD_some,
            List.getElem?_eq_getElem hsi_ts, Option.getD_some]⟩
      · obtain ⟨q, hq, hcq⟩ := hcov j (by omega)
        exact ⟨q, by omega, by rw [List.getElem?_set_ne (by omega)]; exact hcq⟩⟩

private theorem t0_pass1_set_inv {tmpl raw rawS : List (BitVec 32)} {vals : List (BitVec 8)}
    {na_n il_n ar_n : Nat} (hna_le : na_n ≤ il_n) (hil_lt : il_n < ar_n)
    (hna_d : na_n < tmpl.length) (hil_r : il_n < rawS.length)
    (htail : ∀ j, il_n ≤ j → j < ar_n → tmpl[j]? = raw[j]?)
    (hsub : ∀ j < na_n, ∃ k < ar_n, tmpl[j]? = rawS[k]?)
    (hnohf : ∀ k < il_n, vals[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
      ∃ j < na_n, tmpl[j]? = rawS[k]?) :
    let t' := tmpl.set na_n (rawS[il_n]'hil_r)
    (∀ j, il_n + 1 ≤ j → j < ar_n → t'[j]? = raw[j]?) ∧
    (∀ j < na_n + 1, ∃ k < ar_n, t'[j]? = rawS[k]?) ∧
    (∀ k < il_n + 1, vals[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
      ∃ j < na_n + 1, t'[j]? = rawS[k]?) := by
  refine ⟨fun j hj1 hj2 => by rw [List.getElem?_set_ne (by omega)]; exact htail j (by omega) hj2,
    fun j hj => by
      by_cases hjn : j = na_n
      · subst hjn; exact ⟨il_n, hil_lt, by
          rw [List.getElem?_set_self hna_d, List.getElem?_eq_getElem hil_r]⟩
      · rw [List.getElem?_set_ne (Ne.symm hjn)]; exact hsub j (by omega),
    fun k hk => by
      by_cases hki : k = il_n
      · subst hki; exact Or.inr ⟨na_n, by omega, by
          rw [List.getElem?_set_self hna_d, List.getElem?_eq_getElem hil_r]⟩
      · rcases hnohf k (by omega) with h1 | ⟨j, hj, hgj⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, by omega, by rw [List.getElem?_set_ne (by omega)]; exact hgj⟩⟩

/-! ## 2. Shared In-Place Scratch Rewrite & Pad Helper (`ev_write_pad_scr_wp`) -/

private theorem ev_carve_scr_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m := by
  have hm1 := ev_carve_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide) hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp] at hm1
  change (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits) ⋆
    (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m at hm1
  framecalc using hm1

private theorem ev_pack_scr_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {s : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf s ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf s) R m := by
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h [.scratch_buf, .tmp_lits] (vs.set .scratch_buf s) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m := by
    rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp]
    change (Eq (h.At hp) ⋆
      (array (t := i32) h.scratch_buf ((vs.set .scratch_buf s).get .scratch_buf) ⋆
        array (t := i32) h.tmp_lits ((vs.set .scratch_buf s).get .tmp_lits)) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m
    rw [show (vs.set .scratch_buf s).get .scratch_buf = s from
        ArrVals.get_set_self vs .scratch_buf s,
      show (vs.set .scratch_buf s).get .tmp_lits = vs.tmp_lits from
        ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vs (by decide) s]
    framecalc using hm
  have hm2 := ev_overlay_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide) rfl hm1
  dsimp only [EvHeap] at hm2 ⊢
  have heq : ArrSet h congEvalGateArrs
      (cgOverlay [.scratch_buf, .tmp_lits] (vs.set .scratch_buf s) vs) =
      ArrSet h congEvalGateArrs (vs.set .scratch_buf s) :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ [.scratch_buf, .tmp_lits]
      · exact cgOverlay_mem ha
      · rw [cgOverlay_not_mem ha,
          ArrVals.get_set_ne (a := .scratch_buf) (b := a) vs (fun h' => ha (by subst h'; simp)) s]
  rwa [heq] at hm2

public theorem ev_write_pad_scr_wp (Γ : Env)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi : ArrVals} {hp g : BitVec 64} {m0 : Mem 64}
    {lhs mword p16_0 ua : BitVec 32} {J_out : Cont [i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n)
    (hs0 : vsi.scratch_buf[g_n]? = some lhs)
    (hs1 : vsi.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (hua_ge2 : 2 ≤ ua.toNat) (hua_le : ua.toNat ≤ p16_0.toNat)
    (htmp_lt : ∀ k < ua.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hsem : (mword &&& congGarbFlag) = 0#32 →
      (((mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
        (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword) ∧
        AndGateDef (cnfOfClauses F_cur) lhs.toNat
          ((vsi.tmp_lits.take ua.toNat).map BitVec.toNat)) ∨
      ((mword >>> 28).toNat = 1 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 4 ∧
        XorListGateDef (cnfOfClauses F_cur) lhs.toNat
          ((vsi.tmp_lits.take ua.toNat).map BitVec.toNat)))
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi)
    (hm0 : EvHeap hi0 hp vsi R m0)
    (hJ : ∀ scr' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hi0 vs0 (vsi.set .scratch_buf scr') →
      EvHeap hi0 hp (vsi.set .scratch_buf scr') R m' →
      J_out (ua, true, false, ()) m') :
    wp Γ Q X (
      .group (sig := [[i32]]) (fun (J850, ()) => .cons (fun (p850_0, ()) =>
      evCmp32 .ult (.var p850_0) (.var ua) fun v950 => .jnz (.var v950) (
      evL2 (.add i64) (.var g) (.imm 2) fun v951 =>
      .let_ ⟨.zext 32 64, (.var p850_0, ())⟩ fun (v952, ()) =>
      evL2 (.add i64) (.var v951) (.var v952) fun v953 =>
      evL2 (.mul i64) (.var v953) (.imm 4) fun v954 =>
      evL2 (.add i64) (.var hi0.scratch_buf) (.var v954) fun v955 =>
      evLd32 hi0.tmp_lits p850_0 fun ld959 =>
      .store (t := i32) (.var ld959) (.var v955) (
      evL2 (.add i32) (.var p850_0) (.imm 1) fun v960 => .jump J850 (.var v960, ()) ) ) (
      .group (sig := [[i32]]) (fun (J951, ()) => .cons (fun (p951_0, ()) =>
      evCmp32 .ult (.var p951_0) (.var p16_0) fun v1051 => .jnz (.var v1051) (
      evL2 (.add i64) (.var g) (.imm 2) fun v1052 =>
      .let_ ⟨.zext 32 64, (.var p951_0, ())⟩ fun (v1053, ()) =>
      evL2 (.add i64) (.var v1052) (.var v1053) fun v1054 =>
      evL2 (.mul i64) (.var v1054) (.imm 4) fun v1055 =>
      evL2 (.add i64) (.var hi0.scratch_buf) (.var v1055) fun v1056 =>
      .store (t := i32) (.imm 4294967295) (.var v1056) (
      evL2 (.add i32) (.var p951_0) (.imm 1) fun v1057 => .jump J951 (.var v1057, ()) ) ) (
      .jump J_out (.var ua, (.imm true, (.imm false, ()))) ) ) .nil) fun (J951, ()) =>
      .jump J951 (.var p850_0, ()) ) ) .nil) fun (J850, ()) =>
      .jump J850 (.imm 0, ())) m0 := by
  subst hg_n
  have hsc := hok.1.core.caps.scratch_cap_lt
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv := hok.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have hsc_len : vsi.scratch_buf.length = hi0.scratch_cap.toNat :=
    hok.1.arr_lens .scratch_buf (by decide)
  have htl_len : vsi.tmp_lits.length = hi0.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hgat0 := congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1
  rcases hgat0 with ⟨lhs', mw', eff0, hl0, hm1, hl_lt, hbd, har_str, har_cv, har_max, _, hite_f,
    _, _, _⟩
  have hmw_eq : mw' = mword := Option.some.inj (hm1.symm.trans hs1)
  have hl_eq : lhs' = lhs := Option.some.inj (hl0.symm.trans hs0)
  subst mw' lhs'
  have hctrl_lt : ctrl_off < hi0.scratch_cap.toNat := hok.2.2.2.2.2.2.2.1.2.1
  have hgl_le : g_len ≤ ctrl_off := hok.2.2.2.2.2.2.2.1.2.2.2.1
  have hstr_eq : congGateStride (scr0[g.toNat + 1]?.getD 0#32) = congGateStride mword := by
    have h := hok.2.2.2.2.2.1; rw [hs1, Option.getD_some] at h; exact h.symm
  refine wp_loop_inv (ts := [i32])
    (fun (k, ()) mk => k.toNat ≤ ua.toNat ∧ ∃ s : List (BitVec 32),
      s.length = hi0.scratch_cap.toNat ∧
      (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + k.toNat ≤ idx) →
        s[idx]? = vsi.scratch_buf[idx]?) ∧
      (∀ j < k.toNat, s[g.toNat + 2 + j]? = vsi.tmp_lits[j]?) ∧
      (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf s ⋆
        array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
        (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi ⋆ R)) mk)
    (fun (k, ()) _ => ua.toNat - k.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨Nat.zero_le _, vsi.scratch_buf, hsc_len, fun _ _ => rfl,
            fun _ h => absurd h (Nat.not_lt_zero _), ev_carve_scr_tmp hm0⟩)
    (fun _ ⟨k, ⟨⟩⟩ mk ⟨hk_le, s, hslen, hfr_k, hcp_k, hmk⟩ ihk => by
      dsimp only [Blocks.get]
      sym =>
        fsteps_nogrp
        · ftactic => bv_omega
        · ftactic =>
            have hk_lt : k.toNat < ua.toNat := by simpa using hc
            have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
            rename_i m_new _pk hpk_eq _hpk_len hm_new
            rw [hpk_eq] at hm_new
            refine ⟨by rw [hk1]; omega,
              s.set (g.toNat + 2 + k.toNat) (vsi.tmp_lits[k.toNat]'(by omega)),
              by simp [hslen],
              (fun idx hidx => by
                rw [hk1] at hidx
                rw [List.getElem?_set_ne (by omega)]
                exact hfr_k idx (by omega)),
              (fun j hj => by
                rw [hk1] at hj
                by_cases hjk : j = k.toNat
                · subst hjk
                  rw [List.getElem?_set_self (by omega),
                    List.getElem?_eq_getElem (by omega)]
                · rw [List.getElem?_set_ne (by omega)]; exact hcp_k j (by omega)),
              by framecalc using hm_new⟩
        · ftactic =>
            have hk_eq : k.toNat = ua.toNat := by omega
            refine wp_loop_inv (ts := [i32])
              (fun (j, ()) mj => ua.toNat ≤ j.toNat ∧ j.toNat ≤ p16_0.toNat ∧
                ∃ s' : List (BitVec 32), s'.length = hi0.scratch_cap.toNat ∧
                  (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + j.toNat ≤ idx) →
                    s'[idx]? = vsi.scratch_buf[idx]?) ∧
                  (∀ r < ua.toNat, s'[g.toNat + 2 + r]? = vsi.tmp_lits[r]?) ∧
                  (∀ r, ua.toNat ≤ r → r < j.toNat →
                    s'[g.toNat + 2 + r]? = some 0xFFFFFFFF#32) ∧
                  (Eq (hi0.At hp) ⋆ array (t := i32) hi0.scratch_buf s' ⋆
                    array (t := i32) hi0.tmp_lits vsi.tmp_lits ⋆
                    (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi ⋆
                      R)) mj)
              (fun (j, ()) _ => p16_0.toNat - j.toNat)
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨by omega, by omega, s, hslen,
                      (fun idx hidx => hfr_k idx (by omega)),
                      (fun r hr => hcp_k r (by omega)),
                      (fun _ h1 h2 => False.elim (by omega)), hmk⟩)
              (fun _ ⟨j, ⟨⟩⟩ mj ⟨hj_ge, hj_le, s', hs'len, hfr_j, hcp_j, hpad_j, hmj⟩ ihj => by
                dsimp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  · ftactic => bv_omega
                  · ftactic =>
                      have hj_lt : j.toNat < p16_0.toNat := by simpa using hc
                      have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                      rename_i m_new _pk hpk_eq _hpk_len hm_new
                      rw [hpk_eq] at hm_new
                      refine ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                        s'.set (g.toNat + 2 + j.toNat) 0xFFFFFFFF#32, by simp [hs'len],
                        (fun idx hidx => by
                          rw [hj1] at hidx
                          rw [List.getElem?_set_ne (by omega)]
                          exact hfr_j idx (by omega)),
                        (fun r hr => by
                          rw [List.getElem?_set_ne (by omega)]; exact hcp_j r hr),
                        (fun r hr1 hr2 => by
                          rw [hj1] at hr2
                          by_cases hrj : r = j.toNat
                          · subst hrj; exact List.getElem?_set_self (by omega)
                          · rw [List.getElem?_set_ne (by omega)]
                            exact hpad_j r hr1 (by omega)),
                        by framecalc using hm_new⟩
                  · ftactic =>
                      have hj_eq : j.toNat = p16_0.toNat := by omega
                      have htake_eq : (s'.drop (g.toNat + 2)).take ua.toNat =
                          vsi.tmp_lits.take ua.toNat := by
                        apply List.ext_getElem
                        · simp [List.length_take, List.length_drop, hs'len, htl_len]; omega
                        · intro r hr1 _
                          rw [List.length_take, List.length_drop] at hr1
                          have hr_ua : r < ua.toNat := by omega
                          have hget := hcp_j r hr_ua
                          rw [List.getElem?_eq_getElem (by omega),
                            List.getElem?_eq_getElem (by omega)] at hget
                          simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hget
                      have hgat' : CongGateAt maxA F_cur hi0.cur_vars.toNat s' g_len g.toNat := by
                        refine ⟨lhs, mword, ua.toNat,
                          (hfr_j g.toNat (Or.inl (by omega))).trans hs0,
                          (hfr_j (g.toNat + 1) (Or.inl (by omega))).trans hs1,
                          hl_lt, hbd, har_str, har_cv, har_max, by omega, hite_f,
                          (fun hlt => hpad_j ua.toNat (Nat.le_refl _) (by omega)),
                          (fun r hr => ?_),
                          (fun hng => ⟨hua_ge2, ?_⟩)⟩
                        · have hr_tl : r < vsi.tmp_lits.length := by omega
                          have hr_lt := htmp_lt r hr
                          rw [List.getElem?_eq_getElem hr_tl, Option.getD_some] at hr_lt
                          refine ⟨vsi.tmp_lits[r]'hr_tl,
                            (hcp_j r hr).trans (List.getElem?_eq_getElem hr_tl), ?_, by omega⟩
                          intro heq
                          have h1 := congrArg BitVec.toNat heq
                          rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 from rfl] at h1
                          omega
                        · rw [htake_eq]
                          rcases hsem hng with h0' | h1'
                          · exact Or.inl h0'
                          · exact Or.inr (Or.inl h1')
                      have hok' := evCoreOk_rewrite_g hok hs'len
                        (fun idx hdis => hfr_j idx (by
                          rcases hdis with h1 | h2
                          · exact Or.inl (by omega)
                          · exact Or.inr (by omega)))
                        (by rw [hfr_j (g.toNat + 1) (Or.inl (by omega))])
                        (by
                          rw [hfr_j (g.toNat + 1) (Or.inl (by omega))]
                          exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2)
                        hgat'
                      exact hJ s' mj hok' (ev_pack_scr_tmp hmj)))

/-! ## 3. Canonical AND-Gate WP Theorem (`ev_tag0_wp`) -/

private abbrev T0Out (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64)
    (gtype lhs : BitVec 32) (R : Mem 64 → Prop) :
    Tup Val [i32, .bool, .bool] → Mem 64 → Prop :=
  fun (har', nh', _, ()) mj => ∃ hj vsj,
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
    (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs vsj.tmp_lits) ∧
    EvHeap hj hp vsj R mj

private theorem ev_carve_tmp_vals {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m := by
  have hm1 := ev_carve_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp] at hm1
  change (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    array (t := i8) h.values vs.values) ⋆
    (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m at hm1
  framecalc using hm1

private theorem ev_pack_tmp_vals {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {t : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t ⋆
      array (t := i8) h.values vs.values ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .tmp_lits t) R m := by
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h [.tmp_lits, .values] (vs.set .tmp_lits t) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m := by
    rw [ArrSet.cons, ArrSet.cons, ArrSet.nil, Std.ExtHashMap.sep_emp]
    change (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits ((vs.set .tmp_lits t).get .tmp_lits) ⋆
      array (t := i8) h.values ((vs.set .tmp_lits t).get .values)) ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m
    rw [show (vs.set .tmp_lits t).get .tmp_lits = t from ArrVals.get_set_self vs .tmp_lits t,
      show (vs.set .tmp_lits t).get .values = vs.values from
        ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vs (by decide) t]
    framecalc using hm
  have hm2 := ev_overlay_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) rfl hm1
  dsimp only [EvHeap] at hm2 ⊢
  have heq : ArrSet h congEvalGateArrs (cgOverlay [.tmp_lits, .values] (vs.set .tmp_lits t) vs) =
      ArrSet h congEvalGateArrs (vs.set .tmp_lits t) :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ [.tmp_lits, .values]
      · exact cgOverlay_mem ha
      · rw [cgOverlay_not_mem ha,
          ArrVals.get_set_ne (a := .tmp_lits) (b := a) vs (fun h' => ha (by subst h'; simp)) t]
  rwa [heq] at hm2

private def evTag0DedupAst {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld3 : V i64) (next_ep p16_0 p233_0 ld8 p543_2 : V i32)
    (p543_1 : V .bool) (J645 : L [i32, .bool, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[.bool, i32, i32]])
    (fun (_J747, ()) => .cons (fun (p747_0, (p747_1, (_p747_2, ()))) =>
  .group (sig := [[i32, .bool, .bool]])
    (fun (_J847, ()) => .cons (fun (p847_0, (p847_1, (p847_2, ()))) =>
  .jump J645 (.var p847_0, (.var p847_1, (.var p847_2, (.var p747_0, ())))) ) .nil)
    fun (J847, ()) =>
  .jnz (.var p747_0) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v848 =>
  evUnitExpr h v848 next_ep (.imm false) fun p851 =>
  .jump J847 (.var p233_0, (.imm false, (.var p851, ()))) ) (
  .group (sig := [[i32, .bool, .bool]])
    (fun (_J848, ()) => .cons (fun (p848_0, (p848_1, (p848_2, ()))) =>
  .jump J847 (.var p848_0, (.var p848_1, (.var p848_2, ()))) ) .nil) fun (J848, ()) =>
  evCmp32 .eq (.var p747_1) (.imm 1) fun v849 => .jnz (.var v849) (
  evLdK32 ld3 0 fun ld853 =>
  evEquivExpr h ctrl_off ld8 ld853 next_ep (.imm false) fun p856 =>
  .jump J848 (.var p233_0, (.imm false, (.var p856, ()))) ) (
  .group (sig := [[i32]]) (fun (J850, ()) => .cons (fun (p850_0, ()) =>
  evCmp32 .ult (.var p850_0) (.var p747_1) fun v950 => .jnz (.var v950) (
  evL2 (.add i64) (.var g) (.imm 2) fun v951 =>
  .let_ ⟨.zext 32 64, (.var p850_0, ())⟩ fun (v952, ()) =>
  evL2 (.add i64) (.var v951) (.var v952) fun v953 =>
  evL2 (.mul i64) (.var v953) (.imm 4) fun v954 =>
  evL2 (.add i64) (.var ld1) (.var v954) fun v955 =>
  evLd32 ld3 p850_0 fun ld959 =>
  .store (t := i32) (.var ld959) (.var v955) (
  evL2 (.add i32) (.var p850_0) (.imm 1) fun v960 => .jump J850 (.var v960, ()) ) ) (
  .group (sig := [[i32]]) (fun (J951, ()) => .cons (fun (p951_0, ()) =>
  evCmp32 .ult (.var p951_0) (.var p16_0) fun v1051 => .jnz (.var v1051) (
  evL2 (.add i64) (.var g) (.imm 2) fun v1052 =>
  .let_ ⟨.zext 32 64, (.var p951_0, ())⟩ fun (v1053, ()) =>
  evL2 (.add i64) (.var v1052) (.var v1053) fun v1054 =>
  evL2 (.mul i64) (.var v1054) (.imm 4) fun v1055 =>
  evL2 (.add i64) (.var ld1) (.var v1055) fun v1056 =>
  .store (t := i32) (.imm 4294967295) (.var v1056) (
  evL2 (.add i32) (.var p951_0) (.imm 1) fun v1057 => .jump J951 (.var v1057, ()) ) ) (
  .jump J848 (.var p747_1, (.imm true, (.imm false, ()))) ) ) .nil) fun (J951, ()) =>
  .jump J951 (.var p850_0, ()) ) ) .nil) fun (J850, ()) =>
  .jump J850 (.imm 0, ()) ) ) ) .nil) fun (J747, ()) =>
  .group (sig := [[i32, i32]]) (fun (J748, ()) => .cons (fun (p748_0, (p748_1, ())) =>
  evCmp32 .ult (.var p748_1) (.var p543_2) fun v848 => .jnz (.var v848) (
  evLd32 ld3 p748_1 fun ld852 =>
  evL2 (.add i32) (.var p748_1) (.imm 1) fun v853 =>
  .group (sig := [[.bool]]) (fun (_J854, ()) => .cons (fun (_p854_0, ()) =>
  .let_ ⟨.zext 32 64, (.var p748_0, ())⟩ fun (v954, ()) =>
  evL2 (.mul i64) (.var v954) (.imm 4) fun v955 =>
  evL2 (.add i64) (.var ld3) (.var v955) fun v956 =>
  .store (t := i32) (.var ld852) (.var v956) (
  evL2 (.add i32) (.var p748_0) (.imm 1) fun v957 =>
  .jump J748 (.var v957, (.var v853, ())) ) ) .nil) fun (J854, ()) =>
  evCmp32 .ugt (.var p748_0) (.imm 0) fun v855 => .jnz (.var v855) (
  evL2 (.sub i32) (.var p748_0) (.imm 1) fun v856 =>
  evLd32 ld3 v856 fun ld860 =>
  evCmp32 .eq (.var ld852) (.var ld860) fun v861 =>
  .jnz (.var v861) (.jump J748 (.var p748_0, (.var v853, ()))) (
  evL2 (.xor i32) (.var ld860) (.imm 1) fun v862 =>
  evCmp32 .eq (.var ld852) (.var v862) fun v863 =>
  .jnz (.var v863) (.jump J747 (.imm true, (.var p748_0, (.var v853, ()))))
    (.jump J854 (.var p543_1, ())) ) ) (.jump J854 (.var p543_1, ())) ) (
  .jump J747 (.var p543_1, (.var p748_0, (.var p748_1, ()))) ) ) .nil)
    fun (J748, ()) => .jump J748 (.imm 0, (.imm 0, ()))

private theorem ev_tag0_dedup_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {ms : Mem 64}
    {next_ep p16_0 gtype eff_a lhs mword na : BitVec 32}
    {rawS tmps : List (BitVec 32)} {rhs : List Nat}
    {J645 : Cont [i32, .bool, .bool, .bool]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 0#32)
    (hs0 : vsi0.scratch_buf[g_n]? = some lhs)
    (hs1 : vsi0.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (hmw_tag : (mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
      (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword)
    (heff_le : eff_a.toNat ≤ p16_0.toNat)
    (heff_cv : eff_a.toNat ≤ h0.cur_vars.toNat) (heff_max : eff_a.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs.toNat rhs)
    (hrhs_of_raw : ∀ k < eff_a.toNat, ∃ x ∈ rhs,
      LitEquiv (cnfOfClauses F_cur) x (rawS[k]?.getD 0#32).toNat)
    (hraw_lt : ∀ k < eff_a.toNat, (rawS[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hna_pos : 0 < na.toNat) (hna_le : na.toNat ≤ eff_a.toNat)
    (htl_s : tmps.length = hi0.max_vars.toNat)
    (hsub_s : ∀ j < na.toNat, ∃ k < eff_a.toNat, tmps[j]? = rawS[k]?)
    (hfwd_s : ∀ x ∈ rhs, ∃ r < 2 * h0.cur_vars.toNat, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vsi0.values[r]?.getD 0#8 = 1#8 ∨ ∃ j < na.toNat, (tmps[j]?.getD 0#32).toNat = r))
    (hms : EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R ms)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ645 : ∀ har' nh' ch' cl' mj,
      T0Out maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 vs0 hp
        gtype lhs R (har', nh', ch', ()) mj → J645 (har', nh', ch', cl', ()) mj) :
    wp Γ Q X (evTag0DedupAst hp g ctrl64 hi0.scratch_buf hi0.tmp_lits next_ep p16_0 eff_a lhs na
      false J645) ms := by
  subst hctrl hg_n
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  let P_t0 := T0Out maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
    h0 vs0 hp gtype lhs R
  unfold evTag0DedupAst
  refine wp_loop_break_group (brkTs := [.bool, i32, i32]) (lpTs := [i32, i32])
    (fun (clash, ua, _, ()) md => ∃ tmpd : List (BitVec 32), tmpd.length = hi0.max_vars.toNat ∧
      ua.toNat ≤ na.toNat ∧ (∀ j < ua.toNat, ∃ k < na.toNat, tmpd[j]? = tmps[k]?) ∧
      (clash = true → ∃ z ∈ (tmps.take na.toNat).map BitVec.toNat,
        litNeg z ∈ (tmps.take na.toNat).map BitVec.toNat) ∧
      (clash = false → 0 < ua.toNat ∧
        ∀ j < na.toNat, ∃ q < ua.toNat, tmpd[q]?.getD 0#32 = tmps[j]?.getD 0#32) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpd) R md)
    (fun remd (ua, si, ()) md => remd = na.toNat - si.toNat ∧ ∃ tmpd : List (BitVec 32),
      tmpd.length = hi0.max_vars.toNat ∧ ua.toNat ≤ si.toNat ∧ si.toNat ≤ na.toNat ∧
      (0 < si.toNat → 0 < ua.toNat) ∧
      (∀ j, si.toNat ≤ j → j < na.toNat → tmpd[j]? = tmps[j]?) ∧
      (∀ j < ua.toNat, ∃ k < na.toNat, tmpd[j]? = tmps[k]?) ∧
      (∀ j < si.toNat, ∃ q < ua.toNat, tmpd[q]?.getD 0#32 = tmps[j]?.getD 0#32) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpd) R md) ?_ ?_ ?_
  · rintro _ ⟨clash, ua, _, ⟨⟩⟩ md ⟨tmpd, htl_d, hua_le, hsub_tmps, hcl_d, huf_d, hmd⟩
    have hokd := evCoreOk_tmp hok0 htl_d
    have hsub_d : ∀ j < ua.toNat, ∃ k < eff_a.toNat, tmpd[j]? = rawS[k]? := fun j hj => by
      obtain ⟨k, hk, h1⟩ := hsub_tmps j hj; obtain ⟨kr, hkr, h2⟩ := hsub_s k hk
      exact ⟨kr, hkr, h1.trans h2⟩
    have hsub_raw_d : ∀ j < ua.toNat, ∃ x ∈ rhs,
        LitEquiv (cnfOfClauses F_cur) x (tmpd[j]?.getD 0#32).toNat := fun j hj => by
      obtain ⟨k, hk, hget⟩ := hsub_d j hj; obtain ⟨x, hx, he⟩ := hrhs_of_raw k hk
      exact ⟨x, hx, by rwa [hget]⟩
    have htmpd_lt : ∀ j < ua.toNat, (tmpd[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
      fun j hj => by obtain ⟨k, hk, hget⟩ := hsub_d j hj; rw [hget]; exact hraw_lt k hk
    dsimp only [Blocks.get]
    refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
      sym => fsteps_nogrp; ftactic => exact h) ?_
    intro J847 hJ847
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsub_unass : ∀ l ∈ (tmps.take na.toNat).map BitVec.toNat,
              ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l := fun l hl => by
            rw [List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
            obtain ⟨j, hj, hget⟩ := ev_lt_take_of_mem hb; simp only [Nat.lt_min] at hj
            obtain ⟨k, hk, hgk⟩ := hsub_s j hj.1; obtain ⟨x, hx, he⟩ := hrhs_of_raw k hk
            refine ⟨x, hx, ?_⟩; rw [← hgk, hget, Option.getD_some] at he; exact he
          have hun := t0_andFold_clash_pair hand0 hsub_unass (hcl_d hc)
          refine ev_unit_wp Γ hUnit hokd (ev_bv32_xor1_lt_cv hlhs_lt)
            (by change (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs ^^^ 1#32).toNat])
                rw [cg_bv32_xor1_eq_litNeg]; exact hun) hmd hQ2
            fun ch' h' vs' m' _ _ hok' hm' => by
              sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                (fun h => False.elim (Bool.noConfusion h)), hm'⟩
      · ftactic =>
          obtain ⟨hua_pos, hcov_d⟩ := huf_d hc
          have hev_d := t0_dedup_eval (hcv ▸ hvs0) (by omega) hand0 hfwd_s hcov_d hsub_raw_d
          have h0_d : 0 < tmpd.length := by omega
          refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
            sym => fsteps_nogrp) ?_
          intro J848 hJ848
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hua1 : ua.toNat = 1 := by rw [hc]; rfl
                have ht0_lt : (tmpd[0]'h0_d).toNat < 2 * h0.cur_vars.toNat := by
                  simpa [List.getElem?_eq_getElem h0_d] using htmpd_lt 0 (by omega)
                have ht0_eqv : LitEquiv (cnfOfClauses F_cur) lhs.toNat (tmpd[0]'h0_d).toNat :=
                  ev_litEquiv_of_eval fun α hα => by
                    have h := hev_d α hα
                    rw [hua1, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
                      List.getElem?_eq_getElem h0_d, Option.getD_some] at h
                    exact h
                have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hmd
                clear hmd
                change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                  ((vsi0.set .tmp_lits tmpd).get .tmp_lits) ⋆
                  (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                    (vsi0.set .tmp_lits tmpd) ⋆ R)) md at hm_tl
                rw [show (vsi0.set .tmp_lits tmpd).get .tmp_lits = tmpd from
                  ArrVals.get_set_self vsi0 .tmp_lits tmpd] at hm_tl
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hm_p := ev_pack_single_heap (a := .tmp_lits) (by decide) (by
                      rw [show tmpd = (vsi0.set .tmp_lits tmpd).get .tmp_lits from
                        (ArrVals.get_set_self vsi0 .tmp_lits tmpd).symm] at hm_tl
                      exact hm_tl)
                    clear hm_tl
                    refine ev_equiv_wp Γ hEquiv rfl hokd hlhs_lt ht0_lt ht0_eqv hm_p hQ2
                      fun ch' h' vs' m' _ _ hok' hm' => by
                        sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                          (fun h => False.elim (Bool.noConfusion h)), hm'⟩
            · ftactic =>
                have hua_ge2 : 2 ≤ ua.toNat := by
                  have : ua.toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h); omega
                have hsb_d : (vsi0.set .tmp_lits tmpd).scratch_buf = vsi0.scratch_buf :=
                  ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi0 (by decide) tmpd
                have htmp_self : (vsi0.set .tmp_lits tmpd).tmp_lits = tmpd :=
                  ArrVals.get_set_self vsi0 .tmp_lits tmpd
                have hua_p16 : ua.toNat ≤ p16_0.toNat :=
                  Nat.le_trans hua_le (Nat.le_trans hna_le heff_le)
                have hua_td : ua.toNat ≤ tmpd.length := by rw [htl_d]; omega
                refine ev_write_pad_scr_wp Γ rfl (hsb_d.symm ▸ hs0) (hsb_d.symm ▸ hs1) hp16
                  hua_ge2 hua_p16 (by rw [htmp_self]; exact htmpd_lt)
                  (fun _ => Or.inl ⟨hmw_tag, by
                    rw [htmp_self]; exact t0_andGateDef_of_range hua_td hev_d⟩)
                  hokd hmd fun scr' m' hok' hm' => ?_
                have htmp_s : ((vsi0.set .tmp_lits tmpd).set .scratch_buf scr').tmp_lits = tmpd :=
                  (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) _ (by decide)
                    scr').trans htmp_self
                exact hJ848 (ua, true, false, ()) m' ⟨hi0, _, hok',
                  fun _ => ⟨hlhs_lt, by omega, by omega, hua_ge2,
                    by rw [htmp_s]; exact htmpd_lt,
                    Or.inl rfl, fun _ => by rw [htmp_s]; exact hev_d,
                    fun h => absurd (hgtype.symm.trans h) (by decide),
                    fun h => absurd (hgtype.symm.trans h) (by decide),
                    Or.inl hgtype⟩, hm'⟩
  · rintro Bd Ld remd ⟨ua, si, ⟨⟩⟩ md hBd hLd
      ⟨rfl, tmpd, htl_d, hua_le, hsi_le, hua_pos_if, htail_d, hsub_tmps, hcov_d, hmd⟩
    have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hmd
    clear hmd
    change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
      ((vsi0.set .tmp_lits tmpd).get .tmp_lits) ⋆
      (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
        (vsi0.set .tmp_lits tmpd) ⋆ R)) md at hm_tl
    rw [show (vsi0.set .tmp_lits tmpd).get .tmp_lits = tmpd from
      ArrVals.get_set_self vsi0 .tmp_lits tmpd] at hm_tl
    have hm_pack_back : ∀ (t : List (BitVec 32)) {m' : Mem 64},
        (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits t ⋆
          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
            (vsi0.set .tmp_lits tmpd) ⋆ R)) m' →
        EvHeap hi0 hp (vsi0.set .tmp_lits t) R m' := fun t {m'} h' =>
      ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := t) (by
        change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
          ((vsi0.set .tmp_lits t).get .tmp_lits) ⋆
          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R)) m'
        rw [show (vsi0.set .tmp_lits t).get .tmp_lits = t from
          ArrVals.get_set_self vsi0 .tmp_lits t]
        have h_eq : ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
            (vsi0.set .tmp_lits tmpd) =
            ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 :=
          ArrSet.congr_vals fun a ha =>
            ArrVals.get_set_ne (a := .tmp_lits) (b := a) vsi0
              (by simpa using (List.mem_filter.mp ha).2) tmpd
        rwa [← h_eq])
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsi_lt : si.toNat < na.toNat := by simpa using hc
          have hsi_tl : si.toNat < tmpd.length := by omega
          have hsi_ts : si.toNat < tmps.length := by omega
          let cur := tmps[si.toNat]'hsi_ts
          have hcur_tl : tmpd[si.toNat]'hsi_tl = cur := by
            have h1 := (htail_d si.toNat (Nat.le_refl _) hsi_lt).trans
              (List.getElem?_eq_getElem hsi_ts)
            rw [List.getElem?_eq_getElem hsi_tl] at h1; exact Option.some.inj h1
          have hsi1 : (si + 1).toNat = si.toNat + 1 := by bv_omega
          have hua1 : (ua + 1).toNat = ua.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [.bool]) (fun _ md' => md' = md)
                (fun _ ⟨_, ⟨⟩⟩ md' hmd' => by
                  subst md'
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m_new _pk hpk_eq _hpk_len hm_new
                      obtain ⟨ht', hs', hc'⟩ := t0_dedup_set_inv hua_le hsi_lt (by omega)
                        hsi_ts htail_d hsub_tmps hcov_d
                      rw [hpk_eq, hcur_tl] at hm_new
                      exact hLd (na.toNat - (si + 1).toNat) (ua + 1, si + 1, ()) m_new
                        (by rw [hsi1]; omega)
                        ⟨rfl, tmpd.set ua.toNat cur, by simp [htl_d],
                          by rw [hsi1, hua1]; omega, by rw [hsi1]; omega,
                          fun _ => by rw [hua1]; omega,
                          (fun j hj1 hj2 => ht' j (by rw [hsi1] at hj1; omega) hj2),
                          (fun j hj => hs' j (by rw [hua1] at hj; omega)),
                          (fun j hj => by
                            rw [hua1]; exact hc' j (by rw [hsi1] at hj; omega)),
                          hm_pack_back (tmpd.set ua.toNat cur) (by framecalc using hm_new)⟩) ?_
              intro J854 hJ854
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hc_ua
                    have hua_pos : 0 < ua.toNat := by simpa using hc_ua
                    have hum1_d : ua.toNat - 1 < tmpd.length := by omega
                    have hcp : cur = tmpd[ua.toNat - 1]'hum1_d := by
                      simpa [cur, hcur_tl] using hc
                    exact hLd (na.toNat - (si + 1).toNat) (ua, si + 1, ()) md
                      (by rw [hsi1]; omega)
                      ⟨rfl, tmpd, htl_d, by rw [hsi1]; omega, by rw [hsi1]; omega,
                      fun _ => hua_pos,
                      (fun j hj1 hj2 => htail_d j (by rw [hsi1] at hj1; omega) hj2),
                      hsub_tmps, fun j hj => by
                        rw [hsi1] at hj
                        by_cases hjs : j = si.toNat
                        · subst hjs; refine ⟨ua.toNat - 1, by omega, ?_⟩
                          rw [List.getElem?_eq_getElem hum1_d, Option.getD_some, ← hcp,
                            List.getElem?_eq_getElem hsi_ts, Option.getD_some]
                        · exact hcov_d j (by omega), hm_pack_back tmpd hm_tl⟩
                · ftactic =>
                    rename_i hc_ua _
                    have hua_pos : 0 < ua.toNat := by simpa using hc_ua
                    have hum1_d : ua.toNat - 1 < tmpd.length := by omega
                    have hcx : cur = tmpd[ua.toNat - 1]'hum1_d ^^^ 1#32 := by
                      simpa [cur, hcur_tl, show (1 : BitVec 32) = 1#32 from rfl] using hc
                    have hcl := t0_dedup_clash (by omega) (by omega) hua_pos hsi_lt rfl
                      hsub_tmps hcx
                    exact ⟨tmpd, htl_d, by omega, hsub_tmps, fun _ => hcl,
                      (fun h => False.elim (Bool.noConfusion h)), hm_pack_back tmpd hm_tl⟩
                · ftactic => exact rfl
                · ftactic => exact rfl
      · ftactic =>
          have hsi_eq : si.toNat = na.toNat := by omega
          rw [hsi_eq] at hua_pos_if hcov_d
          exact ⟨tmpd, htl_d, hsi_eq ▸ hua_le, hsub_tmps,
            (fun h => False.elim (Bool.noConfusion h)), fun _ => ⟨hua_pos_if hna_pos, hcov_d⟩,
            hm_pack_back tmpd hm_tl⟩
  · intro _ Ld _ hLd
    sym =>
      fsteps_nogrp
      ftactic =>
        exact (hLd na.toNat (0#32, 0#32, ()) ms
          ⟨rfl, tmps, htl_s, Nat.zero_le _, Nat.zero_le _,
            fun h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl,
            fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), hms⟩)

public theorem ev_tag0_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep p16_0 gtype eff_a lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J541 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 0#32)
    (hs0 : vsi0.scratch_buf[g_n]? = some lhs)
    (hs1 : vsi0.scratch_buf[g_n + 1]? = some mword)
    (hp16 : p16_0.toNat = congGateArity mword)
    (hmw_tag : (mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
      (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword)
    (heff_le : eff_a.toNat ≤ p16_0.toNat)
    (heff_cv : eff_a.toNat ≤ h0.cur_vars.toNat) (heff_max : eff_a.toNat ≤ maxA)
    (hscr_ge : g_n + 2 + eff_a.toNat ≤ vsi0.scratch_buf.length)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((vsi0.scratch_buf.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat))
    (hmode_eqv : is_simp = false → dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_a.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi0.tmp_lits[k]? = vsi0.scratch_buf[g_n + 2 + k]?)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ541 : ∀ har' nh' ch' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs vs'.tmp_lits) →
      EvHeap h' hp vs' R m' → J541 (lhs, gtype, har', nh', ch', false, ()) m') :
    wp Γ Q X (evTag0Expr hp g ctrl64 hi0.scratch_buf hi0.tmp_lits hi0.values next_ep p16_0 gtype
      eff_a lhs mode dst_lit is_simp J541) m0 := by
  subst hctrl hg_n
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have heff_vsi : eff_a.toNat ≤ hi0.max_vars.toNat := by have := hcv ▸ heff_cv; omega
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  let rhs : List Nat := ((vsi0.scratch_buf.drop (g.toNat + 2)).take eff_a.toNat).map BitVec.toNat
  let raw := vsi0.tmp_lits.take eff_a.toNat
  let substLit : BitVec 32 → BitVec 32 := fun x =>
    if is_simp = false ∧ x = mode then dst_lit else x
  let rawS := raw.map substLit
  have hraw_len : raw.length = eff_a.toNat := by simp only [raw, List.length_take]; omega
  have hrawS_len : rawS.length = eff_a.toNat := by simp only [rawS, List.length_map, hraw_len]
  have hrawS_get : ∀ k < eff_a.toNat, rawS[k]?.getD 0#32 = substLit (raw[k]?.getD 0#32) := by
    intro k hk
    have hk_r : k < raw.length := by omega
    rw [List.getElem?_eq_getElem (by omega : k < rawS.length),
      List.getElem?_eq_getElem hk_r, Option.getD_some, Option.getD_some]
    simp [rawS]
  have hrawS_lt : ∀ k < eff_a.toNat, (rawS[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
    intro k hk; rw [hrawS_get k hk]; dsimp only [substLit]
    split
    · rename_i hs; exact (hmode_eqv hs.1).1
    · have h := (htmp_i k hk).1; simpa only [raw, List.getElem?_take_of_lt hk] using h
  have hrawS_eqv : ∀ k < eff_a.toNat,
      LitEquiv (cnfOfClauses F_cur) (vsi0.scratch_buf[g.toNat + 2 + k]?.getD 0#32).toNat
        (rawS[k]?.getD 0#32).toNat := by
    intro k hk; rw [hrawS_get k hk]; dsimp only [substLit]
    have hget : raw[k]?.getD 0#32 = vsi0.scratch_buf[g.toNat + 2 + k]?.getD 0#32 := by
      simp only [raw, List.getElem?_take_of_lt hk, (htmp_i k hk).2]
    rw [hget]
    split
    · rename_i hs; rw [hs.2]; exact (hmode_eqv hs.1).2
    · exact ev_litEquiv_of_eval fun _ _ => rfl
  obtain ⟨hraw_of_rhs, hrhs_of_raw⟩ := t0_raw_of_rhs hscr_ge hrawS_eqv
  let P_t0 := T0Out maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
    h0 vs0 hp gtype lhs R
  unfold evTag0Expr
  refine wp_loop_break_group (brkTs := [.bool, .bool, i32, i32]) (lpTs := [i32, i32])
    (fun (hf, cl, na, _, ()) ml => ∃ tmpl : List (BitVec 32), tmpl.length = hi0.max_vars.toNat ∧
      na.toNat ≤ eff_a.toNat ∧
      (hf = true → ∃ k < eff_a.toNat,
        vsi0.values[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
      (cl = true → ∃ k < eff_a.toNat, rawS[k]?.getD 0#32 = lhs ^^^ 1#32) ∧
      (hf = false → cl = false →
        (∀ j < na.toNat, ∃ k < eff_a.toNat, tmpl[j]? = rawS[k]?) ∧
        (∀ k < eff_a.toNat, vsi0.values[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
          ∃ j < na.toNat, tmpl[j]? = rawS[k]?)) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpl) R ml)
    (fun rem (na, il, ()) ml => rem = eff_a.toNat - il.toNat ∧ ∃ tmpl : List (BitVec 32),
      tmpl.length = hi0.max_vars.toNat ∧ na.toNat ≤ il.toNat ∧ il.toNat ≤ eff_a.toNat ∧
      (∀ j, il.toNat ≤ j → j < eff_a.toNat → tmpl[j]? = raw[j]?) ∧
      (∀ j < na.toNat, ∃ k < eff_a.toNat, tmpl[j]? = rawS[k]?) ∧
      (∀ k < il.toNat, vsi0.values[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
        ∃ j < na.toNat, tmpl[j]? = rawS[k]?) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpl) R ml) ?_ ?_ ?_
  · rintro _ ⟨hf, cl, na, _, ⟨⟩⟩ ml ⟨tmpl, htl_l, hna_le, hhf_l, hcl_l, hnohf_l, hml⟩
    have hokl := evCoreOk_tmp hok0 htl_l
    dsimp only [Blocks.get]
    refine wp_join_group (ts := [i32, .bool, .bool, .bool])
      (fun (har', nh', ch', _, ()) mj => P_t0 (har', nh', ch', ()) mj)
      (fun _ ⟨har', nh', ch', _, ⟨⟩⟩ mj ⟨hj, vsj, hk, hg, hm⟩ => by
        sym => fsteps_nogrp; ftactic => exact hJ541 har' nh' ch' hj vsj mj hk hg hm) ?_
    intro J643 hJ643
    refine wp_join_group (ts := [])
      (fun () m644 => m644 = ml ∧ (hf = true ∨ cl = true))
      (fun _ () m644 ⟨hm_eq, hor⟩ => by
        subst m644
        have hun : (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs.toNat]) := by
          rcases hor with hhf | hcl
          · obtain ⟨k, hk, hff⟩ := hhf_l hhf
            obtain ⟨x, hx_mem, hx_eqv⟩ := hrhs_of_raw k hk
            exact t0_andFold_has_false (hcv ▸ hvs0) hand0
              ⟨x, hx_mem, (rawS[k]?.getD 0#32).toNat, hrawS_lt k hk, hx_eqv, hff⟩
          · obtain ⟨k, hk, hxor⟩ := hcl_l hcl
            obtain ⟨x, hx_mem, hx_eqv⟩ := hrhs_of_raw k hk
            refine t0_andFold_clash_lhs hand0 ⟨x, hx_mem, ?_⟩
            rw [hxor, cg_bv32_xor1_eq_litNeg] at hx_eqv; exact hx_eqv
        dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ev_unit_wp Γ hUnit hokl (ev_bv32_xor1_lt_cv hlhs_lt)
              (by change (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs ^^^ 1#32).toNat])
                  rw [cg_bv32_xor1_eq_litNeg]; exact hun) hml hQ2
              fun ch' h' vs' m' _ _ hok' hm' => by
                sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                  (fun h => False.elim (Bool.noConfusion h)), hm'⟩) ?_
    intro J644 hJ644
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl hc⟩
      · ftactic => exact ⟨rfl, Or.inr hc⟩
      · ftactic =>
          rename_i hhf_f
          obtain ⟨hsub_l, hnohf'⟩ := hnohf_l hhf_f hc
          have hcl_f : cl = false := hc
          refine wp_join_group (ts := [i32, .bool, .bool, .bool])
            (fun (har', nh', ch', _, ()) mj => P_t0 (har', nh', ch', ()) mj)
            (fun _ ⟨har', nh', ch', _, ⟨⟩⟩ mj h => by
              sym => fsteps_nogrp; ftactic => exact h) ?_
          intro J645 hJ645
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hna0 : na.toNat = 0 := by rw [hc]; rfl
                have hun := t0_andFold_all_true (hcv ▸ hvs0) hand0 fun x hx => by
                  obtain ⟨k, hk, heqv⟩ := hraw_of_rhs x hx
                  refine ⟨(rawS[k]?.getD 0#32).toNat, hrawS_lt k hk, heqv, ?_⟩
                  rcases hnohf' k hk with h1 | ⟨j, hj, _⟩
                  · exact h1
                  · omega
                refine ev_unit_wp Γ hUnit hokl hlhs_lt hun hml hQ2
                  fun ch' h' vs' m' _ _ hok' hm' => by
                    sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                      (fun h => False.elim (Bool.noConfusion h)), hm'⟩
            · ftactic =>
                have hna_pos : 0 < na.toNat := by
                  rcases Nat.eq_zero_or_pos na.toNat with hz | hp'
                  · exact absurd (BitVec.eq_of_toNat_eq hz) hc
                  · exact hp'
                have hfwd_l : ∀ x ∈ rhs, ∃ r < 2 * h0.cur_vars.toNat,
                    LitEquiv (cnfOfClauses F_cur) x r ∧
                    (vsi0.values[r]?.getD 0#8 = 1#8 ∨
                      ∃ j < na.toNat, (tmpl[j]?.getD 0#32).toNat = r) := by
                  intro x hx; obtain ⟨k, hk, heqv⟩ := hraw_of_rhs x hx
                  refine ⟨(rawS[k]?.getD 0#32).toNat, hrawS_lt k hk, heqv, ?_⟩
                  rcases hnohf' k hk with h1 | ⟨j, hj, hget⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨j, hj, by rw [hget]⟩
                refine wp_join_group (ts := [])
                  (fun () ms => ∃ tmps : List (BitVec 32), tmps.length = hi0.max_vars.toNat ∧
                    (∀ j < na.toNat, ∃ k < eff_a.toNat, tmps[j]? = rawS[k]?) ∧
                    (∀ x ∈ rhs, ∃ r < 2 * h0.cur_vars.toNat,
                      LitEquiv (cnfOfClauses F_cur) x r ∧
                      (vsi0.values[r]?.getD 0#8 = 1#8 ∨
                        ∃ j < na.toNat, (tmps[j]?.getD 0#32).toNat = r)) ∧
                    EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R ms) ?_ ?_
                · rintro _ ⟨⟩ ms ⟨tmps, htl_s, hsub_s, hfwd_s, hms⟩
                  simp only [Blocks.get, hcl_f]
                  change wp Γ Q X (evTag0DedupAst hp g ctrl64 hi0.scratch_buf hi0.tmp_lits
                    next_ep p16_0 eff_a lhs na false J645) ms
                  exact ev_tag0_dedup_wp Γ hUnit hEquiv rfl rfl hgtype hs0 hs1 hp16 hmw_tag
                    heff_le heff_cv heff_max hlhs_lt hand0 hrhs_of_raw hrawS_lt hok0 hna_pos
                    hna_le htl_s hsub_s hfwd_s hms hQ2 (fun har' nh' ch' cl' mj h =>
                      hJ645 (har', nh', ch', cl', ()) mj h)
                · intro _ _
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨tmpl, htl_l, hsub_l, hfwd_l, hml⟩
                    · ftactic =>
                        have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hml
                        clear hml
                        change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                          ((vsi0.set .tmp_lits tmpl).get .tmp_lits) ⋆
                          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                            (vsi0.set .tmp_lits tmpl) ⋆ R)) ml at hm_tl
                        rw [show (vsi0.set .tmp_lits tmpl).get .tmp_lits = tmpl from
                          ArrVals.get_set_self vsi0 .tmp_lits tmpl] at hm_tl
                        let R_sort := (Eq (hi0.At hp) ⋆
                          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                            (vsi0.set .tmp_lits tmpl) ⋆ R))
                        c0_hcall hSort
                        refine ⟨tmpl, R_sort, by omega,
                          by dsimp only [R_sort]; framecalc using hm_tl,
                          fun tmps ms htl_s hperm_s _ hms => ?_⟩
                        have hm_p : EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R ms :=
                          ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := tmps) (by
                            dsimp only [R_sort] at hms
                            change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                              ((vsi0.set .tmp_lits tmps).get .tmp_lits) ⋆
                              (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                                vsi0 ⋆ R)) ms
                            rw [show (vsi0.set .tmp_lits tmps).get .tmp_lits = tmps from
                              ArrVals.get_set_self vsi0 .tmp_lits tmps]
                            have h_eq : ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                                (vsi0.set .tmp_lits tmpl) =
                                ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 :=
                              ArrSet.congr_vals fun a ha =>
                                ArrVals.get_set_ne (a := .tmp_lits) (b := a) vsi0
                                  (by simpa using (List.mem_filter.mp ha).2) tmpl
                            rw [← h_eq]; framecalc using hms)
                        obtain ⟨hsub_s, hfwd_s⟩ := t0_post_sort (htl_s.trans htl_l) htl_l
                          hna_le (Nat.le_trans (hcv_nat ▸ heff_cv) hcv_le) hperm_s hsub_l hfwd_l
                        sym =>
                          fsteps_nogrp
                          ftactic => exact ⟨tmps, htl_s.trans htl_l, hsub_s, hfwd_s, hm_p⟩
                    · ftactic => exact ⟨tmpl, htl_l, hsub_l, hfwd_l, hml⟩
  · rintro Bl Ll rem ⟨na, il, ⟨⟩⟩ ml hBl hLl
      ⟨rfl, tmpl, htl_l, hna_le, hil_le, htail_l, hsub_l, hnohf_l, hml⟩
    have hm_tv := ev_carve_tmp_vals hml
    clear hml
    rw [show (vsi0.set .tmp_lits tmpl).tmp_lits = tmpl from
      ArrVals.get_set_self vsi0 .tmp_lits tmpl,
      show (vsi0.set .tmp_lits tmpl).values = vsi0.values from
      ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vsi0 (by decide) tmpl] at hm_tv
    have hpack_l : ∀ (t : List (BitVec 32)) {m' : Mem 64},
        (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits t ⋆
          array (t := i8) hi0.values vsi0.values ⋆
          (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values]))
            (vsi0.set .tmp_lits tmpl) ⋆ R)) m' →
        EvHeap hi0 hp (vsi0.set .tmp_lits t) R m' := fun t {m'} hm' => by
      have h_eq : ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values]))
          (vsi0.set .tmp_lits tmpl) =
          ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vsi0 :=
        ArrSet.congr_vals fun a ha =>
          ArrVals.get_set_ne (a := .tmp_lits) (b := a) vsi0 (fun h' => by
            have := (List.mem_filter.mp ha).2; simp at this; exact this.1 h') tmpl
      rw [h_eq] at hm'
      exact ev_pack_tmp_vals hm'
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hil_lt : il.toNat < eff_a.toNat := by simpa using hc
          have hil_tl : il.toNat < tmpl.length := by omega
          have hil_raw : il.toNat < raw.length := by omega
          have hil_rawS : il.toNat < rawS.length := by omega
          have hr_tl : tmpl[il.toNat]'hil_tl = raw[il.toNat]'hil_raw := by
            have h1 := (htail_l il.toNat (Nat.le_refl _) hil_lt).trans
              (List.getElem?_eq_getElem hil_raw)
            rw [List.getElem?_eq_getElem hil_tl] at h1; exact Option.some.inj h1
          have hrS_eq : rawS[il.toNat]'hil_rawS = substLit (raw[il.toNat]'hil_raw) := by
            simp [rawS]
          have hr_lt : (rawS[il.toNat]'hil_rawS).toNat < 2 * h0.cur_vars.toNat := by
            simpa [List.getElem?_eq_getElem hil_rawS] using hrawS_lt il.toNat hil_lt
          have hr_vals' : (rawS[il.toNat]'hil_rawS).toNat < vsi0.values.length := by omega
          have hrv_dom := (hcv ▸ hvs0).domain (rawS[il.toNat]'hil_rawS).toNat hr_lt
          have hil1 : (il + 1).toNat = il.toNat + 1 := by bv_omega
          have hna1 : (na + 1).toNat = na.toNat + 1 := by bv_omega
          have hil1_32 : (il + 1#32).toNat = il.toNat + 1 := hil1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i32])
                (fun (r, ()) mr => mr = ml ∧ r = rawS[il.toNat]'hil_rawS)
                (fun _ ⟨r, ⟨⟩⟩ mr ⟨hmr, hr_eq⟩ => by
                  subst mr hr_eq
                  dsimp only [Blocks.get]
                  refine wp_join_group (ts := []) (fun () m749 => m749 = ml)
                    (fun _ () m749 hm749 => by
                      subst m749
                      dsimp only [Blocks.get]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hff := t0_vals_ff_of_slt0 hil_rawS hr_vals' hrv_dom
                              (by exact hc)
                            exact ⟨tmpl, htl_l, by omega, fun _ => ⟨il.toNat, hil_lt, hff⟩,
                              (fun h => False.elim (Bool.noConfusion h)),
                              (fun h => False.elim (Bool.noConfusion h)), hpack_l tmpl hm_tv⟩
                        · ftactic =>
                            have hnslt :
                                ((vsi0.values[(rawS[il.toNat]'hil_rawS).toNat]'hr_vals').signExtend
                                  32).slt 0#32 = false := hc
                            refine wp_join_group (ts := [i32])
                              (fun (na', ()) ml' => ∃ t' : List (BitVec 32),
                                t'.length = hi0.max_vars.toNat ∧
                                na'.toNat ≤ (il + 1#32).toNat ∧ (il + 1#32).toNat ≤ eff_a.toNat ∧
                                (∀ j, (il + 1#32).toNat ≤ j → j < eff_a.toNat →
                                  t'[j]? = raw[j]?) ∧
                                (∀ j < na'.toNat, ∃ k < eff_a.toNat, t'[j]? = rawS[k]?) ∧
                                (∀ k < (il + 1#32).toNat,
                                  vsi0.values[(rawS[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
                                  ∃ j < na'.toNat, t'[j]? = rawS[k]?) ∧
                                EvHeap hi0 hp (vsi0.set .tmp_lits t') R ml')
                              (fun _ ⟨na', ⟨⟩⟩ ml' h => by
                                obtain ⟨t', htl', hna', hil', hrest⟩ := h
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hLl (eff_a.toNat - (il + 1).toNat) (na', il + 1, ())
                                      ml' (by rw [hil1]; omega)
                                      ⟨rfl, t', htl', hna', hil', hrest⟩) ?_
                            intro Jna hJna
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  obtain ⟨ht', hs', hn'⟩ := t0_pass1_set_inv hna_le hil_lt
                                    (by omega) hil_rawS htail_l hsub_l hnohf_l
                                  rename_i m_new _pk hpk_eq _hpk_len hm_new
                                  rw [hpk_eq] at hm_new
                                  exact ⟨tmpl.set na.toNat (rawS[il.toNat]'hil_rawS),
                                    by simp [htl_l], by rw [hil1_32, hna1]; omega,
                                    by rw [hil1_32]; omega,
                                    (fun j hj1 hj2 => ht' j (by rw [hil1_32] at hj1; omega) hj2),
                                    (fun j hj => hs' j (by rw [hna1] at hj; omega)),
                                    (fun k hk => by
                                      rw [hna1]; exact hn' k (by rw [hil1_32] at hk; omega)),
                                    hpack_l _ (by framecalc using hm_new)⟩
                              · ftactic =>
                                  have h1_val := t0_vals_1_of_nslt0_ne0 hil_rawS hr_vals' hrv_dom
                                    hnslt hc
                                  exact ⟨tmpl, htl_l, by rw [hil1_32]; omega,
                                    by rw [hil1_32]; omega,
                                    (fun j hj1 hj2 =>
                                      htail_l j (by rw [hil1_32] at hj1; omega) hj2),
                                    hsub_l,
                                    fun k hk => by
                                      rw [hil1_32] at hk; by_cases hki : k = il.toNat
                                      · subst hki; exact Or.inl h1_val
                                      · exact hnohf_l k (by omega), hpack_l tmpl hm_tv⟩) ?_
                  intro J749 hJ749
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact rfl
                    · ftactic =>
                        have hcl_x : rawS[il.toNat]?.getD 0#32 = lhs ^^^ 1#32 := by
                          rw [List.getElem?_eq_getElem hil_rawS, Option.getD_some]
                          simpa [show (1 : BitVec 32) = 1#32 from rfl] using hc
                        exact ⟨tmpl, htl_l, by omega, (fun h => False.elim (Bool.noConfusion h)),
                          fun _ => ⟨il.toNat, hil_lt, hcl_x⟩,
                          (fun _ h => False.elim (Bool.noConfusion h)), hpack_l tmpl hm_tv⟩
                    · ftactic => exact rfl) ?_
              intro J649 hJ649
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨rfl, ?_⟩
                    rw [hrS_eq, hr_tl]; dsimp only [substLit]; simp [hc]
                · ftactic =>
                    rename_i his_f
                    refine ⟨rfl, ?_⟩
                    rw [hrS_eq, ← hr_tl]; dsimp only [substLit]; simp [his_f, hc]
                · ftactic =>
                    rename_i his_f
                    refine ⟨rfl, ?_⟩
                    rw [hrS_eq, hr_tl]; dsimp only [substLit]
                    have hne : raw[il.toNat]'hil_raw ≠ mode := by rw [← hr_tl]; exact hc
                    simp [his_f, hne]
      · ftactic =>
          have hil_eq : il.toNat = eff_a.toNat := by omega
          exact ⟨tmpl, htl_l, by omega, (fun h => False.elim (Bool.noConfusion h)),
            (fun h => False.elim (Bool.noConfusion h)),
            fun _ _ => ⟨hsub_l, hil_eq ▸ hnohf_l⟩, hpack_l tmpl hm_tv⟩
  · intro _ _ _ hLp
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hLp eff_a.toNat (0#32, 0#32, ()) m0 ⟨rfl, vsi0.tmp_lits, htmpl0, Nat.zero_le _,
          Nat.zero_le _, fun j _ hj => by simp only [raw, List.getElem?_take_of_lt hj],
          fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
          (by rw [show vsi0.set .tmp_lits vsi0.tmp_lits = vsi0 from
                ArrVals.ext fun a => by cases a <;> rfl]
              exact hm0)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
