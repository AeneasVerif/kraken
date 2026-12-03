/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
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

Proves `ev_tag0_wp` for `evTag0Expr` (AND / wide-AND gate simplification, deduplication,
unit/equivalence folding, and hash-gate preparation in `kissat_congruence_eval_gate`).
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
    {lhs0 lhs : Nat} {rhs : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs0 rhs)
    (hlhs : LitEquiv (cnfOfClauses F_cur) lhs0 lhs)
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
  exact ⟨litNeg lhs, List.mem_cons_self .., by
    rw [evalLitVal_litNeg, ← litEquiv_eval hα hlhs, hl0]; rfl⟩

private theorem t0_andFold_all_true {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} (hvs : CongValsSound F_cur cv vals)
    {lhs0 lhs : Nat} {rhs : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs0 rhs)
    (hlhs : LitEquiv (cnfOfClauses F_cur) lhs0 lhs)
    (hall : ∀ x ∈ rhs, ∃ r < 2 * cv,
      LitEquiv (cnfOfClauses F_cur) x r ∧ vals[r]?.getD 0#8 = 1#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hall_t : rhs.all (evalLitVal α) = true := List.all_eq_true.mpr fun x hx => by
    obtain ⟨r, hr_lt, heqv, hval⟩ := hall x hx
    rw [litEquiv_eval hα heqv]; exact cg_entails_eval_true (hvs.true_sound r hr_lt hval) hα
  have hl0 := andGateDef_eval hα hand; rw [hall_t] at hl0
  exact ⟨lhs, List.mem_cons_self .., by rw [← litEquiv_eval hα hlhs, hl0]⟩

private theorem t0_andFold_clash {F_cur : List (List Nat)} {lhs0 lhs : Nat}
    {rhs unass : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs0 rhs)
    (hlhs : LitEquiv (cnfOfClauses F_cur) lhs0 lhs)
    (hsub : ∀ l ∈ unass, ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l)
    (hcl : litNeg lhs0 ∈ unass ∨ ∃ z ∈ unass, litNeg z ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg lhs]) := by
  refine cg_entails_of_eval_mem fun α hα => ⟨litNeg lhs, List.mem_cons_self .., ?_⟩
  rw [evalLitVal_litNeg]
  rcases hcl with hmem | ⟨z, hz1, hz2⟩
  · obtain ⟨x, hx, heqv⟩ := hsub (litNeg lhs0) hmem
    have hl0 := andGateDef_eval hα hand
    rw [litEquiv_eval hα hlhs] at hl0
    cases hl : evalLitVal α lhs
    · rfl
    · have hxf : evalLitVal α x = false := by
        rw [litEquiv_eval hα heqv, evalLitVal_litNeg, litEquiv_eval hα hlhs, hl]; rfl
      have hf : rhs.all (evalLitVal α) = false := List.all_eq_false.mpr ⟨x, hx, by simp [hxf]⟩
      rw [hl, hf] at hl0; cases hl0
  · obtain ⟨x1, hx1, he1⟩ := hsub z hz1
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
    rw [← litEquiv_eval hα hlhs, hl0]; rfl

private theorem t0_andFold_eval_iff {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)} (hvs : CongValsSound F_cur cv vals)
    {lhs0 lhs : Nat} {rhs unass : List Nat}
    (hand : AndGateDef (cnfOfClauses F_cur) lhs0 rhs)
    (hlhs : LitEquiv (cnfOfClauses F_cur) lhs0 lhs)
    (hfwd : ∀ x ∈ rhs, ∃ r < 2 * cv,
      LitEquiv (cnfOfClauses F_cur) x r ∧ (vals[r]?.getD 0#8 = 1#8 ∨ r ∈ unass))
    (hbwd : ∀ l ∈ unass, ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs = unass.all (evalLitVal α) := by
  intro α hα
  rw [← litEquiv_eval hα hlhs, andGateDef_eval hα hand]
  by_cases hu : unass.all (evalLitVal α) = true
  · rw [hu, List.all_eq_true]; intro x hx
    obtain ⟨r, hr_lt, heqv, hval | hmem⟩ := hfwd x hx
    · rw [litEquiv_eval hα heqv]; exact cg_entails_eval_true (hvs.true_sound r hr_lt hval) hα
    · rw [litEquiv_eval hα heqv]; exact List.all_eq_true.mp hu r hmem
  · have huf : unass.all (evalLitVal α) = false := Bool.eq_false_iff.mpr hu
    rw [huf, List.all_eq_false]; rw [List.all_eq_false] at huf
    obtain ⟨l, hl, hlf⟩ := huf; obtain ⟨x, hx, heqv⟩ := hbwd l hl
    exact ⟨x, hx, by rw [litEquiv_eval hα heqv]; exact hlf⟩

private theorem t0_raw_of_rhs {F_cur : List (List Nat)} {scr0 tmpi : List (BitVec 32)}
    {g ar_n : Nat} (_har_le : ar_n ≤ tmpi.length) (hscr_ge : g + 2 + ar_n ≤ scr0.length)
    (hraw_eqv : ∀ k < ar_n, LitEquiv (cnfOfClauses F_cur) (scr0[g + 2 + k]?.getD 0#32).toNat
      ((tmpi.take ar_n)[k]?.getD 0#32).toNat) :
    (∀ x ∈ (((scr0.drop (g + 2)).take ar_n).map BitVec.toNat),
      ∃ k < ar_n, LitEquiv (cnfOfClauses F_cur) x ((tmpi.take ar_n)[k]?.getD 0#32).toNat) ∧
    (∀ k < ar_n, ∃ x ∈ (((scr0.drop (g + 2)).take ar_n).map BitVec.toNat),
      LitEquiv (cnfOfClauses F_cur) x ((tmpi.take ar_n)[k]?.getD 0#32).toNat) := by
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
    {cv0 ar_n na_n maxv : Nat} {rhs : List Nat} {tmpl tmps raw : List (BitVec 32)}
    (htl_s : tmps.length = maxv) (htl_l : tmpl.length = maxv)
    (hna_le : na_n ≤ ar_n) (har_le : ar_n ≤ maxv)
    (hperm : List.Perm (tmps.take na_n) (tmpl.take na_n))
    (hsub_l : ∀ j < na_n, ∃ k < ar_n, tmpl[j]? = raw[k]?)
    (hfwd_l : ∀ x ∈ rhs, ∃ r < 2 * cv0, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vals[r]?.getD 0#8 = 1#8 ∨ ∃ j < na_n, (tmpl[j]?.getD 0#32).toNat = r)) :
    (∀ j < na_n, ∃ k < ar_n, tmps[j]? = raw[k]?) ∧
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
    {lhs0 lhs : BitVec 32} {rhs : List Nat} {tmps tmpd : List (BitVec 32)}
    {ua_n na_n : Nat} (htld : ua_n ≤ tmpd.length)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs0.toNat rhs)
    (hlhs_eqv : LitEquiv (cnfOfClauses F_cur) lhs0.toNat lhs.toNat)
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
  have h1 := t0_andFold_eval_iff hvs hand0 hlhs_eqv hfwd_n hbwd_n α hα
  rw [h1, List.all_map]
  have htake_eq : tmpd.take ua_n = (List.range ua_n).map (fun i => tmpd[i]?.getD 0#32) := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_map, List.length_range, Nat.min_eq_left htld]
    · intro i hi1 _
      have hi_d : i < tmpd.length := by rw [List.length_take] at hi1; omega
      simp [List.getElem_take, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi_d]
  rw [htake_eq, List.all_map]; rfl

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

private theorem t0_vals_ff_of_slt0 {vals : List (BitVec 8)} {raw : List (BitVec 32)} {il : Nat}
    (hil : il < raw.length) (hv : (raw[il]'hil).toNat < vals.length)
    (hdom : vals[(raw[il]'hil).toNat]?.getD 0#8 = 0#8 ∨
      vals[(raw[il]'hil).toNat]?.getD 0#8 = 1#8 ∨ vals[(raw[il]'hil).toNat]?.getD 0#8 = 0xFF#8)
    (hlt : ((vals[(raw[il]'hil).toNat]'hv).signExtend 32).slt 0#32 = true) :
    vals[(raw[il]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
  rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem?_eq_getElem hv, Option.getD_some]
  have hd : vals[(raw[il]'hil).toNat]'hv = 0#8 ∨ vals[(raw[il]'hil).toNat]'hv = 1#8 ∨
      vals[(raw[il]'hil).toNat]'hv = 0xFF#8 := by simpa [List.getElem?_eq_getElem hv] using hdom
  rcases hd with h | h | h <;> rw [h] at hlt ⊢ <;> first | rfl | exact absurd hlt (by decide)

private theorem t0_vals_1_of_nslt0_ne0 {vals : List (BitVec 8)} {raw : List (BitVec 32)} {il : Nat}
    (hil : il < raw.length) (hv : (raw[il]'hil).toNat < vals.length)
    (hdom : vals[(raw[il]'hil).toNat]?.getD 0#8 = 0#8 ∨
      vals[(raw[il]'hil).toNat]?.getD 0#8 = 1#8 ∨ vals[(raw[il]'hil).toNat]?.getD 0#8 = 0xFF#8)
    (hnslt : ((vals[(raw[il]'hil).toNat]'hv).signExtend 32).slt 0#32 = false)
    (hne : (vals[(raw[il]'hil).toNat]'hv).signExtend 32 ≠ 0#32) :
    vals[(raw[il]?.getD 0#32).toNat]?.getD 0#8 = 1#8 := by
  rw [List.getElem?_eq_getElem hil, Option.getD_some, List.getElem?_eq_getElem hv, Option.getD_some]
  have hd : vals[(raw[il]'hil).toNat]'hv = 0#8 ∨ vals[(raw[il]'hil).toNat]'hv = 1#8 ∨
      vals[(raw[il]'hil).toNat]'hv = 0xFF#8 := by simpa [List.getElem?_eq_getElem hv] using hdom
  rcases hd with h | h | h <;> rw [h] at hnslt hne ⊢ <;>
    first | rfl | exact absurd rfl hne | exact absurd hnslt (by decide)

private theorem t0_dedup_set0_inv {tmpd tmps : List (BitVec 32)} {si_n na_n : Nat}
    (hsi0 : si_n = 0) (h0_na : 0 < na_n) (h0_d : 0 < tmpd.length) (hsi_ts : si_n < tmps.length)
    (htail : ∀ j, si_n ≤ j → j < na_n → tmpd[j]? = tmps[j]?) :
    (∀ j, 1 ≤ j → j < na_n → (tmpd.set 0 (tmps[si_n]'hsi_ts))[j]? = tmps[j]?) ∧
    (∀ j < 1, ∃ k < na_n, (tmpd.set 0 (tmps[si_n]'hsi_ts))[j]? = tmps[k]?) ∧
    (∀ j < 1, ∃ q < 1, (tmpd.set 0 (tmps[si_n]'hsi_ts))[q]?.getD 0#32 = tmps[j]?.getD 0#32) := by
  refine ⟨fun j hj1 hj2 => by rw [List.getElem?_set_ne (by omega)]; exact htail j (by omega) hj2,
    fun j hj => ⟨0, by omega, by
      have : j = 0 := by omega
      subst this; rw [List.getElem?_set_self h0_d, List.getElem?_eq_getElem (by omega)]
      simp [hsi0]⟩,
    fun j hj => ⟨0, by decide, by
      have : j = 0 := by omega
      subst this; rw [List.getElem?_set_self h0_d, Option.getD_some,
        List.getElem?_eq_getElem (by omega), Option.getD_some]; simp [hsi0]⟩⟩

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

private theorem t0_pass1_set_inv {tmpl raw : List (BitVec 32)} {vals : List (BitVec 8)}
    {na_n il_n ar_n : Nat} (hna_le : na_n ≤ il_n) (hil_lt : il_n < ar_n)
    (hna_d : na_n < tmpl.length) (hil_r : il_n < raw.length)
    (htail : ∀ j, il_n ≤ j → j < ar_n → tmpl[j]? = raw[j]?)
    (hsub : ∀ j < na_n, ∃ k < ar_n, tmpl[j]? = raw[k]?)
    (hnohf : ∀ k < il_n, vals[(raw[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
      ∃ j < na_n, tmpl[j]? = raw[k]?) :
    let t' := tmpl.set na_n (raw[il_n]'hil_r)
    (∀ j, il_n + 1 ≤ j → j < ar_n → t'[j]? = raw[j]?) ∧
    (∀ j < na_n + 1, ∃ k < ar_n, t'[j]? = raw[k]?) ∧
    (∀ k < il_n + 1, vals[(raw[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
      ∃ j < na_n + 1, t'[j]? = raw[k]?) := by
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

private theorem t0_vals_gt0_eq1 {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)}
    (hvs : CongValsSound F_cur cv vals) {l : Nat} (hl : l < 2 * cv) (hv_len : l < vals.length)
    (hgt : (0#32 : BitVec 32).slt ((vals[l]'hv_len).signExtend 32) = true) :
    vals[l]?.getD 0#8 = 1#8 := by
  have hd := hvs.domain l hl
  rw [List.getElem?_eq_getElem hv_len, Option.getD_some] at hd ⊢
  rcases hd with h | h | h <;> rw [h] at hgt ⊢ <;> first | rfl | exact absurd hgt (by decide)

/-! ## 2. Canonical AND-Gate WP Theorem (`ev_tag0_wp`) -/

private abbrev T0Out (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64)
    (gtype lhs : BitVec 32) (R : Mem 64 → Prop) :
    Tup Val [i32, .bool, .bool] → Mem 64 → Prop :=
  fun (har', nh', _, ()) mj => ∃ hj vsj,
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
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
    (h ctrl_off ld5 ld7 : V i64) (next_ep p19 r28 raw_lhs p42 : V i32)
    (J44 : L [i32, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[.bool, i32, i32]]) (fun (_J47, ()) => .cons (fun (p48, (p49, (_p50, ()))) =>
  .group (sig := [[i32, .bool, .bool]]) (fun (_J51, ()) => .cons (fun (p52, (p53, (p54, ()))) =>
  .jump J44 (.var p52, (.var p53, (.var p54, ()))) ) .nil) fun (J51, ()) => .jnz (.var p48) (
  evL2 (.xor i32) (.var r28) (.imm 1) fun v52 => evUnitExpr h v52 next_ep (.imm false) (fun p56 =>
  .jump J51 (.var p19, (.imm false, (.var p56, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J52, ()) => .cons (fun (p53, (p54, (p55, ()))) =>
  .jump J51 (.var p53, (.var p54, (.var p55, ()))) ) .nil) fun (J52, ()) =>
  evCmp32 .eq (.var p49) (.imm 0) fun v53 => .jnz (.var v53) (
  evUnitExpr h r28 next_ep (.imm false) (fun p57 =>
  .jump J52 (.var p19, (.imm false, (.var p57, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J54, ()) => .cons (fun (p55, (p56, (p57, ()))) =>
  .jump J52 (.var p55, (.var p56, (.var p57, ()))) ) .nil) fun (J54, ()) =>
  evCmp32 .eq (.var p49) (.imm 1) fun v55 => .jnz (.var v55) ( evLdK32 ld5 0 fun ld59 =>
  evEquivEnq2Expr h ctrl_off r28 ld59 next_ep (.imm false) (fun p63 =>
  .jump J54 (.var p19, (.imm false, (.var p63, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J56, ()) => .cons (fun (p57, (p58, (p59, ()))) =>
  .jump J54 (.var p57, (.var p58, (.var p59, ()))) ) .nil) fun (J56, ()) =>
  evLd8 ld7 r28 fun ld59 => evSgn0 .sgt ld59 fun v63 => .jnz (.var v63) (
  .group (sig := [[.bool, i32]]) (fun (J64, ()) => .cons (fun (p65, (p66, ())) =>
  evCmp32 .ult (.var p66) (.var p49) fun v67 => .jnz (.var v67) ( evLd32 ld5 p66 fun ld71 =>
  evUnitExpr h ld71 next_ep (.var p65) (fun p75 =>
  evL2 (.add i32) (.var p66) (.imm 1) fun v76 => .jump J64 (.var p75, (.var v76, ())) ) ) (
  .jump J56 (.var p19, (.imm false, (.var p65, ()))) ) ) .nil) fun (J64, ()) =>
  .jump J64 (.imm false, (.imm 0, ())) ) ( .jump J56 (.var p49, (.imm true, (.imm false, ()))) ) )
  ) ) ) .nil) fun (J47, ()) =>
  .group (sig := [[i32, i32]]) (fun (J48, ()) => .cons (fun (p49, (p50, ())) =>
  evCmp32 .ult (.var p50) (.var p42) fun v51 => .jnz (.var v51) ( evLd32 ld5 p50 fun ld55 =>
  evL2 (.add i32) (.var p50) (.imm 1) fun v56 => evL2 (.xor i32) (.var raw_lhs) (.imm 1) fun v57 =>
  evCmp32 .eq (.var ld55) (.var v57) fun v58 => .jnz (.var v58) (
  .jump J47 (.imm true, (.var p49, (.var v56, ()))) ) (
  .group (sig := [[.bool, i32]]) (fun (_J59, ()) => .cons (fun (_p60, (p61, ())) =>
  .jump J48 (.var p61, (.var v56, ())) ) .nil) fun (J59, ()) =>
  evCmp32 .eq (.var p49) (.imm 0) fun v60 => .jnz (.var v60) (
  .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v61, ()) =>
  evL2 (.mul i64) (.var v61) (.imm 4) fun v62 => evL2 (.add i64) (.var ld5) (.var v62) fun v63 =>
  .store (t := i32) (.var ld55) (.var v63) ( .jump J59 (.imm false, (.imm 1, ()))) ) (
  evL2 (.sub i32) (.var p49) (.imm 1) fun v61 => evLd32 ld5 v61 fun ld65 =>
  evCmp32 .eq (.var ld55) (.var ld65) fun v66 => .jnz (.var v66) (
  .jump J48 (.var p49, (.var v56, ())) ) ( evL2 (.xor i32) (.var ld65) (.imm 1) fun v67 =>
  evCmp32 .eq (.var ld55) (.var v67) fun v68 => .jnz (.var v68) (
  .jump J47 (.imm true, (.var p49, (.var v56, ()))) ) (
  .let_ ⟨.zext 32 64, (.var p49, ())⟩ fun (v69, ()) =>
  evL2 (.mul i64) (.var v69) (.imm 4) fun v70 => evL2 (.add i64) (.var ld5) (.var v70) fun v71 =>
  .store (t := i32) (.var ld55) (.var v71) ( evL2 (.add i32) (.var p49) (.imm 1) fun v72 =>
  .jump J59 (.imm false, (.var v72, ()))) ) ) ) ) ) (
  .jump J47 (.imm false, (.var p49, (.var p50, ()))) ) ) .nil) fun (J48, ()) =>
  .jump J48 (.imm 0, (.imm 0, ()))

private theorem ev_tag0_dedup_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp ctrl64 : BitVec 64} {ms : Mem 64}
    {next_ep arity gtype lhs lhs0 na : BitVec 32}
    {raw tmps : List (BitVec 32)} {rhs : List Nat}
    {J44 : Cont [i32, .bool, .bool]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 0#32)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlhs_eqv : LitEquiv (cnfOfClauses F_cur) lhs0.toNat lhs.toNat)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs0.toNat rhs)
    (hrhs_of_raw : ∀ k < arity.toNat, ∃ x ∈ rhs,
      LitEquiv (cnfOfClauses F_cur) x (raw[k]?.getD 0#32).toNat)
    (hraw_lt : ∀ k < arity.toNat, (raw[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi0)
    (hna_pos : 0 < na.toNat) (hna_le : na.toNat ≤ arity.toNat)
    (htl_s : tmps.length = hi0.max_vars.toNat)
    (hsub_s : ∀ j < na.toNat, ∃ k < arity.toNat, tmps[j]? = raw[k]?)
    (hfwd_s : ∀ x ∈ rhs, ∃ r < 2 * h0.cur_vars.toNat, LitEquiv (cnfOfClauses F_cur) x r ∧
      (vsi0.values[r]?.getD 0#8 = 1#8 ∨ ∃ j < na.toNat, (tmps[j]?.getD 0#32).toNat = r))
    (hms : EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R ms)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ44 : ∀ xs mj, T0Out maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 vs0 hp
      gtype lhs R xs mj → J44 xs mj) :
    wp Γ Q X (evTag0DedupAst hp ctrl64 hi0.tmp_lits hi0.values next_ep arity lhs lhs0 na J44)
      ms := by
  subst hctrl
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  let P_t0 := T0Out maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0 scr_in h0 vs0 hp
    gtype lhs R
  unfold evTag0DedupAst
  refine wp_loop_break_group (brkTs := [.bool, i32, i32]) (lpTs := [i32, i32])
    (fun (clash, ua, _, ()) md => ∃ tmpd : List (BitVec 32), tmpd.length = hi0.max_vars.toNat ∧
      ua.toNat ≤ na.toNat ∧ (∀ j < ua.toNat, ∃ k < na.toNat, tmpd[j]? = tmps[k]?) ∧
      (clash = true → litNeg lhs0.toNat ∈ (tmps.take na.toNat).map BitVec.toNat ∨
        ∃ z ∈ (tmps.take na.toNat).map BitVec.toNat,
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
    have hsub_d : ∀ j < ua.toNat, ∃ k < arity.toNat, tmpd[j]? = raw[k]? := fun j hj => by
      obtain ⟨k, hk, h1⟩ := hsub_tmps j hj; obtain ⟨kr, hkr, h2⟩ := hsub_s k hk
      exact ⟨kr, hkr, h1.trans h2⟩
    have hsub_raw_d : ∀ j < ua.toNat, ∃ x ∈ rhs,
        LitEquiv (cnfOfClauses F_cur) x (tmpd[j]?.getD 0#32).toNat := fun j hj => by
      obtain ⟨k, hk, hget⟩ := hsub_d j hj; obtain ⟨x, hx, he⟩ := hrhs_of_raw k hk
      exact ⟨x, hx, by rwa [hget]⟩
    have htmpd_lt : ∀ j < ua.toNat, (tmpd[j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
      fun j hj => by obtain ⟨k, hk, hget⟩ := hsub_d j hj; rw [hget]; exact hraw_lt k hk
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
          sym => fsteps_nogrp; ftactic => exact hJ44 (har', nh', ch', ()) mj h) ?_
        intro Jt0c hJt0c
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsub_unass : ∀ l ∈ (tmps.take na.toNat).map BitVec.toNat,
                  ∃ x ∈ rhs, LitEquiv (cnfOfClauses F_cur) x l := fun l hl => by
                rw [List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
                obtain ⟨j, hj, hget⟩ := ev_lt_take_of_mem hb; simp only [Nat.lt_min] at hj
                obtain ⟨k, hk, hgk⟩ := hsub_s j hj.1; obtain ⟨x, hx, he⟩ := hrhs_of_raw k hk
                refine ⟨x, hx, ?_⟩; rw [← hgk, hget, Option.getD_some] at he; exact he
              have hun := t0_andFold_clash hand0 hlhs_eqv hsub_unass (hcl_d hc)
              refine ev_unit_wp Γ hUnit hokd (ev_bv32_xor1_lt_cv hlhs_lt)
                (by change (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs ^^^ 1#32).toNat])
                    rw [cg_bv32_xor1_eq_litNeg]; exact hun) hmd hQ2
                fun ch' h' vs' m' _ _ hok' hm' => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h', vs', hok', (fun h => False.elim (Bool.noConfusion h)), hm'⟩
          · ftactic =>
              obtain ⟨hua_pos, hcov_d⟩ := huf_d hc
              have hev_d := t0_dedup_eval (hcv ▸ hvs0) (by omega) hand0 hlhs_eqv hfwd_s hcov_d
                hsub_raw_d
              have h0_d : 0 < tmpd.length := by omega
              refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
                sym => fsteps_nogrp; ftactic => exact hJt0c (har', nh', ch', ()) mj h) ?_
              intro Jt0d hJt0d
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
                    sym => fsteps_nogrp; ftactic => exact hJt0d (har', nh', ch', ()) mj h) ?_
                  intro Jt0e hJt0e
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hua1 : ua.toNat = 1 := by rw [hc]; rfl
                        have ht0_lt : (tmpd[0]'h0_d).toNat < 2 * h0.cur_vars.toNat := by
                          simpa [List.getElem?_eq_getElem h0_d] using htmpd_lt 0 (by omega)
                        have ht0_eqv : LitEquiv (cnfOfClauses F_cur) lhs.toNat
                            (tmpd[0]'h0_d).toNat :=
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
                            refine ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl hokd hlhs_lt ht0_lt
                              ht0_eqv hm_p hQ2 fun ch' h' vs' m' _ hok' hm' => by
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨h', vs', hok',
                                      (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                    · ftactic =>
                        have hua_ge2 : 2 ≤ ua.toNat := by
                          have : ua.toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h); omega
                        refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
                          sym => fsteps_nogrp; ftactic => exact hJt0e (har', nh', ch', ()) mj h) ?_
                        intro Jt0f hJt0f
                        have hm_vl := ev_carve_single_heap (a := .values) (by decide) hmd
                        clear hmd
                        change (Eq (hi0.At hp) ⋆ array (t := i8) hi0.values
                          ((vsi0.set .tmp_lits tmpd).get .values) ⋆
                          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .values))
                            (vsi0.set .tmp_lits tmpd) ⋆ R)) md at hm_vl
                        rw [show (vsi0.set .tmp_lits tmpd).get .values = vsi0.values from
                          ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vsi0 (by decide)
                            tmpd] at hm_vl
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hm_p := ev_pack_single_heap (a := .values) (by decide) (by
                                rw [show vsi0.values = (vsi0.set .tmp_lits tmpd).get .values from
                                  (ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vsi0
                                    (by decide) tmpd).symm] at hm_vl
                                exact hm_vl)
                              clear hm_vl
                              have hv1 := t0_vals_gt0_eq1 (hcv ▸ hvs0) hlhs_lt (by omega) hc
                              have hents : ∀ j < ua.toNat, (cnfOfClauses F_cur).EntailsClause
                                  (cnfClause [(tmpd[j]?.getD 0#32).toNat]) :=
                                fun j hj => ev_entails_of_eval fun α hα => by
                                  have h1 := cg_entails_eval_true
                                    ((hcv ▸ hvs0).true_sound lhs.toNat hlhs_lt hv1) hα
                                  have h2 := hev_d α hα; rw [h1] at h2
                                  exact List.all_eq_true.mp h2.symm j (List.mem_range.mpr hj)
                              clear hc
                              refine wp_loop_inv (ts := [.bool, i32])
                                (fun (_, k, ()) mk => ∃ hk vs_k, k.toNat ≤ ua.toNat ∧
                                  vs_k.tmp_lits = tmpd ∧
                                  EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0
                                    scr_in h0 hk vs0 vs_k ∧
                                  EvHeap hk hp vs_k R mk)
                                (fun (_, k, ()) _ => ua.toNat - k.toNat)
                                (fun _ hJk => by
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact ⟨hi0, vsi0.set .tmp_lits tmpd, Nat.zero_le _,
                                        ArrVals.get_set_self vsi0 .tmp_lits tmpd, hokd, hm_p⟩)
                                (fun _ ⟨ch_k, k, ⟨⟩⟩ mk ⟨hk_hdr, vs_k, hk_le, htmp_k, hokk, hmk⟩
                                  ihk => by
                                  dsimp only [Blocks.get]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hk_lt : k.toNat < ua.toNat := by simpa using hc
                                        have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                        have htk_eq : vs_k.tmp_lits[k.toNat]'(by
                                            rw [htmp_k]; omega) = tmpd[k.toNat]?.getD 0#32 := by
                                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                          simp only [htmp_k]
                                        have hlt_k : (vs_k.tmp_lits[k.toNat]'(by
                                            rw [htmp_k]; omega)).toNat < 2 * h0.cur_vars.toNat := by
                                          rw [htk_eq]; exact htmpd_lt k.toNat hk_lt
                                        have hent_k : (cnfOfClauses F_cur).EntailsClause
                                            (cnfClause [(vs_k.tmp_lits[k.toNat]'(by
                                              rw [htmp_k]; omega)).toNat]) := by
                                          rw [htk_eq]; exact hents k.toNat hk_lt
                                        have hm_k_tl := ev_carve_single_heap (a := .tmp_lits)
                                          (by decide) hmk
                                        clear hmk
                                        change (Eq (hk_hdr.At hp) ⋆ array (t := i32) hk_hdr.tmp_lits
                                          vs_k.tmp_lits ⋆ (ArrSet hk_hdr (congEvalGateArrs.filter
                                            (· ≠ .tmp_lits)) vs_k ⋆ R)) mk at hm_k_tl
                                        have htk_hdr : hk_hdr.tmp_lits = hi0.tmp_lits :=
                                          congrArg FullHdrCfg.tmp_lits
                                            (hok0.1.hdr.cfg.symm.trans hokk.1.hdr.cfg)
                                        change hk_hdr.tmp_lits = hi0.tmp_lits at htk_hdr
                                        rw [htk_hdr] at hm_k_tl
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rw [← htk_hdr] at hm_k_tl
                                            have hm_k' := ev_pack_single_heap (a := .tmp_lits)
                                              (by decide) (by simpa only [arrAtom] using hm_k_tl)
                                            clear hm_k_tl
                                            refine ev_unit_wp Γ hUnit hokk hlt_k hent_k hm_k' hQ2 ?_
                                            rintro ch_u hu vs_u mu _ htmpu hoku hmu
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => rw [hk1]; omega
                                              · ftactic => exact ⟨hu, vs_u, by rw [hk1]; omega,
                                                  htmpu.trans htmp_k, hoku, hmu⟩
                                    · ftactic =>
                                        exact ⟨hk_hdr, vs_k, hokk,
                                          (fun h => False.elim (Bool.noConfusion h)), hmk⟩)
                          · ftactic =>
                              have hm_p := ev_pack_single_heap (a := .values) (by decide) (by
                                rw [show vsi0.values = (vsi0.set .tmp_lits tmpd).get .values from
                                  (ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vsi0
                                    (by decide) tmpd).symm] at hm_vl
                                exact hm_vl)
                              clear hm_vl
                              have htmp_self : (vsi0.set .tmp_lits tmpd).tmp_lits = tmpd :=
                                ArrVals.get_set_self vsi0 .tmp_lits tmpd
                              exact ⟨hi0, vsi0.set .tmp_lits tmpd, hokd,
                                fun _ => ⟨hlhs_lt, by omega, by omega, hua_ge2,
                                  by rw [htmp_self]; exact htmpd_lt,
                                  Or.inl rfl, fun _ => by rw [htmp_self]; exact hev_d,
                                  fun h => absurd (hgtype.symm.trans h) (by decide),
                                  fun h => absurd (hgtype.symm.trans h) (by decide),
                                  Or.inl hgtype⟩, hm_p⟩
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
          rename_i hc_si
          have hsi_lt : si.toNat < na.toNat := by simpa using hc_si
          have hsi_tl : si.toNat < tmpd.length := by omega
          have hsi_ts : si.toNat < tmps.length := by omega
          let cur := tmps[si.toNat]'hsi_ts
          have hcur_tl : tmpd[si.toNat]'hsi_tl = cur := by
            have h1 := (htail_d si.toNat (Nat.le_refl _) hsi_lt).trans
              (List.getElem?_eq_getElem hsi_ts)
            rw [List.getElem?_eq_getElem hsi_tl] at h1; exact Option.some.inj h1
          have hc_xor : cur = lhs0 ^^^ 1#32 := by
            simpa only [hcur_tl, show (1 : BitVec 32) = 1#32 from rfl] using hc
          have hcl_lhs : litNeg lhs0.toNat ∈ (tmps.take na.toNat).map BitVec.toNat := by
            have hx := congrArg BitVec.toNat hc_xor
            rw [← cg_bv32_xor1_eq_litNeg, ← hx]
            exact List.mem_map_of_mem (ev_mem_take_of_lt hsi_lt (by omega))
          exact ⟨tmpd, htl_d, by omega, hsub_tmps, fun _ => Or.inl hcl_lhs,
            (fun h => False.elim (Bool.noConfusion h)), hm_pack_back tmpd hm_tl⟩
      · ftactic =>
          rename_i hc_si
          have hsi_lt : si.toNat < na.toNat := by simpa using hc_si
          have hsi_tl : si.toNat < tmpd.length := by omega
          have hsi_ts : si.toNat < tmps.length := by omega
          let cur := tmps[si.toNat]'hsi_ts
          have hcur_tl : tmpd[si.toNat]'hsi_tl = cur := by
            have h1 := (htail_d si.toNat (Nat.le_refl _) hsi_lt).trans
              (List.getElem?_eq_getElem hsi_ts)
            rw [List.getElem?_eq_getElem hsi_tl] at h1; exact Option.some.inj h1
          have hsi1 : (si + 1).toNat = si.toNat + 1 := by bv_omega
          have hua1 : (ua + 1).toNat = ua.toNat + 1 := by bv_omega
          refine wp_join_group (ts := [.bool, i32])
            (fun (_, ua', ()) md' => ∃ t' : List (BitVec 32),
              t'.length = hi0.max_vars.toNat ∧ ua'.toNat ≤ (si + 1).toNat ∧
              (si + 1).toNat ≤ na.toNat ∧ (0 < (si + 1).toNat → 0 < ua'.toNat) ∧
              (∀ j, (si + 1).toNat ≤ j → j < na.toNat → t'[j]? = tmps[j]?) ∧
              (∀ j < ua'.toNat, ∃ k < na.toNat, t'[j]? = tmps[k]?) ∧
              (∀ j < (si + 1).toNat, ∃ q < ua'.toNat,
                t'[q]?.getD 0#32 = tmps[j]?.getD 0#32) ∧
              EvHeap hi0 hp (vsi0.set .tmp_lits t') R md')
            (fun _ ⟨_, ua', ⟨⟩⟩ md' h => by
              obtain ⟨t', htl', hua', hrest⟩ := h
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hLd (na.toNat - (si + 1).toNat) (ua', si + 1, ()) md'
                    (by rw [hsi1]; omega) ⟨rfl, t', htl', hua', hrest⟩) ?_
          intro Jua hJua
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hua0 : ua.toNat = 0 := by rw [hc]; rfl
                have hsi0 : si.toNat = 0 :=
                  Nat.eq_zero_of_not_pos fun h => by have := hua_pos_if h; omega
                have h0_d : 0 < tmpd.length := by omega
                obtain ⟨ht0, hs0, hc0⟩ := t0_dedup_set0_inv hsi0 hna_pos h0_d hsi_ts htail_d
                rename_i pk' hpk_eq m_new hm_new
                rw [hpk_eq, hcur_tl] at hm_new
                exact ⟨tmpd.set 0 cur, by simp [htl_d],
                  by rw [hsi1, hsi0]; decide, by rw [hsi1, hsi0]; omega, fun _ => by decide,
                  (fun j hj1 hj2 => ht0 j (by rw [hsi1, hsi0] at hj1; exact hj1) hj2),
                  (fun j hj => hs0 j (by simpa using hj)),
                  (fun j hj => hc0 j (by rw [hsi1, hsi0] at hj; exact hj)),
                  hm_pack_back (tmpd.set 0 cur) (by framecalc using hm_new)⟩
            · ftactic =>
                rename_i hc_ua
                have hua_pos : 0 < ua.toNat := by
                  rcases Nat.eq_zero_or_pos ua.toNat with hz | hp'
                  · exact absurd (BitVec.eq_of_toNat_eq hz) hc_ua
                  · exact hp'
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
                have hua_pos : 0 < ua.toNat := by
                  rcases Nat.eq_zero_or_pos ua.toNat with hz | hp'
                  · exact absurd (BitVec.eq_of_toNat_eq hz) hc_ua
                  · exact hp'
                have hum1_d : ua.toNat - 1 < tmpd.length := by omega
                have hcx : cur = tmpd[ua.toNat - 1]'hum1_d ^^^ 1#32 := by
                  simpa [cur, hcur_tl, show (1 : BitVec 32) = 1#32 from rfl] using hc
                have hcl := t0_dedup_clash (by omega) (by omega) hua_pos hsi_lt rfl
                  hsub_tmps hcx
                exact ⟨tmpd, htl_d, by omega, hsub_tmps, fun _ => Or.inr hcl,
                  (fun h => False.elim (Bool.noConfusion h)), hm_pack_back tmpd hm_tl⟩
            · ftactic =>
                rename_i hc_ua _ _ pk' hpk_eq m_new hm_new
                have hua_pos : 0 < ua.toNat := by
                  rcases Nat.eq_zero_or_pos ua.toNat with hz | hp'
                  · exact absurd (BitVec.eq_of_toNat_eq hz) hc_ua
                  · exact hp'
                obtain ⟨ht', hs', hc'⟩ := t0_dedup_set_inv hua_le hsi_lt (by omega)
                  hsi_ts htail_d hsub_tmps hcov_d
                rw [hpk_eq, hcur_tl] at hm_new
                exact ⟨tmpd.set ua.toNat cur,
                  by simp [htl_d], by rw [hsi1, hua1]; omega,
                  by rw [hsi1]; omega, fun _ => by rw [hua1]; omega,
                  (fun j hj1 hj2 => ht' j (by rw [hsi1] at hj1; omega) hj2),
                  (fun j hj => hs' j (by rw [hua1] at hj; omega)),
                  (fun j hj => by
                    rw [hua1]; exact hc' j (by rw [hsi1] at hj; omega)),
                  hm_pack_back (tmpd.set ua.toNat cur) (by framecalc using hm_new)⟩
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
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lhs0 : BitVec 32}
    {J37 : Cont [i32, i32, i32, i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 0#32)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hscr_ge : g_n + 2 + arity.toNat ≤ scr0.length)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlhs_eqv : LitEquiv (cnfOfClauses F_cur) lhs0.toNat lhs.toNat)
    (hand0 : AndGateDef (cnfOfClauses F_cur) lhs0.toNat
      (((scr0.drop (g_n + 2)).take arity.toNat).map BitVec.toNat))
    (htmp_i : ∀ k < arity.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) (scr0[g_n + 2 + k]?.getD 0#32).toNat
        (vsi0.tmp_lits[k]?.getD 0#32).toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ37 : ∀ iw har' nh' ch' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs vs'.tmp_lits) →
      EvHeap h' hp vs' R m' → J37 (lhs, iw, gtype, har', nh', ch', ()) m') :
    wp Γ Q X (evTag0Expr hp ctrl64 hi0.tmp_lits hi0.values next_ep arity gtype lhs lhs0 J37)
      m0 := by
  subst hctrl
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have har_vsi : arity.toNat ≤ hi0.max_vars.toNat := by
    have := hcv ▸ har_cv; omega
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  let rhs : List Nat := ((scr0.drop (g_n + 2)).take arity.toNat).map BitVec.toNat
  let raw := vsi0.tmp_lits.take arity.toNat
  have hraw_len : raw.length = arity.toNat := by simp only [raw, List.length_take]; omega
  obtain ⟨hraw_of_rhs, hrhs_of_raw⟩ :=
    t0_raw_of_rhs (tmpi := vsi0.tmp_lits) (by omega) hscr_ge fun k hk => by
      have h := (htmp_i k hk).2; simpa only [List.getElem?_take_of_lt hk] using h
  have hraw_lt : ∀ k < arity.toNat, (raw[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
    fun k hk => by have h := (htmp_i k hk).1; simpa only [raw, List.getElem?_take_of_lt hk] using h
  let P_t0 := T0Out maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0 scr_in h0 vs0 hp
    gtype lhs R
  unfold evTag0Expr
  refine wp_loop_break_group (brkTs := [i32, .bool, i32]) (lpTs := [i32, i32])
    (fun (il, hf, na, ()) ml => ∃ tmpl : List (BitVec 32), tmpl.length = hi0.max_vars.toNat ∧
      na.toNat ≤ arity.toNat ∧
      (hf = true → ∃ k < arity.toNat, vsi0.values[(raw[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
      (hf = false → il.toNat = arity.toNat ∧
        (∀ j < na.toNat, ∃ k < arity.toNat, tmpl[j]? = raw[k]?) ∧
        (∀ k < arity.toNat, vsi0.values[(raw[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
          ∃ j < na.toNat, tmpl[j]? = raw[k]?)) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpl) R ml)
    (fun rem (il, na, ()) ml => rem = arity.toNat - il.toNat ∧ ∃ tmpl : List (BitVec 32),
      tmpl.length = hi0.max_vars.toNat ∧ na.toNat ≤ il.toNat ∧ il.toNat ≤ arity.toNat ∧
      (∀ j, il.toNat ≤ j → j < arity.toNat → tmpl[j]? = raw[j]?) ∧
      (∀ j < na.toNat, ∃ k < arity.toNat, tmpl[j]? = raw[k]?) ∧
      (∀ k < il.toNat, vsi0.values[(raw[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
        ∃ j < na.toNat, tmpl[j]? = raw[k]?) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits tmpl) R ml) ?_ ?_ ?_
  · rintro _ ⟨il, hf, na, ⟨⟩⟩ ml ⟨tmpl, htl_l, hna_le, hhf_l, hnohf_l, hml⟩
    have hokl := evCoreOk_tmp hok0 htl_l
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj ⟨hj, vsj, hk, hg, hm⟩ => by
          sym => fsteps_nogrp; ftactic => exact hJ37 il har' nh' ch' hj vsj mj hk hg hm) ?_
        intro Jt0 hJt0
        sym =>
          fsteps_nogrp
          · ftactic =>
              obtain ⟨k, hk, hff⟩ := hhf_l hc
              obtain ⟨x, hx_mem, hx_eqv⟩ := hrhs_of_raw k hk
              have hun := t0_andFold_has_false (hcv ▸ hvs0) hand0 hlhs_eqv
                ⟨x, hx_mem, (raw[k]?.getD 0#32).toNat, hraw_lt k hk, hx_eqv, hff⟩
              refine ev_unit_wp Γ hUnit hokl (ev_bv32_xor1_lt_cv hlhs_lt)
                (by change (cnfOfClauses F_cur).EntailsClause (cnfClause [(lhs ^^^ 1#32).toNat])
                    rw [cg_bv32_xor1_eq_litNeg]; exact hun) hml hQ2
                fun ch' h' vs' m' _ _ hok' hm' => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h', vs', hok', (fun h => False.elim (Bool.noConfusion h)), hm'⟩
          · ftactic =>
              obtain ⟨_, hsub_l, hnohf'⟩ := hnohf_l hc
              refine wp_join_group P_t0 (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj h => by
                sym => fsteps_nogrp; ftactic => exact hJt0 (har', nh', ch', ()) mj h) ?_
              intro Jt0b hJt0b
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hna0 : na.toNat = 0 := by rw [hc]; rfl
                    have hun := t0_andFold_all_true (hcv ▸ hvs0) hand0 hlhs_eqv fun x hx => by
                      obtain ⟨k, hk, heqv⟩ := hraw_of_rhs x hx
                      refine ⟨(raw[k]?.getD 0#32).toNat, hraw_lt k hk, heqv, ?_⟩
                      rcases hnohf' k hk with h1 | ⟨j, hj, _⟩
                      · exact h1
                      · omega
                    refine ev_unit_wp Γ hUnit hokl hlhs_lt hun hml hQ2
                      fun ch' h' vs' m' _ _ hok' hm' => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨h', vs', hok', (fun h => False.elim (Bool.noConfusion h)), hm'⟩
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
                      refine ⟨(raw[k]?.getD 0#32).toNat, hraw_lt k hk, heqv, ?_⟩
                      rcases hnohf' k hk with h1 | ⟨j, hj, hget⟩
                      · exact Or.inl h1
                      · exact Or.inr ⟨j, hj, by rw [hget]⟩
                    refine wp_join_group (ts := [])
                      (fun () ms => ∃ tmps : List (BitVec 32), tmps.length = hi0.max_vars.toNat ∧
                        (∀ j < na.toNat, ∃ k < arity.toNat, tmps[j]? = raw[k]?) ∧
                        (∀ x ∈ rhs, ∃ r < 2 * h0.cur_vars.toNat,
                          LitEquiv (cnfOfClauses F_cur) x r ∧
                          (vsi0.values[r]?.getD 0#8 = 1#8 ∨
                            ∃ j < na.toNat, (tmps[j]?.getD 0#32).toNat = r)) ∧
                        EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R ms) ?_ ?_
                    · rintro _ ⟨⟩ ms ⟨tmps, htl_s, hsub_s, hfwd_s, hms⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          change wp Γ Q X (evTag0DedupAst hp ctrl64 hi0.tmp_lits hi0.values next_ep
                            arity lhs lhs0 na _) ms
                          exact ev_tag0_dedup_wp Γ hUnit hEquiv hEnq hg_ht rfl hgtype har_cv
                            har_max hlhs_lt hlhs_eqv hand0 hrhs_of_raw hraw_lt hok0 hna_pos hna_le
                            htl_s hsub_s hfwd_s hms hQ2 hJt0b
                    · intro _ hJsort
                      sym =>
                        fsteps_nogrp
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
                              ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := tmps)
                                (by
                                dsimp only [R_sort] at hms
                                change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                                  ((vsi0.set .tmp_lits tmps).get .tmp_lits) ⋆
                                  (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                                    vsi0 ⋆ R)) ms
                                rw [show (vsi0.set .tmp_lits tmps).get .tmp_lits = tmps from
                                  ArrVals.get_set_self vsi0 .tmp_lits tmps]
                                have h_eq : ArrSet hi0
                                    (congEvalGateArrs.filter (· ≠ .tmp_lits))
                                    (vsi0.set .tmp_lits tmpl) =
                                    ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 :=
                                  ArrSet.congr_vals fun a ha =>
                                    ArrVals.get_set_ne (a := .tmp_lits) (b := a) vsi0
                                      (by simpa using (List.mem_filter.mp ha).2) tmpl
                                rw [← h_eq]
                                framecalc using hms)
                            obtain ⟨hsub_s, hfwd_s⟩ := t0_post_sort (htl_s.trans htl_l) htl_l
                              hna_le (Nat.le_trans (hcv_nat ▸ har_cv) hcv_le) hperm_s hsub_l
                              hfwd_l
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨tmps, htl_s.trans htl_l, hsub_s, hfwd_s, hm_p⟩
                        · ftactic => exact ⟨tmpl, htl_l, hsub_l, hfwd_l, hml⟩
  · rintro Bl Ll rem ⟨il, na, ⟨⟩⟩ ml hBl hLl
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
          have hil_lt : il.toNat < arity.toNat := by simpa using hc
          have hil_tl : il.toNat < tmpl.length := by omega
          have hil_raw : il.toNat < raw.length := by omega
          have hr_tl : tmpl[il.toNat]'hil_tl = raw[il.toNat]'hil_raw := by
            have h1 := (htail_l il.toNat (Nat.le_refl _) hil_lt).trans
              (List.getElem?_eq_getElem hil_raw)
            rw [List.getElem?_eq_getElem hil_tl] at h1; exact Option.some.inj h1
          have hr_lt : (raw[il.toNat]'hil_raw).toNat < 2 * h0.cur_vars.toNat := by
            simpa [List.getElem?_eq_getElem hil_raw] using hraw_lt il.toNat hil_lt
          have hr_vals' : (raw[il.toNat]'hil_raw).toNat < vsi0.values.length := by omega
          have hrv_dom := (hcv ▸ hvs0).domain (raw[il.toNat]'hil_raw).toNat hr_lt
          have hil1 : (il + 1).toNat = il.toNat + 1 := by bv_omega
          have hna1 : (na + 1).toNat = na.toNat + 1 := by bv_omega
          have hil1_32 : (il + 1#32).toNat = il.toNat + 1 := hil1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hff := t0_vals_ff_of_slt0 hil_raw hr_vals' hrv_dom
                  (by simpa [hr_tl] using hc)
                exact ⟨tmpl, htl_l, by omega, fun _ => ⟨il.toNat, hil_lt, hff⟩,
                  (fun h => False.elim (Bool.noConfusion h)), hpack_l tmpl hm_tv⟩
            · ftactic =>
                have hnslt :
                    ((vsi0.values[(raw[il.toNat]'hil_raw).toNat]'hr_vals').signExtend 32).slt
                      0#32 = false := by simpa [hr_tl] using hc
                refine wp_join_group (ts := [i32])
                  (fun (na', ()) ml' => ∃ t' : List (BitVec 32), t'.length = hi0.max_vars.toNat ∧
                    na'.toNat ≤ (il + 1#32).toNat ∧ (il + 1#32).toNat ≤ arity.toNat ∧
                    (∀ j, (il + 1#32).toNat ≤ j → j < arity.toNat → t'[j]? = raw[j]?) ∧
                    (∀ j < na'.toNat, ∃ k < arity.toNat, t'[j]? = raw[k]?) ∧
                    (∀ k < (il + 1#32).toNat, vsi0.values[(raw[k]?.getD 0#32).toNat]?.getD 0#8 =
                      1#8 ∨ ∃ j < na'.toNat, t'[j]? = raw[k]?) ∧
                    EvHeap hi0 hp (vsi0.set .tmp_lits t') R ml')
                  (fun _ ⟨na', ⟨⟩⟩ ml' h => by
                    obtain ⟨t', htl', hna', hil', hrest⟩ := h
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hLl (arity.toNat - (il + 1).toNat) (il + 1, na', ())
                          ml' (by rw [hil1]; omega) ⟨rfl, t', htl', hna', hil', hrest⟩) ?_
                intro Jna hJna
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      obtain ⟨ht', hs', hn'⟩ := t0_pass1_set_inv hna_le hil_lt (by omega) hil_raw
                        htail_l hsub_l hnohf_l
                      rename_i pk' hpk_eq m_new hm_new
                      rw [hpk_eq, hr_tl] at hm_new
                      exact ⟨tmpl.set na.toNat (raw[il.toNat]'hil_raw),
                        by simp [htl_l], by rw [hil1_32, hna1]; omega,
                        by rw [hil1_32]; omega,
                        (fun j hj1 hj2 => ht' j (by rw [hil1_32] at hj1; omega) hj2),
                        (fun j hj => hs' j (by rw [hna1] at hj; omega)),
                        (fun k hk => by
                          rw [hna1]; exact hn' k (by rw [hil1_32] at hk; omega)),
                        hpack_l _ (by framecalc using hm_new)⟩
                  · ftactic =>
                      have h1_val := t0_vals_1_of_nslt0_ne0 hil_raw hr_vals' hrv_dom hnslt
                        (by simpa [hr_tl] using hc)
                      exact ⟨tmpl, htl_l, by rw [hil1_32]; omega, by rw [hil1_32]; omega,
                        (fun j hj1 hj2 => htail_l j (by rw [hil1_32] at hj1; omega) hj2),
                        hsub_l,
                        fun k hk => by
                          rw [hil1_32] at hk; by_cases hki : k = il.toNat
                          · subst hki; exact Or.inl h1_val
                          · exact hnohf_l k (by omega), hpack_l tmpl hm_tv⟩
      · ftactic =>
          have hil_eq : il.toNat = arity.toNat := by omega
          exact ⟨tmpl, htl_l, by omega, (fun h => False.elim (Bool.noConfusion h)),
            fun _ => ⟨hil_eq, hsub_l, hil_eq ▸ hnohf_l⟩, hpack_l tmpl hm_tv⟩
  · intro _ _ _ hLp
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hLp arity.toNat (0#32, 0#32, ()) m0 ⟨rfl, vsi0.tmp_lits, htmpl0, Nat.zero_le _,
          Nat.zero_le _, fun j _ hj => by simp only [raw, List.getElem?_take_of_lt hj],
          fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
          (by rw [show vsi0.set .tmp_lits vsi0.tmp_lits = vsi0 from
                ArrVals.ext fun a => by cases a <;> rfl]
              exact hm0)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
