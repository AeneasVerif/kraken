/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_assign_unit` (`Proofs.Clause.kissat_assign_unit`)

Certifies `Src.Clause.kissat_assign_unit` against both:
- `kissat_assign_unit_wp_framed` (frame- and witness-parameterized over arbitrary `ArrSet h
  assignUnitArrs vs ⋆ F hp h`), reused by `Proof.Clause.Shim`, and
- canonical small-footprint `Spec.Clause.assignUnitSpec` (`14` arrays).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Src.Clause

private theorem assignUnitArrs_lens_after_bt {h h1 : FullHdr} {vs vs1 : ArrVals}
    (hmv : h1.max_vars = h.max_vars)
    (hlen : ArrLensOk h assignUnitArrs vs)
    (hbt : BacktrackPostOk h h1 vs vs1) :
    ArrLensOk h1 assignUnitArrs vs1 := by
  intro a ha
  by_cases hb : a ∈ backtrackArrs
  · exact hbt.arr_lens a hb
  · have hna : a ∉ backtrackArrs := hb
    have hlen_eq : expectedArrLen h1 a = expectedArrLen h a := by
      cases a <;> first | (simp [expectedArrLen, hmv]; done) | exact absurd ha (by decide)
    simpa only [ArrLensOk, hbt.unowned_eq a hna, hlen_eq] using hlen a ha

private theorem assignUnitArrs_unowned_bt {h h1 : FullHdr} {vs vs1 : ArrVals}
    (hbt : BacktrackPostOk h h1 vs vs1) :
    ∀ a, a ∉ assignUnitArrs → vs1 a = vs a := fun a ha =>
  hbt.unowned_eq a (fun hb => ha (by revert hb; cases a <;> decide))

private theorem assignUnitArrs_lens_assignLvl {h1 : FullHdr} {vs1 : ArrVals}
    (hlen : ArrLensOk h1 assignUnitArrs vs1)
    {lit : BitVec 32} {flags' qprev' qnext' heap' pos' : List (BitVec 32)}
    {phases' : List (BitVec 8)}
    {unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64}
    (hfl : flags'.length = h1.max_vars.toNat)
    (hph : phases'.length = h1.max_vars.toNat)
    (hqp : qprev'.length = h1.max_vars.toNat)
    (hqn : qnext'.length = h1.max_vars.toNat)
    (hhp : heap'.length = h1.max_vars.toNat)
    (hps : pos'.length = h1.max_vars.toNat) :
    ArrLensOk (assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl') assignUnitArrs
      { vs1 with
        values := (vs1.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags', level := vs1.level.set (lit.toNat / 2) 0#32
        reason := vs1.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
        trail := vs1.trail.set h1.trail_end.toNat lit
        trail_pos := vs1.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h1.trail_end.toNat)
        phases := phases', q_prev := qprev', q_next := qnext', heap := heap', pos := pos' } := by
  intro a ha
  have hlen_a : (vs1 a).length =
      expectedArrLen (assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl') a := by
    simpa only [ArrLensOk,
      show expectedArrLen (assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl') a =
      expectedArrLen h1 a from by cases a <;> rfl] using hlen a ha
  cases a with
  | values => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | flags => exact hfl
  | level => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | reason => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | trail => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | trail_pos => simpa only [ArrVals.get, ArrayFieldTag.elemTy, Val, List.length_set] using hlen_a
  | phases => exact hph
  | q_prev => exact hqp
  | q_next => exact hqn
  | heap => exact hhp
  | pos => exact hps
  | frame_trail | phases_target | phases_best | q_stamp | score =>
    exact hlen_a
  | _ => exact absurd ha (by decide)

private theorem assignUnitHdr_self (h : FullHdr) :
    assignUnitHdr h h.trail_end h.propagated h.cur_level h.unassigned h.unflushed
      h.inconsistent h.target_assigned h.best_assigned h.heap_len h.q_search_idx
      h.q_search_stamp h.q_first h.q_last = h := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem assignUnitHdr_set_inc (h : FullHdr) (inc' : BitVec 64) :
    assignUnitHdr h h.trail_end h.propagated h.cur_level h.unassigned h.unflushed
      inc' h.target_assigned h.best_assigned h.heap_len h.q_search_idx
      h.q_search_stamp h.q_first h.q_last = h.set_inconsistent inc' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem assignUnitHdr_bt (h : FullHdr)
    (te' prop' cl' unass' ta' ba' hl' qsi' qss' : BitVec 64) :
    assignUnitHdr h te' prop' cl' unass' h.unflushed h.inconsistent ta' ba' hl' qsi' qss'
      h.q_first h.q_last =
      backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem assignUnitHdr_bt_set_inc (h : FullHdr)
    (te' prop' cl' unass' ta' ba' hl' qsi' qss' inc' : BitVec 64) :
    assignUnitHdr h te' prop' cl' unass' h.unflushed inc' ta' ba' hl' qsi' qss'
      h.q_first h.q_last =
      (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss').set_inconsistent inc' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem assignUnitHdr_assignLvl (h : FullHdr)
    (unass2 unfl2 qsi2 qss2 qf2 ql2 hl2 : BitVec 64) :
    assignUnitHdr h (h.trail_end + 1#64) h.propagated h.cur_level unass2 unfl2
      h.inconsistent h.target_assigned h.best_assigned hl2 qsi2 qss2 qf2 ql2 =
      assignLvlHdr h unass2 unfl2 qsi2 qss2 qf2 ql2 hl2 := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem assignUnitHdr_bt_assignLvl (h : FullHdr)
    (te' prop' cl' unass' ta' ba' hl' qsi' qss'
      unass2 unfl2 qsi2 qss2 qf2 ql2 hl2 : BitVec 64) :
    assignUnitHdr h (te' + 1#64) prop' cl' unass2 unfl2 h.inconsistent ta' ba' hl2 qsi2 qss2
      qf2 ql2 =
      assignLvlHdr (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss')
        unass2 unfl2 qsi2 qss2 qf2 ql2 hl2 := by
  rcases h with ⟨⟨⟩⟩; rfl

/-- Post-backtrack invariant after optional `kissat_backtrack(h, 0)`. -/
@[expose] public def AssignUnitBtState
    (W_bt : FullHdr → ArrVals → Prop) (h : FullHdr) (vs : ArrVals)
    (h1 : FullHdr) (vs1 : ArrVals) : Prop :=
  h.CfgEq h1 ∧ h1.max_vars = h.max_vars ∧ h1.cur_vars = h.cur_vars ∧
  h1.cur_level = 0#64 ∧ h1.trail_end.toNat ≤ h1.cur_vars.toNat ∧
  h1.propagated.toNat ≤ h1.trail_end.toNat ∧
  ArrLensOk h1 assignUnitArrs vs1 ∧ W_bt h1 vs1 ∧
  (∀ a, a ∉ assignUnitArrs → vs1 a = vs a) ∧
  (h.cur_level = 0#64 → h1 = h ∧ vs1 = vs) ∧
  (h.cur_level ≠ 0#64 → ∃ te' prop' cl' unass' ta' ba' hl' qsi' qss',
    h1 = backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss' ∧
    BacktrackPostOk h h1 vs vs1)

/-- Framed WP theorem for `kissat_assign_unit` parameterized by arbitrary `F` and `W_bt`
(`W_bt h1 vs1` includes `ClauseTrailOk F0 F_cur h1 vs1`). -/
public theorem kissat_assign_unit_wp_framed (Γ : Env) (F0 : CNF Nat) (F_cur : List (List Nat))
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W_bt : FullHdr → ArrVals → Prop)
    (hW_bt_tr : ∀ h1 vs1, W_bt h1 vs1 → ClauseTrailOk F0 F_cur h1 vs1)
    (hBt : Γ.Has "kissat_backtrack"
      (backtrackSpecWith assignUnitArrs F W_bt (fun _ _ => W_bt)))
    (W_ass : FullHdr → Prop := fun _ => True)
    (hW_ass : ∀ h1 vs1, W_bt h1 vs1 → W_ass h1)
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith assignUnitArrs F W_ass))
    {hp : BitVec 64} {lit : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [Ty.bool]} {X : XPost}
    (hok : AssignUnitOk F0 F_cur h vs)
    (hW0 : W_bt h vs)
    (hent : lit.toNat < 2 * h.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆ F hp h ⋆ R) m)
    (hOob : ∀ h1 vs1 m1, AssignUnitBtState W_bt h vs h1 vs1 →
      2 * h1.cur_vars.toNat ≤ lit.toNat →
      (Eq (h1.At hp) ⋆ ArrSet h1 assignUnitArrs vs1 ⋆ F hp h1 ⋆ R) m1 → Q (false, ()) m1)
    (hTrue : ∀ h1 vs1 m1, AssignUnitBtState W_bt h vs h1 vs1 →
      lit.toNat < 2 * h1.cur_vars.toNat → vs1.values[lit.toNat]?.getD 0#8 = 1#8 →
      (Eq (h1.At hp) ⋆ ArrSet h1 assignUnitArrs vs1 ⋆ F hp h1 ⋆ R) m1 → Q (true, ()) m1)
    (hFalse : ∀ h1 vs1 m1', AssignUnitBtState W_bt h vs h1 vs1 →
      lit.toNat < 2 * h1.cur_vars.toNat → vs1.values[lit.toNat]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).Unsat →
      (Eq ((h1.set_inconsistent 1#64).At hp) ⋆
        ArrSet (h1.set_inconsistent 1#64) assignUnitArrs vs1 ⋆
        F hp (h1.set_inconsistent 1#64) ⋆ R) m1' →
      Q (false, ()) m1')
    (hAssQ : ∀ h1 vs1 flags' qprev' qnext' heap' pos' phases'
        unass' unfl' qsi' qss' qf' ql' hl' m2,
      AssignUnitBtState W_bt h vs h1 vs1 →
      lit.toNat < 2 * h1.cur_vars.toNat → vs1.values[lit.toNat]?.getD 0#8 = 0#8 →
      flags'.length = h1.max_vars.toNat → phases'.length = h1.max_vars.toNat →
      qprev'.length = h1.max_vars.toNat → qnext'.length = h1.max_vars.toNat →
      heap'.length = h1.max_vars.toNat → pos'.length = h1.max_vars.toNat →
      (Eq ((assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl').At hp) ⋆
        ArrSet (assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl') assignUnitArrs
          { vs1 with
            values := (vs1.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', level := vs1.level.set (lit.toNat / 2) 0#32
            reason := vs1.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
            trail := vs1.trail.set h1.trail_end.toNat lit
            trail_pos := vs1.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h1.trail_end.toNat)
            phases := phases', q_prev := qprev', q_next := qnext',
            heap := heap', pos := pos' } ⋆
        F hp (assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl') ⋆ R) m2 →
      Q (true, ()) m2) :
    Func.wp Γ kissat_assign_unit_body (hp, lit, ()) m Q X := by
  have hm_bd : h.max_vars.toNat < 2 ^ 29 := by
    have := hok.max_vars_lt; unfold dimacsBound at this; omega
  dsimp only [FullHdr.At] at hm
  unfold Func.wp kissat_assign_unit_body
  refine wp_join_group
    (fun _ m1 => ∃ h1 vs1, AssignUnitBtState W_bt h vs h1 vs1 ∧
      (Eq (h1.At hp) ⋆ ArrSet h1 assignUnitArrs vs1 ⋆ F hp h1 ⋆ R) m1) ?_ ?_
  · rintro J ⟨⟨⟩⟩ m1 ⟨h1, vs1, hst, hm1⟩
    rw [Blocks.get_here]
    have htr1 := hW_bt_tr h1 vs1 hst.2.2.2.2.2.2.2.1
    have hval_len : vs1.values.length = 2 * h1.max_vars.toNat :=
      hst.2.2.2.2.2.2.1 .values (by decide)
    have hmv1_lt : h1.max_vars.toNat < 2 * dimacsBound := by
      rw [hst.2.1]; exact hok.max_vars_lt
    have hcv1_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := by
      rw [hst.2.2.1, hst.2.1]; exact hok.cur_vars_le
    have hmv1_29 : h1.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv1_lt; omega
    rw [ArrSet.carve (h := h1) (as := assignUnitArrs) (vs := vs1) [.values]
      (by decide) assignUnitArrs_nodup (by decide)] at hm1
    dsimp only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrAtom] at hm1
    simp only [sep_emp, sep_assoc] at hm1
    have hpack : ∀ (m' : Mem 64) (h' : FullHdr), h1.CfgEq h' →
        (Eq (h'.toBytes.At hp) ⋆
          (array (t := i8) h1.values vs1.values ⋆
            (ArrSet h1 (assignUnitArrs.filter (· ∉ [.values])) vs1 ⋆ (F hp h1 ⋆ R)))) m' →
        (Eq (h'.At hp) ⋆ ArrSet h' assignUnitArrs vs1 ⋆ F hp h' ⋆ R) m' := by
      intro m' h' hcfg' hm'
      rw [ArrSet.carve (h := h') (as := assignUnitArrs) (vs := vs1) [.values]
        (by decide) assignUnitArrs_nodup (by decide)]
      rw [← ArrSet.congr_hdr hcfg', ← ArrSet.congr_hdr hcfg', ← hF hp h1 h' hcfg']
      simpa only [FullHdr.At, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using hm'
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hOob h1 vs1 m1 hst (by grind) (hpack m1 h1 rfl hm1)
      · ftactic =>
          have hlt_cv : lit.toNat < 2 * h1.cur_vars.toNat := by grind
          have hdom := htr1.vals_domain lit.toNat hlt_cv
          exact hTrue h1 vs1 m1 hst hlt_cv (by grind) (hpack m1 h1 rfl hm1)
      · ftactic =>
          have hlt_cv : lit.toNat < 2 * h1.cur_vars.toNat := by grind
          have hdom := htr1.vals_domain lit.toNat hlt_cv
          have hff : vs1.values[lit.toNat]?.getD 0#8 = 0xFF#8 := by grind
          have huns : (cnfOfClauses F_cur).Unsat :=
            clauseTrailOk_unit_conflict_unsat htr1 hst.2.2.2.1 hlt_cv hff
              (hent (hst.2.2.1 ▸ hlt_cv))
          rename_i m1' hm1'
          exact hFalse h1 vs1 m1' hst hlt_cv hff huns
            (hpack m1' (h1.set_inconsistent 1#64) rfl hm1')
      · ftactic =>
          have hlt_cv : lit.toNat < 2 * h1.cur_vars.toNat := by grind
          have hdom := htr1.vals_domain lit.toNat hlt_cv
          have hz : vs1.values[lit.toNat]?.getD 0#8 = 0#8 := by grind
          have hte_lt : h1.trail_end.toNat < h1.cur_vars.toNat :=
            clauseTrailOk_trail_end_lt_of_unassigned htr1 hlt_cv hz
          refine wp_call_of_spec _ _ ?_
          dsimp only [LeanQbe.T.vals, Arg.val]
          apply hAssign
          refine ⟨h1, vs1, R, hmv1_lt, hcv1_le, hte_lt, hlt_cv, hz, rfl, hst.2.2.2.2.2.2.1,
            hW_ass h1 vs1 hst.2.2.2.2.2.2.2.1, hpack m1 h1 rfl hm1, ?_⟩
          intro flags' qprev' qnext' heap' pos' phases' unass' unfl' qsi' qss' qf' ql' hl' m2
            hfl hph hqp hqn hhp hps hm2
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hAssQ h1 vs1 flags' qprev' qnext' heap' pos' phases'
                unass' unfl' qsi' qss' qf' ql' hl' m2 hst hlt_cv hz hfl hph hqp hqn hhp hps hm2
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne : h.cur_level ≠ 0#64 := by grind
          refine wp_call_of_spec _ _ ?_
          dsimp only [LeanQbe.T.vals, Arg.val]
          apply hBt
          refine ⟨h, vs, R, hok.max_vars_lt, hok.cur_vars_le, hok.trail_end_le, hok.propagated_le,
            hok.cur_level_lt, hne, hok.arr_lens, hW0, rfl,
            by simpa only [FullHdr.At] using hm, ?_⟩
          intro te' prop' cl' unass' ta' ba' hl' qsi' qss' vs1 m1 hbt hW1 hm1
          let h1 := backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss'
          have hlen1 := assignUnitArrs_lens_after_bt (h := h) (h1 := h1) rfl hok.arr_lens hbt
          have hun1 := assignUnitArrs_unowned_bt hbt
          have hst : AssignUnitBtState W_bt h vs h1 vs1 :=
            ⟨rfl, rfl, rfl, hbt.cur_level_zero, Nat.le_trans hbt.trail_end_le hok.trail_end_le,
              hbt.propagated_le, hlen1, hW1, hun1, fun h0 => absurd h0 hne,
              fun _ => ⟨te', prop', cl', unass', ta', ba', hl', qsi', qss', rfl, hbt⟩⟩
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨h1, vs1, hst, by simpa only [FullHdr.At] using hm1⟩
      · ftactic =>
          have h0 : h.cur_level = 0#64 := by grind
          exact ⟨h, vs, ⟨rfl, rfl, rfl, h0, hok.trail_end_le, hok.propagated_le,
            hok.arr_lens, hW0, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
            fun hne => absurd h0 hne⟩, hm⟩

/-- Canonical soundness proof for `kissat_assign_unit` against `Spec.Clause.assignUnitSpec`. -/
public theorem kissat_assign_unit_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hAss : Γ.Has "kissat_assign_at_level" assignAtLevelSpec) :
    ∀ a m Q X, assignUnitSpec a m Q X → Func.wp Γ kissat_assign_unit_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hok, hent, hm, hQ⟩
  have hBt' : Γ.Has "kissat_backtrack"
      (backtrackSpecWith assignUnitArrs clauseEmpFrame (ClauseTrailOk F0 F_cur)
        (fun _ _ h1 vs1 => ClauseTrailOk F0 F_cur h1 vs1)) :=
    hBt.of_le (backtrackSpecWith_of_spec assignUnitArrs_nodup (by decide))
  have hAss' : Γ.Has "kissat_assign_at_level"
      (assignAtLevelSpecWith assignUnitArrs clauseEmpFrame) :=
    hAss.of_le (assignAtLevelSpecWith_of_spec assignUnitArrs_nodup (by decide))
  refine kissat_assign_unit_wp_framed Γ F0 F_cur clauseEmpFrame (fun _ _ _ _ => rfl)
    (ClauseTrailOk F0 F_cur) (fun _ _ => id) hBt' (fun _ => True) (fun _ _ _ => trivial)
    hAss' hok hok.trail_ok hent
    (by simp only [clauseEmpFrame, sep_emp, sep_assoc] at hm ⊢; exact hm)
    ?_ ?_ ?_ ?_
  · intro h1 vs1 m1 hst hoob hm1
    have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 assignUnitArrs vs1 ⋆ R) m1 := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm1
    have hok1 : AssignUnitOk F0 F_cur h1 vs1 :=
      ⟨hst.2.1 ▸ hok.max_vars_lt, hst.2.1 ▸ hst.2.2.1 ▸ hok.cur_vars_le,
        hst.2.2.2.2.1, hst.2.2.2.2.2.1, by rw [hst.2.2.2.1]; decide,
        hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1⟩
    have hpost : AssignUnitPost F0 F_cur h h1 vs vs1 lit false :=
      ⟨hok1, hst.2.2.2.1, hst.2.2.2.2.2.2.2.2.1,
        fun hlt _ => absurd hlt (by rw [← hst.2.2.1]; omega),
        fun _ => Or.inl (by rw [← hst.2.2.1]; exact hoob)⟩
    by_cases h0 : h.cur_level = 0#64
    · obtain ⟨rfl, rfl⟩ := hst.2.2.2.2.2.2.2.2.2.1 h0
      rw [← assignUnitHdr_self h1] at hm1' hpost
      exact hQ false _ _ _ _ _ _ _ _ _ _ _ _ _ vs1 m1 hpost hm1'
    · obtain ⟨te', prop', cl', unass', ta', ba', hl', qsi', qss', rfl, _⟩ :=
        hst.2.2.2.2.2.2.2.2.2.2 h0
      rw [← assignUnitHdr_bt h te' prop' cl' unass' ta' ba' hl' qsi' qss'] at hm1' hpost
      exact hQ false _ _ _ _ _ _ _ _ _ _ _ _ _ vs1 m1 hpost hm1'
  · intro h1 vs1 m1 hst _ _ hm1
    have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 assignUnitArrs vs1 ⋆ R) m1 := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm1
    have hok1 : AssignUnitOk F0 F_cur h1 vs1 :=
      ⟨hst.2.1 ▸ hok.max_vars_lt, hst.2.1 ▸ hst.2.2.1 ▸ hok.cur_vars_le,
        hst.2.2.2.2.1, hst.2.2.2.2.2.1, by rw [hst.2.2.2.1]; decide,
        hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1⟩
    have hpost : AssignUnitPost F0 F_cur h h1 vs vs1 lit true :=
      ⟨hok1, hst.2.2.2.1, hst.2.2.2.2.2.2.2.2.1,
        (fun _ hc => nomatch hc), (fun hc => nomatch hc)⟩
    by_cases h0 : h.cur_level = 0#64
    · obtain ⟨rfl, rfl⟩ := hst.2.2.2.2.2.2.2.2.2.1 h0
      rw [← assignUnitHdr_self h1] at hm1' hpost
      exact hQ true _ _ _ _ _ _ _ _ _ _ _ _ _ vs1 m1 hpost hm1'
    · obtain ⟨te', prop', cl', unass', ta', ba', hl', qsi', qss', rfl, _⟩ :=
        hst.2.2.2.2.2.2.2.2.2.2 h0
      rw [← assignUnitHdr_bt h te' prop' cl' unass' ta' ba' hl' qsi' qss'] at hm1' hpost
      exact hQ true _ _ _ _ _ _ _ _ _ _ _ _ _ vs1 m1 hpost hm1'
  · intro h1 vs1 m1' hst hlt _ huns hm1'
    have hm1'' : (Eq ((h1.set_inconsistent 1#64).At hp) ⋆
        ArrSet (h1.set_inconsistent 1#64) assignUnitArrs vs1 ⋆ R) m1' := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm1'
    have htr1 := hst.2.2.2.2.2.2.2.1
    have htr_inc : ClauseTrailOk F0 F_cur (h1.set_inconsistent 1#64) vs1 :=
      clauseTrailOk_set_inconsistent htr1 huns
    have hlen_i : ArrLensOk (h1.set_inconsistent 1#64) assignUnitArrs vs1 := by
      intro a ha
      simpa only [ArrLensOk, expectedArrLen, FullHdr.set_inconsistent] using
        hst.2.2.2.2.2.2.1 a ha
    have hok_i : AssignUnitOk F0 F_cur (h1.set_inconsistent 1#64) vs1 :=
      ⟨hst.2.1 ▸ hok.max_vars_lt, hst.2.1 ▸ hst.2.2.1 ▸ hok.cur_vars_le,
        hst.2.2.2.2.1, hst.2.2.2.2.2.1,
        (by rw [show (h1.set_inconsistent 1#64).cur_level = 0#64 from hst.2.2.2.1]; decide),
        hlen_i, htr_inc⟩
    have hf0_uns : F0.Unsat := htr1.ext_sound.2 huns
    have hpost : AssignUnitPost F0 F_cur h (h1.set_inconsistent 1#64) vs vs1 lit false :=
      ⟨hok_i, hst.2.2.2.1, hst.2.2.2.2.2.2.2.2.1,
        (fun _ _ => ⟨hf0_uns, by change (1#64 : BitVec 64) ≠ 0#64; decide⟩),
        (fun _ => Or.inr ⟨hf0_uns, by change (1#64 : BitVec 64) ≠ 0#64; decide⟩)⟩
    by_cases h0 : h.cur_level = 0#64
    · obtain ⟨rfl, rfl⟩ := hst.2.2.2.2.2.2.2.2.2.1 h0
      rw [← assignUnitHdr_set_inc h1 1#64] at hm1'' hpost
      exact hQ false _ _ _ _ _ _ _ _ _ _ _ _ _ vs1 m1' hpost hm1''
    · obtain ⟨te', prop', cl', unass', ta', ba', hl', qsi', qss', rfl, _⟩ :=
        hst.2.2.2.2.2.2.2.2.2.2 h0
      rw [← assignUnitHdr_bt_set_inc h te' prop' cl' unass' ta' ba' hl' qsi' qss' 1#64] at hm1''
      rw [← assignUnitHdr_bt_set_inc h te' prop' cl' unass' ta' ba' hl' qsi' qss' 1#64] at hpost
      exact hQ false _ _ _ _ _ _ _ _ _ _ _ _ _ vs1 m1' hpost hm1''
  · intro h1 vs1 flags' qprev' qnext' heap' pos' phases'
      unass' unfl' qsi' qss' qf' ql' hl' m2 hst hlt hz hfl hph hqp hqn hhp hps hm2
    have hm2' : (Eq ((assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl').At hp) ⋆
        ArrSet (assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl') assignUnitArrs
          { vs1 with
            values := (vs1.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', level := vs1.level.set (lit.toNat / 2) 0#32
            reason := vs1.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
            trail := vs1.trail.set h1.trail_end.toNat lit
            trail_pos := vs1.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h1.trail_end.toNat)
            phases := phases', q_prev := qprev', q_next := qnext',
            heap := heap', pos := pos' } ⋆ R) m2 := by
      simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm2
    let h2 := assignLvlHdr h1 unass' unfl' qsi' qss' qf' ql' hl'
    let vs2 : ArrVals :=
      { vs1 with
        values := (vs1.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags', level := vs1.level.set (lit.toNat / 2) 0#32
        reason := vs1.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
        trail := vs1.trail.set h1.trail_end.toNat lit
        trail_pos := vs1.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h1.trail_end.toNat)
        phases := phases', q_prev := qprev', q_next := qnext',
        heap := heap', pos := pos' }
    have htr1 := hst.2.2.2.2.2.2.2.1
    have hte_lt : h1.trail_end.toNat < h1.cur_vars.toNat :=
      clauseTrailOk_trail_end_lt_of_unassigned htr1 hlt hz
    have hmv1_lt : h1.max_vars.toNat < 2 * dimacsBound := hst.2.1 ▸ hok.max_vars_lt
    have hcv1_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat :=
      hst.2.1 ▸ hst.2.2.1 ▸ hok.cur_vars_le
    have hmv1_29 : h1.max_vars.toNat < 2 ^ 29 := by unfold dimacsBound at hmv1_lt; omega
    have hte2 : h2.trail_end.toNat = h1.trail_end.toNat + 1 := by
      change (h1.trail_end + 1#64).toNat = h1.trail_end.toNat + 1; grind
    have htr2 : ClauseTrailOk F0 F_cur h2 vs2 := by
      have htr2_0 :=
        clauseTrailOk_assignLvl0 htr1 hmv1_lt hcv1_le hst.2.2.2.1
          (hst.2.2.2.2.2.2.1 .values (by decide)) (hst.2.2.2.2.2.2.1 .level (by decide))
          (hst.2.2.2.2.2.2.1 .reason (by decide)) (hst.2.2.2.2.2.2.1 .trail (by decide))
          (hst.2.2.2.2.2.2.1 .trail_pos (by decide)) hlt hz (hent (hst.2.2.1 ▸ hlt))
          h2 rfl rfl rfl hst.2.2.2.1 hte2 flags' phases'
      rcases htr2_0 with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
        f17, f18⟩
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18⟩
    have hlen2 : ArrLensOk h2 assignUnitArrs vs2 :=
      assignUnitArrs_lens_assignLvl hst.2.2.2.2.2.2.1 hfl hph hqp hqn hhp hps
    have hok2 : AssignUnitOk F0 F_cur h2 vs2 :=
      ⟨hmv1_lt, hcv1_le, by change h2.trail_end.toNat ≤ h1.cur_vars.toNat; omega,
        by change h1.propagated.toNat ≤ h2.trail_end.toNat; have := hst.2.2.2.2.2.1; omega,
        (by change h1.cur_level.toNat < 2 ^ 64; rw [hst.2.2.2.1]; decide),
        hlen2, htr2⟩
    have hun2 : ∀ a, a ∉ assignUnitArrs → vs2 a = vs a := fun a ha => by
      have heq1 := hst.2.2.2.2.2.2.2.2.1 a ha
      rw [← heq1]
      dsimp only [vs2, ArrVals.get]
      cases a <;> first | rfl | exact absurd (by decide) ha
    have hpost : AssignUnitPost F0 F_cur h h2 vs vs2 lit true :=
      ⟨hok2, hst.2.2.2.1, hun2, (fun _ hc => nomatch hc), (fun hc => nomatch hc)⟩
    have hm2'' : (Eq (h2.At hp) ⋆ ArrSet h2 assignUnitArrs vs2 ⋆ R) m2 := hm2'
    by_cases h0 : h.cur_level = 0#64
    · obtain ⟨rfl, rfl⟩ := hst.2.2.2.2.2.2.2.2.2.1 h0
      have hh2 : assignUnitHdr h1 (h1.trail_end + 1#64) h1.propagated h1.cur_level unass' unfl'
          h1.inconsistent h1.target_assigned h1.best_assigned hl' qsi' qss' qf' ql' = h2 :=
        assignUnitHdr_assignLvl h1 unass' unfl' qsi' qss' qf' ql' hl'
      rw [← hh2] at hm2'' hpost
      exact hQ true _ _ _ _ _ _ _ _ _ _ _ _ _ vs2 m2 hpost hm2''
    · obtain ⟨te', prop', cl', unass1, ta', ba', hl1, qsi1, qss1, rfl, _⟩ :=
        hst.2.2.2.2.2.2.2.2.2.2 h0
      have hh2 : assignUnitHdr h (te' + 1#64) prop' cl' unass' unfl' h.inconsistent
          ta' ba' hl' qsi' qss' qf' ql' = h2 :=
        assignUnitHdr_bt_assignLvl h te' prop' cl' unass1 ta' ba' hl1 qsi1 qss1
          unass' unfl' qsi' qss' qf' ql' hl'
      rw [← hh2] at hm2'' hpost
      exact hQ true _ _ _ _ _ _ _ _ _ _ _ _ _ vs2 m2 hpost hm2''

end LeanQbe.T.Examples.Kissat.Proofs.Clause
