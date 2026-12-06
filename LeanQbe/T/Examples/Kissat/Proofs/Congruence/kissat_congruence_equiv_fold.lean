/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_mark_trail
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_equiv_fold`
(`Proofs.Congruence.kissat_congruence_equiv_fold`)

Certifies `Src.Congruence.kissat_congruence_equiv_fold` against canonical
`Spec.Congruence.congEquivFoldSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem ef_carve_repr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEquivFoldArrs vs =
      (array (t := i32) h.repr vs.repr ⋆
        ArrSet h (congEquivFoldArrs.filter (· ∉ [.repr])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congEquivFoldArrs) (vs := vs) [.repr]
    (by decide) congEquivFoldArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

private theorem ef_carve_values (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEquivFoldArrs vs =
      (array (t := i8) h.values vs.values ⋆
        ArrSet h (congEquivFoldArrs.filter (· ∉ [.values])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congEquivFoldArrs) (vs := vs) [.values]
    (by decide) congEquivFoldArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

private theorem ef_carve_tarjan (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEquivFoldArrs vs =
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        ArrSet h (congEquivFoldArrs.filter (· ∉ [.tarjan_mark])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congEquivFoldArrs) (vs := vs) [.tarjan_mark]
    (by decide) congEquivFoldArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

private theorem ef_carve_assignUnit (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEquivFoldArrs vs =
      (ArrSet h assignUnitArrs vs ⋆
        ArrSet h (congEquivFoldArrs.filter (· ∉ assignUnitArrs)) vs) :=
  ArrSet.carve assignUnitArrs assignUnitArrs_sub_equivFold congEquivFoldArrs_nodup (by decide)

private theorem ef_carve_unitFold (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEquivFoldArrs vs =
      (ArrSet h congUnitFoldArrs vs ⋆
        ArrSet h (congEquivFoldArrs.filter (· ∉ congUnitFoldArrs)) vs) :=
  ArrSet.carve congUnitFoldArrs congUnitFoldArrs_sub_equivFold congEquivFoldArrs_nodup (by decide)

private theorem ef_carve_merge (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEquivFoldArrs vs =
      (ArrSet h congMergeArrs vs ⋆
        ArrSet h (congEquivFoldArrs.filter (· ∉ congMergeArrs)) vs) :=
  ArrSet.carve congMergeArrs congMergeArrs_sub_equivFold congEquivFoldArrs_nodup (by decide)

private theorem ef_carve_markTrail (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEquivFoldArrs vs =
      (ArrSet h congMarkTrailArrs vs ⋆
        ArrSet h (congEquivFoldArrs.filter (· ∉ congMarkTrailArrs)) vs) :=
  ArrSet.carve congMarkTrailArrs
    (fun a ha => congUnitFoldArrs_sub_equivFold (congMarkTrailArrs_sub_unitFold ha))
    congEquivFoldArrs_nodup (by decide)

private theorem ef_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = litNeg x.toNat := by
  simp [litNeg]

private theorem ef_nat_xor1_eq (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hmod : (n + 1) % 2 = 1 := by omega
      simp [h0, hmod, Nat.testBit_zero]
    · have hmod : (n - 1) % 2 = 0 := by omega
      simp [h1, hmod, Nat.testBit_zero]
  | succ k =>
    have h1k : Nat.testBit 1 (k + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [h1k, Bool.xor_false]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hdiv : (n + 1) / 2 = n / 2 := by omega
      simp [h0, Nat.testBit_succ, hdiv]
    · have hdiv : (n - 1) / 2 = n / 2 := by omega
      simp [h1, Nat.testBit_succ, hdiv]

private theorem ef_litNeg_invol (x : Nat) : litNeg (litNeg x) = x := by
  simp [litNeg, Nat.xor_assoc]

private theorem ef_litEquiv_neg {f : CNF Nat} {a b : Nat} (h : LitEquiv f a b) :
    LitEquiv f (litNeg a) (litNeg b) :=
  ⟨by rw [ef_litNeg_invol]; exact h.2, by rw [ef_litNeg_invol]; exact h.1⟩

private theorem ef_entails_of_litEquiv {F_cur : List (List Nat)} {a b : Nat}
    (heqv : LitEquiv (cnfOfClauses F_cur) a b)
    (ha : (cnfOfClauses F_cur).EntailsClause (cnfClause [a])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [b]) :=
  Clause.entails_unit_of_fals heqv.1 (by
    rw [show litNeg a ^^^ 1 = a by simp [litNeg, Nat.xor_assoc]]
    exact ha)

private theorem ef_witness_to_merge {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    ClauseTrailOk F0 F_cur h vs ∧
    ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk :=
  ⟨Forward.coreWitnessInv_to_clauseTrailOk hw, hw.watches⟩

private theorem ef_mark_var_step (Γ : Env) (Q : Post [i64]) (X : XPost)
    (hp : BitVec 64) (v ep : BitVec 32) (cur_vars tmk_ptr : BitVec 64)
    {h : FullHdr} {vs_base vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hcv : cur_vars = h.cur_vars)
    (htp : tmk_ptr = h.tarjan_mark) (hle : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvs : ∀ a, a ≠ .tarjan_mark → vs a = vs_base a)
    (htl : vs.tarjan_mark.length = 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs ⋆ R) m)
    {J_next : Cont []}
    (hJn : ∀ m', (∃ tmk', tmk'.length = 2 * h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs (vs_base.set .tarjan_mark tmk') ⋆ R) m') →
      J_next PUnit.unit m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, PUnit.unit) }
        fun p_1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
            args := (Arg.var p_1.fst, Arg.var cur_vars, PUnit.unit) }
          fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, PUnit.unit) }
              fun p_3 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_3.fst, Arg.imm 4#64, PUnit.unit) }
                fun p_4 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmk_ptr, Arg.var p_4.fst, PUnit.unit) }
                  fun p_5 =>
                  Expr.store (Arg.var (t := i32) ep) (Arg.var p_5.fst)
                    (Expr.jump J_next PUnit.unit))
            (Expr.jump J_next PUnit.unit)) m := by
  subst htp hcv
  unfold dimacsBound at hmx
  rw [ef_carve_tarjan] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc : v.toNat % 2 ^ 64 < h.cur_vars.toNat := by assumption
        have hv_lt : v.toNat < h.cur_vars.toNat := by
          have hv64 : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (by decide)
          rwa [Nat.mod_eq_of_lt hv64] at hc
        have hv_len : v.toNat < vs.tarjan_mark.length := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m' tmk' _ htmk'_len hm'
            refine ⟨tmk', htmk'_len.trans htl, ?_⟩
            have hrest : ArrSet h (congEquivFoldArrs.filter (· ∉ [.tarjan_mark]))
                (vs_base.set .tarjan_mark tmk') =
                ArrSet h (congEquivFoldArrs.filter (· ∉ [.tarjan_mark])) vs :=
              ArrSet.congr_vals fun c hc => by
                have hne : c ≠ .tarjan_mark := fun hEq => by rw [hEq] at hc; simp at hc
                rw [ArrVals.get_set_ne vs_base hne tmk', ← hvs c hne]
            rw [ef_carve_tarjan, hrest,
              show (vs_base.set .tarjan_mark tmk').tarjan_mark = tmk' from rfl]
            framecalc
    · ftactic =>
        refine ⟨vs.tarjan_mark, htl, ?_⟩
        have hset : ArrSet h congEquivFoldArrs (vs_base.set .tarjan_mark vs.tarjan_mark) =
            ArrSet h congEquivFoldArrs vs :=
          ArrSet.congr_vals fun c _ => by
            by_cases hc : c = .tarjan_mark
            · subst hc; rfl
            · rw [ArrVals.get_set_ne vs_base hc vs.tarjan_mark, ← hvs c hc]
        rw [hset, ef_carve_tarjan]; framecalc

private theorem ef_mark_tail_step (Γ : Env)
    (hMark : Γ.Has "kissat_congruence_mark_trail" congMarkTrailSpec)
    (Q : Post [i64]) (X : XPost) (hp prev_te : BitVec 64) (ep : BitVec 32)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hst : CongCoreState F0 F_cur congEquivFoldArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs ⋆ R) m)
    (hQ_ret : ∀ vs' m', CongCoreState F0 F_cur congEquivFoldArrs h0 h vs0 vs' →
      (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs' ⋆ R) m' → Q (2#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) (bs := []) "kissat_congruence_mark_trail"
        (Arg.var hp, Arg.var prev_te, Arg.var ep, PUnit.unit)
        fun _ => Expr.ret (Arg.imm 2#64, PUnit.unit)) m := by
  have hm_mt : (Eq (h.At hp) ⋆ ArrSet h congMarkTrailArrs vs ⋆
      (ArrSet h (congEquivFoldArrs.filter (· ∉ congMarkTrailArrs)) vs ⋆ R)) m := by
    rw [ef_carve_markTrail] at hm; framecalc
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hMark
  refine ⟨F_cur, h, vs, _, hst.core.bounds.max_vars_lt, hst.core.bounds.cur_vars_le,
    hst.core.bounds.trail_end_le,
    fun a ha => hst.arr_lens a (congUnitFoldArrs_sub_equivFold (congMarkTrailArrs_sub_unitFold ha)),
    hst.repr_inv, hm_mt, ?_⟩
  intro repr' tmk' m' _ hlen_mt hrepr_mt hm'
  let vs' := (vs.set .repr repr').set .tarjan_mark tmk'
  have hst' := cg_coreState_of_markTrail hst hlen_mt hrepr_mt
  have hm_pack : (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs' ⋆ R) m' := by
    have hrest : ArrSet h (congEquivFoldArrs.filter (· ∉ congMarkTrailArrs)) vs' =
        ArrSet h (congEquivFoldArrs.filter (· ∉ congMarkTrailArrs)) vs :=
      ArrSet.congr_vals fun c hc => by
        have hf := (List.mem_filter.mp hc).2
        simp only [decide_eq_true_eq] at hf
        have hnr : c ≠ .repr := fun he => hf (he ▸ (by decide))
        have hnt : c ≠ .tarjan_mark := fun he => hf (he ▸ (by decide))
        dsimp only [vs']
        rw [ArrVals.get_set_ne _ hnt tmk', ArrVals.get_set_ne _ hnr repr']
    have hmt_eq : ArrSet h congMarkTrailArrs vs' =
        ArrSet h congMarkTrailArrs ((vs.set .repr repr').set .tarjan_mark tmk') := rfl
    rw [ef_carve_markTrail, hrest, hmt_eq]
    framecalc
  sym =>
    fsteps_nogrp
    ftactic => exact hQ_ret vs' m' hst' hm_pack

private theorem ef_unit_assign_step (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hMark : Γ.Has "kissat_congruence_mark_trail" congMarkTrailSpec)
    (Q : Post [i64]) (X : XPost) (hp prev_te : BitVec 64) (ep u : BitVec 32)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hst : CongCoreState F0 F_cur congEquivFoldArrs h0 h vs0 vs)
    (hu_lt : u.toNat < 2 * h.cur_vars.toNat)
    (hu_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs ⋆ R) m)
    {J_out : Cont [.bool]}
    (hJout : ∀ b h' vs' m', CongCoreState F0 F_cur congEquivFoldArrs h0 h' vs0 vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' congEquivFoldArrs vs' ⋆ R) m' → J_out (b, PUnit.unit) m')
    (hQ_unsat : ∀ h' vs' m', CongCoreState F0 F_cur congEquivFoldArrs h0 h' vs0 vs' →
      h'.inconsistent ≠ 0#64 ∧ F0.Unsat →
      (Eq (h'.At hp) ⋆ ArrSet h' congEquivFoldArrs vs' ⋆ R) m' → Q (2#64, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons
          (fun (p : Tup Val [.bool]) => Expr.jump J_out (Arg.var p.fst, PUnit.unit)) Blocks.nil)
        fun Js =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var u, PUnit.unit) }
          fun p_2 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h.values, Arg.var p_2.fst, PUnit.unit) }
            fun p_3 =>
            Expr.load i8 (Arg.var p_3.fst) fun ld =>
              Expr.let_
                { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0#32, PUnit.unit) }
                fun p_4 =>
                Expr.let_
                  { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, PUnit.unit) }
                  fun p_5 =>
                  Expr.let_
                    { sig := [i8], code := OpCode.sext 8 32,
                      args := (Arg.var p_4.fst, PUnit.unit) }
                    fun p_6 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.sle i32 Ty.bool,
                        args := (Arg.var p_5.fst, Arg.var p_6.fst, PUnit.unit) }
                      fun p_7 =>
                      Expr.jnz (Arg.var p_7.fst)
                        (Expr.group
                          (fun _ => Blocks.cons
                            (fun (_ : Tup Val []) =>
                              Expr.call (as := [i64, i64, i32]) (bs := [])
                                "kissat_congruence_mark_trail"
                                (Arg.var hp, Arg.var prev_te, Arg.var ep, PUnit.unit)
                                fun _ => Expr.ret (Arg.imm 2#64, PUnit.unit))
                            Blocks.nil)
                          fun Js_1 =>
                          Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
                            (Arg.var hp, Arg.var u, PUnit.unit) fun p =>
                            Expr.jnz (Arg.var p.fst)
                              (Expr.call (as := [i64, i32, i32]) (bs := [i64])
                                "kissat_congruence_unit_fold"
                                (Arg.var hp, Arg.imm 4294967295#32, Arg.imm 0#32, PUnit.unit)
                                fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                                    args := (Arg.var p.fst, Arg.imm 2#64, PUnit.unit) }
                                  fun p =>
                                  Expr.jnz (Arg.var p.fst) (Expr.jump Js_1.fst PUnit.unit)
                                    (Expr.jump Js.fst (Arg.imm true, PUnit.unit)))
                              (Expr.jump Js_1.fst PUnit.unit))
                        (Expr.jump Js.fst (Arg.imm false, PUnit.unit))) m := by
  let OutPost : Tup Val [.bool] → Mem 64 → Prop := fun (b, _) m' =>
    ∃ h' vs', CongCoreState F0 F_cur congEquivFoldArrs h0 h' vs0 vs' ∧
      (Eq (h'.At hp) ⋆ ArrSet h' congEquivFoldArrs vs' ⋆ R) m'
  refine wp_join_group OutPost ?_ ?_
  · rintro J_l ⟨b, ⟨⟩⟩ m_l ⟨hl, vsl, hstl, hml⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hJout b hl vsl m_l hstl hml
  · intro J_l hJl
    have hmx_bd := hst.core.bounds.max_vars_lt
    unfold dimacsBound at hmx_bd
    have hcv_le := hst.core.bounds.cur_vars_le
    have hv_len : vs.values.length = 2 * h.max_vars.toNat := hst.arr_lens .values (by decide)
    have hu_vlen : u.toNat < vs.values.length := by omega
    rw [ef_carve_values] at hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [← ef_carve_values] at hm
          let FailPost : Mem 64 → Prop := fun m' =>
            ∃ h' vs', CongCoreState F0 F_cur congEquivFoldArrs h0 h' vs0 vs' ∧
              (h'.inconsistent ≠ 0#64 ∧ F0.Unsat) ∧
              (Eq (h'.At hp) ⋆ ArrSet h' congEquivFoldArrs vs' ⋆ R) m'
          refine wp_join0 FailPost ?_ ?_
          · rintro J_f m_f ⟨hf, vsf, hstf, hunsf, hmf⟩
            rw [Blocks.get_here]
            exact ef_mark_tail_step Γ hMark Q X hp prev_te ep hstf hmf
              (fun vs' m' hst' hm' => hQ_unsat hf vs' m' hst' hunsf hm')
          · intro J_f hJf
            have hm_au : (Eq (h.At hp) ⋆ ArrSet h assignUnitArrs vs ⋆
                (ArrSet h (congEquivFoldArrs.filter (· ∉ assignUnitArrs)) vs ⋆ R)) m := by
              rw [ef_carve_assignUnit] at hm
              framecalc
            refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAddUnit
            refine ⟨F0, F_cur, h, vs, _,
              cg_assignUnitOk_of_core hst.core.bounds
                (fun a ha => hst.arr_lens a (assignUnitArrs_sub_equivFold ha)) hst.core.witness,
              fun _ => hu_ent, hm_au, ?_⟩
            intro ok te1 prop1 cl1 unass1 unfl1 inc1 ta1 ba1 hl1 qsi1 qss1 qf1 ql1
              vs1 m1 h1 hpost1 hm1
            clear hm hm_au
            have hst1 := cg_coreState_of_assignUnit hst hpost1
            have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 congEquivFoldArrs vs1 ⋆ R) m1 := by
              have hrest : ArrSet h (congEquivFoldArrs.filter (· ∉ assignUnitArrs)) vs =
                  ArrSet h1 (congEquivFoldArrs.filter (· ∉ assignUnitArrs)) vs1 := by
                rw [ArrSet.congr_hdr (h := h) (h' := h1) rfl]
                exact ArrSet.congr_vals fun c hc => by
                  have hf := (List.mem_filter.mp hc).2
                  simp only [decide_eq_true_eq] at hf
                  exact (hpost1.unowned_eq c hf).symm
              rw [ef_carve_assignUnit, ← hrest]
              framecalc
            clear hm1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hm1_uf : (Eq (h1.At hp) ⋆ ArrSet h1 congUnitFoldArrs vs1 ⋆
                      (ArrSet h1 (congEquivFoldArrs.filter (· ∉ congUnitFoldArrs)) vs1 ⋆ R))
                      m1 := by
                    rw [ef_carve_unitFold] at hm1_pack
                    framecalc
                  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hUnit
                  refine ⟨F0, F_cur, h1, vs1, _,
                    fun a ha => hst1.arr_lens a (congUnitFoldArrs_sub_equivFold ha),
                    hst1.core, hst1.repr_inv, Or.inl rfl, hm1_uf, ?_⟩
                  intro r2 h2 vs2_uf m2 hcfg2 hlen2_uf hcore2_uf hcv2 hfu2 hal2 htl2 hmc2 hex2
                    hdel2 hd2 har2 hrepr2 _ hr2_2 hm2
                  clear hm1_pack hm1_uf
                  have hhdr2 : UnitHdrFrame h1 h2 :=
                    ⟨hcfg2, hcv2, hfu2, hal2, htl2, hmc2, hex2, hdel2, hd2⟩
                  let vs2 := cgOverlay congUnitFoldArrs vs2_uf vs1
                  have hst2 := cg_coreState_of_unitFold hst1 hhdr2 hlen2_uf hcore2_uf har2 hrepr2
                  have hm2_pack : (Eq (h2.At hp) ⋆ ArrSet h2 congEquivFoldArrs vs2 ⋆ R) m2 := by
                    have hrest : ArrSet h1 (congEquivFoldArrs.filter (· ∉ congUnitFoldArrs)) vs1 =
                        ArrSet h2 (congEquivFoldArrs.filter (· ∉ congUnitFoldArrs)) vs1 :=
                      ArrSet.congr_hdr hcfg2
                    rw [cgOverlay_arrSet congUnitFoldArrs_sub_equivFold
                      congEquivFoldArrs_nodup (by decide)]
                    rw [← hrest]
                    framecalc
                  clear hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨h2, vs2, hst2, hr2_2 (by assumption), hm2_pack⟩
                    · ftactic => exact ⟨h2, vs2, hst2, hm2_pack⟩
              · ftactic =>
                  have hfail := hpost1.on_false_lt hu_lt (by assumption)
                  exact ⟨h1, vs1, hst1, ⟨hfail.2, hfail.1⟩, hm1_pack⟩
      · ftactic =>
          rw [← ef_carve_values] at hm
          exact ⟨h, vs, hst, hm⟩

private theorem ef_val_entails_of_ne {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congEquivFoldArrs h0 h vs0 vs)
    {r_chk : BitVec 32} (hchk_lt : r_chk.toNat < 2 * h.cur_vars.toNat)
    (hchk_vlen : r_chk.toNat < vs.values.length)
    (hne : BitVec.signExtend 32 vs.values[r_chk.toNat] ≠ 0#32) :
    (vs.values[r_chk.toNat] = 1#8 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [r_chk.toNat])) ∨
    (vs.values[r_chk.toNat] = 0xFF#8 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [r_chk.toNat ^^^ 1])) := by
  have hv_ne : vs.values[r_chk.toNat] ≠ 0#8 := fun heq =>
    hne (by simp [heq])
  have hget : vs.values[r_chk.toNat]?.getD 0#8 = vs.values[r_chk.toNat] := by
    simp [List.getElem?_eq_getElem hchk_vlen]
  have hdom := hst.core.witness.vals_domain r_chk.toNat hchk_lt
  rw [hget] at hdom
  rcases hdom with h0 | h1 | hff
  · exact absurd h0 hv_ne
  · refine Or.inl ⟨h1, ?_⟩
    have h1' : vs.values[r_chk.toNat]?.getD 0#8 = 1#8 := by rw [hget]; exact h1
    have hle0 := hst.core.witness.vals_lvl_le r_chk.toNat hchk_lt h1'
    rw [hst.core.cur_level_zero] at hle0
    exact hst.core.witness.vals_level0_sound r_chk.toNat hchk_lt h1' (Nat.le_zero.mp hle0)
  · refine Or.inr ⟨hff, ?_⟩
    have hneg := (hst.core.witness.vals_neg_iff r_chk.toNat hchk_lt).mp (by rw [hget]; exact hff)
    have hxor_lt : r_chk.toNat ^^^ 1 < 2 * h.cur_vars.toNat := xor1_lt_two_mul hchk_lt
    have hle0 := hst.core.witness.vals_lvl_le (r_chk.toNat ^^^ 1) hxor_lt hneg
    rw [hst.core.cur_level_zero] at hle0
    exact hst.core.witness.vals_level0_sound (r_chk.toNat ^^^ 1) hxor_lt hneg (Nat.le_zero.mp hle0)

private theorem ef_implied_pos {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congEquivFoldArrs h0 h vs0 vs)
    {r_chk r_set : BitVec 32} (hchk_lt : r_chk.toNat < 2 * h.cur_vars.toNat)
    (hchk_vlen : r_chk.toNat < vs.values.length)
    (heqv : LitEquiv (cnfOfClauses F_cur) r_chk.toNat r_set.toNat)
    (hne : BitVec.signExtend 32 vs.values[r_chk.toNat] ≠ 0#32)
    (hsgt : BitVec.slt 0#32 (BitVec.signExtend 32 vs.values[r_chk.toNat]) = true) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [r_set.toNat]) := by
  rcases ef_val_entails_of_ne hst hchk_lt hchk_vlen hne with ⟨_, hent⟩ | ⟨hff, _⟩
  · exact ef_entails_of_litEquiv heqv hent
  · have hbad : ¬ BitVec.slt 0#32 (BitVec.signExtend 32 0xFF#8) := by decide
    rw [hff] at hsgt
    exact absurd hsgt hbad

private theorem ef_implied_neg {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : CongCoreState F0 F_cur congEquivFoldArrs h0 h vs0 vs)
    {r_chk r_set : BitVec 32} (hchk_lt : r_chk.toNat < 2 * h.cur_vars.toNat)
    (hset_lt : r_set.toNat < 2 * h.cur_vars.toNat)
    (hchk_vlen : r_chk.toNat < vs.values.length)
    (heqv : LitEquiv (cnfOfClauses F_cur) r_chk.toNat r_set.toNat)
    (hne : BitVec.signExtend 32 vs.values[r_chk.toNat] ≠ 0#32)
    (hnsgt : BitVec.slt 0#32 (BitVec.signExtend 32 vs.values[r_chk.toNat]) = false) :
    (r_set ^^^ 1#32).toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(r_set ^^^ 1#32).toNat]) := by
  have h1_lt : (r_set ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
    rw [ef_xor1_toNat, litNeg, ef_nat_xor1_eq]; split <;> omega
  rcases ef_val_entails_of_ne hst hchk_lt hchk_vlen hne with ⟨h1, _⟩ | ⟨_, hent1⟩
  · have hbad : BitVec.slt 0#32 (BitVec.signExtend 32 1#8) = true := by decide
    rw [h1, hbad] at hnsgt
    exact absurd hnsgt (by decide)
  · refine ⟨h1_lt, ?_⟩
    rw [ef_xor1_toNat]
    exact ef_entails_of_litEquiv (ef_litEquiv_neg heqv) hent1

/-- Canonical FrameCalc WP soundness proof for `kissat_congruence_equiv_fold`. -/
public theorem kissat_congruence_equiv_fold_wp (Γ : Env)
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hMerge : Γ.Has "kissat_congruence_merge" congMergeSpec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hAddUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hMark : Γ.Has "kissat_congruence_mark_trail" congMarkTrailSpec) :
    ∀ a m Q X, congEquivFoldSpec a m Q X →
      Func.wp Γ kissat_congruence_equiv_fold_body a m Q X := by
  rintro ⟨hp, a, b, ep, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h, vs, R, hlen, hdc, hrepr, ha_lt, hb_lt, heqv_ab, hm0, hQ⟩
  have hst0 := cg_coreState_init hlen hdc hrepr
  have hfinish : ∀ r h' vs' m', CongCoreState F0 F_cur congEquivFoldArrs h h' vs vs' →
      r = 0#64 ∨ r = 1#64 ∨ r = 2#64 → (r = 2#64 → h'.inconsistent ≠ 0#64 ∧ F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congEquivFoldArrs vs' ⋆ R) m' → Q (r, ()) m' := by
    intro r h' vs' m' hst' hr h2 hm'
    exact hQ r h' vs' m' hst'.hdr.cfg hst'.arr_lens hst'.core hst'.hdr.cur_vars hst'.hdr.fuel
      hst'.hdr.arena_len hst'.hdr.tmp_len hst'.hdr.min_clr_len hst'.hdr.extend_len
      hst'.hdr.delayed_len hst'.hdr.d_eq hst'.arena_refs hst'.repr_inv hr h2 hst'.glue_used23_eq hm'
  have hmx_bd := hdc.bounds.max_vars_lt
  unfold dimacsBound at hmx_bd
  have hcv_le := hdc.bounds.cur_vars_le
  unfold Func.wp kissat_congruence_equiv_fold_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
      have hr0_carve : (array (t := i32) h.repr vs.repr ⋆
          (Eq (h.At hp) ⋆ ArrSet h (congEquivFoldArrs.filter (· ∉ [.repr])) vs ⋆ R)) m0 := by
        rw [ef_carve_repr] at hm0; framecalc
      refine ⟨F_cur, 2 * h.cur_vars.toNat, vs.repr, _, hrepr, ha_lt, hr0_carve, ?_⟩
      rintro ra repr1 m1 hlen1 hinv1 _ hra_lt heqv_ra hm1
      let vs1 := vs.set .repr repr1
      have hlen1' : repr1.length = 2 * h.max_vars.toNat := hlen1.trans (hlen .repr (by decide))
      have hm1_pack : (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs1 ⋆ R) m1 := by
        have hrest : ArrSet h (congEquivFoldArrs.filter (· ∉ [.repr])) vs1 =
            ArrSet h (congEquivFoldArrs.filter (· ∉ [.repr])) vs :=
          ArrSet.congr_vals fun c hc => by
            have hne : c ≠ .repr := fun hEq => by rw [hEq] at hc; simp at hc
            exact ArrVals.get_set_ne vs hne repr1
        rw [ef_carve_repr, hrest]
        dsimp only [vs1, ArrVals.set]
        framecalc
      clear hm0 hr0_carve hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
          have hr1_carve : (array (t := i32) h.repr vs1.repr ⋆
              (Eq (h.At hp) ⋆ ArrSet h (congEquivFoldArrs.filter (· ∉ [.repr])) vs1 ⋆ R)) m1 := by
            rw [ef_carve_repr] at hm1_pack; framecalc
          refine ⟨F_cur, 2 * h.cur_vars.toNat, vs1.repr, _, hinv1, hb_lt, hr1_carve, ?_⟩
          rintro rb repr2 m2 hlen2 hinv2 _ hrb_lt heqv_rb hm2
          let vs2 := vs1.set .repr repr2
          have hlen2' : repr2.length = 2 * h.max_vars.toNat := hlen2.trans hlen1'
          have hst2 : CongCoreState F0 F_cur congEquivFoldArrs h h vs vs2 := by
            have hun2 : ∀ c, c ∉ [.repr] → vs2 c = vs c := fun c hc => by
              have hne : c ≠ .repr := fun hEq => hc (hEq ▸ (by simp))
              dsimp only [vs2, vs1]
              rw [ArrVals.get_set_ne _ hne repr2, ArrVals.get_set_ne _ hne repr1]
            have hlen2_all : ArrLensOk h congEquivFoldArrs vs2 := fun c hc => by
              by_cases hr : c = .repr
              · subst hr; exact hlen2'
              · rw [hun2 c (by simp [hr])]; exact hlen c hc
            have hcore2 := cg_congDenseCore_congr hdc rfl rfl rfl rfl rfl hdc.cur_level_zero rfl
              rfl hdc.witness.inconsistent_sound
              (hun2 .values (by decide)) (hun2 .level (by decide)) (hun2 .reason (by decide))
              (hun2 .trail (by decide)) (hun2 .trail_pos (by decide))
              (hun2 .frame_trail (by decide)) (hun2 .arena (by decide))
              (hun2 .watch_vec (by decide)) (hun2 .watch_stk (by decide))
            exact ⟨hlen2_all, hcore2, UnitHdrFrame.refl h,
              by rw [show vs2.arena = vs.arena from hun2 .arena (by decide)], hinv2,
              by rw [show vs2.glue_used = vs.glue_used from hun2 .glue_used (by decide)]⟩
          have hm2_pack : (Eq (h.At hp) ⋆ ArrSet h congEquivFoldArrs vs2 ⋆ R) m2 := by
            have hrest : ArrSet h (congEquivFoldArrs.filter (· ∉ [.repr])) vs2 =
                ArrSet h (congEquivFoldArrs.filter (· ∉ [.repr])) vs1 :=
              ArrSet.congr_vals fun c hc => by
                have hne : c ≠ .repr := fun hEq => by rw [hEq] at hc; simp at hc
                exact ArrVals.get_set_ne vs1 hne repr2
            rw [ef_carve_repr, hrest]
            dsimp only [vs2, ArrVals.set]
            framecalc
          clear hm1_pack hr1_carve hm2
          have heqv_rarb : LitEquiv (cnfOfClauses F_cur) ra.toNat rb.toNat :=
            heqv_ra.symm.trans (heqv_ab.trans heqv_rb)
          have hval_len : vs2.values.length = 2 * h.max_vars.toNat :=
            hst2.arr_lens .values (by decide)
          have hra_vlen : ra.toNat < vs2.values.length := by omega
          have hrb_vlen : rb.toNat < vs2.values.length := by omega
          rw [ef_carve_values] at hm2_pack
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← ef_carve_values] at hm2_pack
              let UnitBranchPost : Tup Val [.bool] → Mem 64 → Prop := fun (u, _) m_j =>
                ∃ h_j vs_j, CongCoreState F0 F_cur congEquivFoldArrs h h_j vs vs_j ∧
                  (Eq (h_j.At hp) ⋆ ArrSet h_j congEquivFoldArrs vs_j ⋆ R) m_j
              refine wp_join_group UnitBranchPost ?_ ?_
              · rintro J_1 ⟨chg, ⟨⟩⟩ m_j ⟨hj, vsj, hstj, hmj⟩
                rw [Blocks.get_here]
                let MarkTrailPost : Mem 64 → Prop := fun m_t =>
                  ∃ vs_t, CongCoreState F0 F_cur congEquivFoldArrs h hj vs vs_t ∧
                    (Eq (hj.At hp) ⋆ ArrSet hj congEquivFoldArrs vs_t ⋆ R) m_t
                refine wp_join0 MarkTrailPost ?_ ?_
                · rintro J_t m_t ⟨vs_t, hst_t, hm_t⟩
                  rw [Blocks.get_here]
                  let RetPost : Tup Val [i64] → Mem 64 → Prop := fun (rv, _) m_r =>
                    (rv = 0#64 ∨ rv = 1#64 ∨ rv = 2#64) ∧
                      (rv = 2#64 → hj.inconsistent ≠ 0#64 ∧ F0.Unsat) ∧
                      ∃ vs_r, CongCoreState F0 F_cur congEquivFoldArrs h hj vs vs_r ∧
                        (Eq (hj.At hp) ⋆ ArrSet hj congEquivFoldArrs vs_r ⋆ R) m_r
                  refine wp_join_group RetPost ?_ ?_
                  · rintro J_r ⟨rv, ⟨⟩⟩ m_r ⟨hrv, h2, vs_r, hst_r, hm_r⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic => exact hfinish rv hj vs_r m_r hst_r hrv h2 hm_r
                  · intro J_r hJr
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hinc_ne : hj.inconsistent ≠ 0#64 := by assumption
                          have huns_f0 : F0.Unsat :=
                            cg_unsat_of_inconsistent hst_t.core.witness hinc_ne
                          exact ⟨Or.inr (Or.inr rfl), fun _ => ⟨hinc_ne, huns_f0⟩,
                            vs_t, hst_t, hm_t⟩
                      · ftactic =>
                          refine wp_join_group RetPost ?_ ?_
                          · rintro J_r2 ⟨rv2, ⟨⟩⟩ m_r2 hpost_r2
                            rw [Blocks.get_here]
                            sym => fsteps_nogrp
                          · intro J_r2 hJr2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ⟨Or.inr (Or.inl rfl),
                                    fun h => absurd h (by decide), vs_t, hst_t, hm_t⟩
                              · ftactic =>
                                  exact ⟨Or.inl rfl,
                                    fun h => absurd h (by decide), vs_t, hst_t, hm_t⟩
                · intro J_t hJt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hm_mt : (Eq (hj.At hp) ⋆ ArrSet hj congMarkTrailArrs vsj ⋆
                            (ArrSet hj
                              (congEquivFoldArrs.filter (· ∉ congMarkTrailArrs)) vsj ⋆ R))
                            m_j := by
                          rw [ef_carve_markTrail] at hmj; framecalc
                        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hMark
                        refine ⟨F_cur, hj, vsj, _, hstj.core.bounds.max_vars_lt,
                          hstj.core.bounds.cur_vars_le, hstj.core.bounds.trail_end_le,
                          fun a ha => hstj.arr_lens a
                            (congUnitFoldArrs_sub_equivFold (congMarkTrailArrs_sub_unitFold ha)),
                          hstj.repr_inv, hm_mt, ?_⟩
                        intro repr' tmk' m_t _ hlen_mt hrepr_mt hm_t'
                        let vs_t := (vsj.set .repr repr').set .tarjan_mark tmk'
                        have hst_t := cg_coreState_of_markTrail hstj hlen_mt hrepr_mt
                        have hm_pack :
                            (Eq (hj.At hp) ⋆ ArrSet hj congEquivFoldArrs vs_t ⋆ R)
                              m_t := by
                          have hrest :
                              ArrSet hj (congEquivFoldArrs.filter (· ∉ congMarkTrailArrs))
                                vs_t =
                              ArrSet hj (congEquivFoldArrs.filter (· ∉ congMarkTrailArrs))
                                vsj :=
                            ArrSet.congr_vals fun c hc => by
                              have hf := (List.mem_filter.mp hc).2
                              simp only [decide_eq_true_eq] at hf
                              have hnr : c ≠ .repr := fun he => hf (he ▸ (by decide))
                              have hnt : c ≠ .tarjan_mark := fun he => hf (he ▸ (by decide))
                              dsimp only [vs_t]
                              rw [ArrVals.get_set_ne _ hnt tmk', ArrVals.get_set_ne _ hnr repr']
                          have hmt_eq : ArrSet hj congMarkTrailArrs vs_t =
                              ArrSet hj congMarkTrailArrs
                                ((vsj.set .repr repr').set .tarjan_mark tmk') := rfl
                          rw [ef_carve_markTrail, hrest, hmt_eq]
                          framecalc
                        sym =>
                          fsteps_nogrp
                          ftactic => exact ⟨vs_t, hst_t, hm_pack⟩
                    · ftactic => exact ⟨vsj, hstj, hmj⟩
              · intro J_1 hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let OtherPost : Tup Val [i32] → Mem 64 → Prop := fun (u_lit, _) m_o =>
                        m_o = m2 ∧ u_lit.toNat < 2 * h.cur_vars.toNat ∧
                          (cnfOfClauses F_cur).EntailsClause (cnfClause [u_lit.toNat])
                      refine wp_join_group OtherPost ?_ ?_
                      · rintro J_o ⟨u_lit, ⟨⟩⟩ m_o ⟨hm_o, hu_lt, hu_ent⟩
                        subst hm_o
                        rw [Blocks.get_here]
                        exact ef_unit_assign_step Γ hUnit hAddUnit hMark Q X hp h.trail_end ep
                          u_lit hst2 hu_lt hu_ent hm2_pack
                          (fun b_u h' vs' m' hst' hm' => hJ1 (b_u, ()) m' ⟨h', vs', hst', hm'⟩)
                          (fun h' vs' m' hst' huns hm' =>
                            hfinish 2#64 h' vs' m' hst' (Or.inr (Or.inr rfl)) (fun _ => huns) hm')
                      · intro J_o hJo
                        have hva_ne : BitVec.signExtend 32 vs2.values[ra.toNat] ≠ 0#32 := by
                          assumption
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact ⟨rfl, hrb_lt, ef_implied_pos hst2 hra_lt hra_vlen heqv_rarb
                                hva_ne (by assumption)⟩
                          · ftactic =>
                              obtain ⟨hrb1_lt, hent_rb1⟩ := ef_implied_neg hst2 hra_lt hrb_lt
                                hra_vlen heqv_rarb hva_ne (by assumption)
                              exact ⟨rfl, hrb1_lt, hent_rb1⟩
                  · ftactic =>
                      refine wp_join_group UnitBranchPost ?_ ?_
                      · rintro J_2 ⟨b_u, ⟨⟩⟩ m_2 hpost_2
                        rw [Blocks.get_here]
                        sym => fsteps_nogrp
                      · intro J_2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              let OtherPost : Tup Val [i32] → Mem 64 → Prop :=
                                fun (u_lit, _) m_o =>
                                m_o = m2 ∧ u_lit.toNat < 2 * h.cur_vars.toNat ∧
                                  (cnfOfClauses F_cur).EntailsClause (cnfClause [u_lit.toNat])
                              refine wp_join_group OtherPost ?_ ?_
                              · rintro J_o ⟨u_lit, ⟨⟩⟩ m_o ⟨hm_o, hu_lt, hu_ent⟩
                                subst hm_o
                                rw [Blocks.get_here]
                                exact ef_unit_assign_step Γ hUnit hAddUnit hMark Q X hp h.trail_end
                                  ep u_lit hst2 hu_lt hu_ent hm2_pack
                                  (fun b_u h' vs' m' hst' hm' =>
                                    hJ2 (b_u, ()) m' ⟨h', vs', hst', hm'⟩)
                                  (fun h' vs' m' hst' huns hm' =>
                                    hfinish 2#64 h' vs' m' hst' (Or.inr (Or.inr rfl))
                                      (fun _ => huns) hm')
                              · intro J_o hJo
                                have hvb_ne :
                                    BitVec.signExtend 32 vs2.values[rb.toNat] ≠ 0#32 := by
                                  assumption
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact ⟨rfl, hra_lt, ef_implied_pos hst2 hrb_lt hrb_vlen
                                        heqv_rarb.symm hvb_ne (by assumption)⟩
                                  · ftactic =>
                                      obtain ⟨hra1_lt, hent_ra1⟩ := ef_implied_neg hst2 hrb_lt
                                        hra_lt hrb_vlen heqv_rarb.symm hvb_ne (by assumption)
                                      exact ⟨rfl, hra1_lt, hent_ra1⟩
                          · ftactic =>
                              refine wp_join_group UnitBranchPost ?_ ?_
                              · rintro J_3 ⟨b_u, ⟨⟩⟩ m_3 hpost_3
                                rw [Blocks.get_here]
                                sym => fsteps_nogrp
                              · intro J_3 hJ3
                                have hm_mg : (Eq (h.At hp) ⋆ ArrSet h congMergeArrs vs2 ⋆
                                    (ArrSet h (congEquivFoldArrs.filter (· ∉ congMergeArrs)) vs2 ⋆
                                      R)) m2 := by
                                  rw [ef_carve_merge] at hm2_pack; framecalc
                                refine wp_call_of_spec _ _ ?_
                                dsimp only [vals, Arg.val]; apply hMerge
                                have hwm := ef_witness_to_merge hst2.core.witness
                                refine ⟨F0, F_cur, h, vs2, vs2.arena, _,
                                  hst2.core.bounds,
                                  fun a ha => hst2.arr_lens a (congMergeArrs_sub_equivFold ha),
                                  hwm.1, hwm.2,
                                  hst2.core.cur_level_zero, hst2.core.dense_nonzero,
                                  hst2.repr_inv,
                                  (by rw [hst2.hdr.cur_vars]; exact hra_lt),
                                  (by rw [hst2.hdr.cur_vars]; exact hrb_lt),
                                  heqv_rarb, hm_mg, ?_⟩
                                intro mrg h_mg vs_mg_raw m_mg hcfg_mg hdb_mg hlen_mg htr_mg hmw_mg
                                  hcl_mg hdm_mg hcv_mg hfu_mg hal_mg htl_mg hmc_mg hex_mg hdel_mg
                                  hd_mg hft_mg hrepr_mg hgu_mg hm_mg'
                                clear hm2_pack hm_mg
                                have hhdr_mg : UnitHdrFrame h h_mg :=
                                  ⟨hcfg_mg, hcv_mg, hfu_mg, hal_mg, htl_mg, hmc_mg, hex_mg, hdel_mg,
                                    hd_mg⟩
                                let vs_mg := cgOverlay congMergeArrs vs_mg_raw vs2
                                have hst_mg := cg_coreState_of_merge hst2 hhdr_mg hdb_mg hlen_mg
                                  htr_mg hmw_mg hcl_mg hdm_mg hrepr_mg hgu_mg
                                have hm_mg_pack :
                                    (Eq (h_mg.At hp) ⋆ ArrSet h_mg congEquivFoldArrs vs_mg ⋆ R)
                                      m_mg := by
                                  have hrest :
                                      ArrSet h (congEquivFoldArrs.filter (· ∉ congMergeArrs)) vs2 =
                                      ArrSet h_mg (congEquivFoldArrs.filter (· ∉ congMergeArrs))
                                        vs2 :=
                                    ArrSet.congr_hdr hcfg_mg
                                  rw [cgOverlay_arrSet congMergeArrs_sub_equivFold
                                    congEquivFoldArrs_nodup (by decide)]
                                  rw [← hrest]
                                  framecalc
                                clear hm_mg'
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine wp_join0
                                        (fun m1' => ∃ tmk', tmk'.length = 2 * h_mg.max_vars.toNat ∧
                                          (Eq (h_mg.At hp) ⋆
                                            ArrSet h_mg congEquivFoldArrs
                                              (vs_mg.set .tarjan_mark tmk') ⋆ R) m1')
                                        ?_ ?_
                                      · rintro J_a ma ⟨tmka, hlen_a, hma⟩
                                        rw [Blocks.get_here]
                                        refine wp_join0
                                          (fun mb' => ∃ tmkb,
                                            tmkb.length = 2 * h_mg.max_vars.toNat ∧
                                            (Eq (h_mg.At hp) ⋆
                                              ArrSet h_mg congEquivFoldArrs
                                                (vs_mg.set .tarjan_mark tmkb) ⋆ R) mb') ?_ ?_
                                        · rintro J_b mb ⟨tmkb, hlen_b, hmb⟩
                                          rw [Blocks.get_here]
                                          refine wp_join0 (fun mc' => ∃ tmkc,
                                            tmkc.length = 2 * h_mg.max_vars.toNat ∧
                                            (Eq (h_mg.At hp) ⋆
                                              ArrSet h_mg congEquivFoldArrs
                                                (vs_mg.set .tarjan_mark tmkc) ⋆ R) mc') ?_ ?_
                                          · rintro J_c mc ⟨tmkc, hlen_c, hmc⟩
                                            rw [Blocks.get_here]
                                            refine wp_join0 (fun md' => ∃ tmkd,
                                              tmkd.length = 2 * h_mg.max_vars.toNat ∧
                                              (Eq (h_mg.At hp) ⋆
                                                ArrSet h_mg congEquivFoldArrs
                                                  (vs_mg.set .tarjan_mark tmkd) ⋆ R) md') ?_ ?_
                                            · rintro J_d md ⟨tmkd, hlen_d, hmd⟩
                                              rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  exact ⟨h_mg, vs_mg.set .tarjan_mark tmkd,
                                                    cg_coreState_set_tarjan hst_mg hlen_d, hmd⟩
                                            · intro J_d hJd
                                              exact ef_mark_var_step Γ Q X hp (rb >>> 1#32) ep
                                                h_mg.cur_vars h.tarjan_mark
                                                hst_mg.core.bounds.max_vars_lt rfl
                                                (congrArg (fun x => x.tarjan_mark)
                                                  hst_mg.hdr.cfg.symm)
                                                hst_mg.core.bounds.cur_vars_le
                                                (fun c hc => ArrVals.get_set_ne vs_mg hc tmkc)
                                                hlen_c hmc hJd
                                          · intro J_c hJc
                                            exact ef_mark_var_step Γ Q X hp (ra >>> 1#32) ep
                                              h_mg.cur_vars h.tarjan_mark
                                              hst_mg.core.bounds.max_vars_lt rfl
                                              (congrArg (fun x => x.tarjan_mark)
                                                hst_mg.hdr.cfg.symm)
                                              hst_mg.core.bounds.cur_vars_le
                                              (fun c hc => ArrVals.get_set_ne vs_mg hc tmkb)
                                              hlen_b hmb hJc
                                        · intro J_b hJb
                                          exact ef_mark_var_step Γ Q X hp (b >>> 1#32) ep
                                            h_mg.cur_vars h.tarjan_mark
                                            hst_mg.core.bounds.max_vars_lt rfl
                                            (congrArg (fun x => x.tarjan_mark) hst_mg.hdr.cfg.symm)
                                            hst_mg.core.bounds.cur_vars_le
                                            (fun c hc => ArrVals.get_set_ne vs_mg hc tmka)
                                            hlen_a hma hJb
                                      · intro J_a hJa
                                        exact ef_mark_var_step Γ Q X hp (a >>> 1#32) ep
                                          h_mg.cur_vars h.tarjan_mark
                                          hst_mg.core.bounds.max_vars_lt rfl
                                          (congrArg (fun x => x.tarjan_mark) hst_mg.hdr.cfg.symm)
                                          hst_mg.core.bounds.cur_vars_le (fun _ _ => rfl)
                                          (hst_mg.arr_lens .tarjan_mark (by decide)) hm_mg_pack hJa
                                  · ftactic =>
                                      exact ⟨h_mg, vs_mg, hst_mg, hm_mg_pack⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
