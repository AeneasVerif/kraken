/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_compact_variables` (`Proofs.Compact.kissat_compact_variables`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private structure VarsLoop1St (vals0 : List (BitVec 8)) (lim : Nat) where
  i : BitVec 64
  valsL : List (BitVec 8)
  hi : i.toNat ≤ lim
  hlen : valsL.length = vals0.length
  hzero : ∀ k, k < i.toNat → valsL[k]? = some 0#8

private structure VarsMidSt (vs0 : ArrVals) where
  flagsL : List (BitVec 32)
  levelL : List (BitVec 32)
  reasonL : List (BitVec 32)
  phL : List (BitVec 8)
  ptL : List (BitVec 8)
  pbL : List (BitVec 8)
  wbL : List (BitVec 8)
  scL : List (BitVec 64)
  qsL : List (BitVec 32)
  qpL : List (BitVec 32)
  qnL : List (BitVec 32)
  posL : List (BitVec 32)
  hflags : flagsL.length = vs0.flags.length
  hlevel : levelL.length = vs0.level.length
  hreason : reasonL.length = vs0.reason.length
  hph : phL.length = vs0.phases.length
  hpt : ptL.length = vs0.phases_target.length
  hpb : pbL.length = vs0.phases_best.length
  hwb : wbL.length = vs0.walk_best.length
  hsc : scL.length = vs0.score.length
  hqs : qsL.length = vs0.q_stamp.length
  hqp : qpL.length = vs0.q_prev.length
  hqn : qnL.length = vs0.q_next.length
  hpos : posL.length = vs0.pos.length

private structure VarsLoop2St (vs0 : ArrVals) (ncv : Nat) where
  tgt_asg : BitVec 64
  bst_asg : BitVec 64
  nv : BitVec 64
  mid : VarsMidSt vs0
  hnv : nv.toNat ≤ ncv

private structure VarsLoop3St (vs0 : ArrVals) (old_cv : Nat) where
  v : BitVec 64
  mid : VarsMidSt vs0
  hv : v.toNat ≤ old_cv

private def VarsMidSt.apply (vs0 : ArrVals) (valsL : List (BitVec 8))
    (ftL fdL : List (BitVec 32)) (mid : VarsMidSt vs0) : ArrVals :=
  { vs0 with
    values := valsL
    flags := mid.flagsL
    level := mid.levelL
    reason := mid.reasonL
    frame_trail := ftL
    frame_dec := fdL
    phases := mid.phL
    phases_target := mid.ptL
    phases_best := mid.pbL
    walk_best := mid.wbL
    score := mid.scL
    q_stamp := mid.qsL
    q_prev := mid.qpL
    q_next := mid.qnL
    pos := mid.posL }

private theorem vars_apply_lensOk {h : FullHdr} {vs0 : ArrVals}
    {valsL : List (BitVec 8)} {ftL fdL : List (BitVec 32)} {mid : VarsMidSt vs0}
    (hl : Dense.ArrLensOk h compactVarsArrs vs0)
    (hvals : valsL.length = vs0.values.length)
    (hft : ftL.length = vs0.frame_trail.length)
    (hfd : fdL.length = vs0.frame_dec.length) :
    Dense.ArrLensOk h compactVarsArrs (mid.apply vs0 valsL ftL fdL) := by
  intro a ha
  rcases (by simpa [compactVarsArrs] using ha : a = .values ∨ a = .flags ∨ a = .level ∨
    a = .reason ∨ a = .frame_trail ∨ a = .frame_dec ∨ a = .phases ∨ a = .phases_target ∨
    a = .phases_best ∨ a = .walk_best ∨ a = .score ∨ a = .q_stamp ∨ a = .q_prev ∨
    a = .q_next ∨ a = .pos ∨ a = .work_stk2) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hvals.trans (hl .values ha)
  · exact mid.hflags.trans (hl .flags ha)
  · exact mid.hlevel.trans (hl .level ha)
  · exact mid.hreason.trans (hl .reason ha)
  · exact hft.trans (hl .frame_trail ha)
  · exact hfd.trans (hl .frame_dec ha)
  · exact mid.hph.trans (hl .phases ha)
  · exact mid.hpt.trans (hl .phases_target ha)
  · exact mid.hpb.trans (hl .phases_best ha)
  · exact mid.hwb.trans (hl .walk_best ha)
  · exact mid.hsc.trans (hl .score ha)
  · exact mid.hqs.trans (hl .q_stamp ha)
  · exact mid.hqp.trans (hl .q_prev ha)
  · exact mid.hqn.trans (hl .q_next ha)
  · exact mid.hpos.trans (hl .pos ha)
  · exact hl .work_stk2 ha

private theorem vars_apply_arrSet {h : FullHdr} {vs0 : ArrVals}
    {valsL : List (BitVec 8)} {ftL fdL : List (BitVec 32)} {mid : VarsMidSt vs0} :
    ArrSet h compactVarsArrs (mid.apply vs0 valsL ftL fdL) =
      (array (t := i8) h.values valsL ⋆ array (t := i32) h.flags mid.flagsL ⋆
       array (t := i32) h.level mid.levelL ⋆ array (t := i32) h.reason mid.reasonL ⋆
       array (t := i32) h.frame_trail ftL ⋆ array (t := i32) h.frame_dec fdL ⋆
       array (t := i8) h.phases mid.phL ⋆ array (t := i8) h.phases_target mid.ptL ⋆
       array (t := i8) h.phases_best mid.pbL ⋆ array (t := i8) h.walk_best mid.wbL ⋆
       array64 h.score mid.scL ⋆ array (t := i32) h.q_stamp mid.qsL ⋆
       array (t := i32) h.q_prev mid.qpL ⋆ array (t := i32) h.q_next mid.qnL ⋆
       array (t := i32) h.pos mid.posL ⋆ array (t := i32) h.work_stk2 vs0.work_stk2) := by
  rw [compactVars_arrSet_eq]; rfl

private theorem vars_loop1_step {valsL : List (BitVec 8)} {i : BitVec 64}
    (hi_len : i.toNat < valsL.length)
    (hzero : ∀ k, k < i.toNat → valsL[k]? = some 0#8) :
    ∀ k, k < i.toNat + 1 → (valsL.set i.toNat 0#8)[k]? = some 0#8 := by
  intro k hk
  by_cases hki : k = i.toNat
  · subst hki; rw [List.getElem?_set_self hi_len]
  · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hzero k (by omega)

private theorem sep_swap2 {H X A B : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (X ⋆ (A ⋆ B))) m) : (H ⋆ (A ⋆ (X ⋆ B))) m := by
  rw [Std.ExtHashMap.sep_comm X (A ⋆ B), Std.ExtHashMap.sep_assoc A B X,
      Std.ExtHashMap.sep_comm B X] at hm
  exact hm

private theorem vars_pack_tail {H P1 P2 P3 P4 A B Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (A ⋆ (B ⋆ Q))))))) m) :
    ∃ R_tail : Mem 64 → Prop,
      (∀ (H' A' B' : Mem 64 → Prop) {m'},
        (H' ⋆ (A' ⋆ (B' ⋆ R_tail))) m' →
        (H' ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ A' ⋆ B' ⋆ Q) m') ∧
      (H ⋆ (A ⋆ (B ⋆ R_tail))) m := by
  refine ⟨(((P1 ⋆ P2) ⋆ P3) ⋆ P4) ⋆ Q, ?_, ?_⟩
  · intro H' A' B' m' hm'
    rw [← Std.ExtHashMap.sep_assoc H' A'] at hm'
    have hm1 := sep_swap2 hm'
    rw [Std.ExtHashMap.sep_assoc H' A'] at hm1
    have hm2 := sep_swap2 hm1
    simp only [Std.ExtHashMap.sep_assoc] at hm2 ⊢
    exact hm2
  · rw [← Std.ExtHashMap.sep_assoc P1 P2,
        ← Std.ExtHashMap.sep_assoc (P1 ⋆ P2) P3,
        ← Std.ExtHashMap.sep_assoc ((P1 ⋆ P2) ⋆ P3) P4] at hm
    have hm1 := sep_swap2 hm
    rw [← Std.ExtHashMap.sep_assoc H A] at hm1
    have hm2 := sep_swap2 hm1
    rwa [Std.ExtHashMap.sep_assoc H A] at hm2

private theorem arrSet_compactVarsUpdHdr (h : FullHdr) (ncv tgt bst : BitVec 64)
    (vs : ArrVals) :
    ArrSet (compactVarsUpdHdr h ncv tgt bst) compactVarsArrs vs =
      ArrSet h compactVarsArrs vs := by
  dsimp only [compactVarsUpdHdr]
  split <;> simp only [compactVars_arrSet_eq] <;> rfl

private theorem vars_tail_if_wp (Γ : Env) (Q : Post [])
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hp ncv tgt bst : BitVec 64) (h h1 : FullHdr) (R_tail : Mem 64 → Prop)
    (m0 : Mem 64) (Jt : Cont [])
    (hh1 : h1 = ((((((((((h.set_trail_end 0#64).set_propagated 0#64).set_cur_level
      0#64).set_unflushed 0#64).set_confl_ref 4294967295#64).set_confl_type
        0#64).set_target_assigned tgt).set_best_assigned bst).set_cur_vars ncv).set_unassigned
          ncv))
    (hm0 : (Eq (h1.toBytes.At hp) ⋆ R_tail) m0)
    (hJt : ∀ m' : Mem 64,
      (Eq ((compactVarsUpdHdr h ncv tgt bst).toBytes.At hp) ⋆ R_tail) m' → Jt () m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var hp) fun ld =>
        Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var ncv) (Arg.var ld)) fun p =>
          Expr.jnz (Arg.var (t := .bool) p.fst)
            (Expr.store (t := i64) (Arg.var ncv) (Arg.var hp)
              (Expr.let_ (op2 (OpCode.add i64) (Arg.var hp) (Arg.imm 768#64)) fun p =>
                Expr.load i64 (Arg.var p.fst) fun ld =>
                  Expr.let_ (op2 (OpCode.sub i64) (Arg.var ld) (Arg.var ncv)) fun p =>
                    Expr.let_ (op2 (OpCode.add i64) (Arg.var hp) (Arg.imm 784#64)) fun p_1 =>
                      Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_1.fst) (Expr.jump Jt ())))
            (Expr.jump Jt ()))
      m0 := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hm_b2
        subst hh1
        have hc' : ncv.toNat < h.d.mv.toNat := by
          dsimp [FullHdr.set_trail_end, FullHdr.set_propagated, FullHdr.set_cur_level,
            FullHdr.set_unflushed, FullHdr.set_confl_ref, FullHdr.set_confl_type,
            FullHdr.set_target_assigned, FullHdr.set_best_assigned, FullHdr.set_cur_vars,
            FullHdr.set_unassigned] at hc
          exact hc
        rw [compactVarsUpdHdr_eq_shrink hc']
        exact hm_b2
    · ftactic =>
        subst hh1
        have hc' : ¬ ncv.toNat < h.d.mv.toNat := by
          dsimp [FullHdr.set_trail_end, FullHdr.set_propagated, FullHdr.set_cur_level,
            FullHdr.set_unflushed, FullHdr.set_confl_ref, FullHdr.set_confl_type,
            FullHdr.set_target_assigned, FullHdr.set_best_assigned, FullHdr.set_cur_vars,
            FullHdr.set_unassigned] at hc
          exact hc
        rw [compactVarsUpdHdr_eq_keep hc']
        exact hm0

/-- Canonical FrameCalc WP proof for `kissat_compact_variables`. -/
public theorem kissat_compact_variables_wp (Γ : Env) :
    ∀ a m Q X, compactVarsSpec a m Q X →
      Func.wp Γ kissat_compact_variables_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmax_bd, hcur_eq, hold_le, hncv_le, hlens, hstk_lt, hm, hQ⟩
  have hmax_bd' : h.max_vars.toNat < 2 ^ 60 := by
    have := hmax_bd; unfold Ref.dimacsBound at this; omega
  have hvalues_len : vs.values.length = 2 * h.max_vars.toNat := hlens .values (by decide)
  have hflags_len : h.max_vars.toNat ≤ vs.flags.length := by
    have ht : vs.flags.length = Dense.expectedArrLen h .flags := hlens .flags (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hlevel_len : h.max_vars.toNat ≤ vs.level.length := by
    have ht : vs.level.length = Dense.expectedArrLen h .level := hlens .level (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hreason_len : h.max_vars.toNat ≤ vs.reason.length := by
    have ht : vs.reason.length = Dense.expectedArrLen h .reason := hlens .reason (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hft_len : 0 < vs.frame_trail.length := by
    have ht : vs.frame_trail.length = Dense.expectedArrLen h .frame_trail :=
      hlens .frame_trail (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hfd_len : 0 < vs.frame_dec.length := by
    have ht : vs.frame_dec.length = Dense.expectedArrLen h .frame_dec :=
      hlens .frame_dec (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hph_len : h.max_vars.toNat ≤ vs.phases.length := by
    have ht : vs.phases.length = Dense.expectedArrLen h .phases := hlens .phases (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hpt_len : h.max_vars.toNat ≤ vs.phases_target.length := by
    have ht : vs.phases_target.length = Dense.expectedArrLen h .phases_target :=
      hlens .phases_target (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hpb_len : h.max_vars.toNat ≤ vs.phases_best.length := by
    have ht : vs.phases_best.length = Dense.expectedArrLen h .phases_best :=
      hlens .phases_best (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hwb_len : h.max_vars.toNat ≤ vs.walk_best.length := by
    have ht : vs.walk_best.length = Dense.expectedArrLen h .walk_best :=
      hlens .walk_best (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hsc_len : h.max_vars.toNat ≤ vs.score.length := by
    have ht : vs.score.length = Dense.expectedArrLen h .score := hlens .score (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hqs_len : h.max_vars.toNat ≤ vs.q_stamp.length := by
    have ht : vs.q_stamp.length = Dense.expectedArrLen h .q_stamp := hlens .q_stamp (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hqp_len : h.max_vars.toNat ≤ vs.q_prev.length := by
    have ht : vs.q_prev.length = Dense.expectedArrLen h .q_prev := hlens .q_prev (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hqn_len : h.max_vars.toNat ≤ vs.q_next.length := by
    have ht : vs.q_next.length = Dense.expectedArrLen h .q_next := hlens .q_next (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hpos_len : h.max_vars.toNat ≤ vs.pos.length := by
    have ht : vs.pos.length = Dense.expectedArrLen h .pos := hlens .pos (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have hwk_len : h.max_vars.toNat ≤ vs.work_stk2.length := by
    have ht : vs.work_stk2.length = Dense.expectedArrLen h .work_stk2 :=
      hlens .work_stk2 (by decide)
    dsimp [Dense.expectedArrLen] at ht; omega
  have h2old_lt : (old_cv <<< 1#64).toNat = 2 * old_cv.toNat :=
    bv64_shl1_toNat (by omega)
  rw [compactVars_arrSet_eq] at hm
  simp only [Std.ExtHashMap.sep_assoc] at hm
  unfold Func.wp kissat_compact_variables_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state
        (fun st : VarsLoop1St vs.values (2 * old_cv.toNat) => (st.i, ()))
        (fun st => 2 * old_cv.toNat - st.i.toNat)
        (fun st m1 => (Eq (h.At hp) ⋆ array (t := i8) h.values st.valsL ⋆
          array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.level vs.level ⋆
          array (t := i32) h.reason vs.reason ⋆ array (t := i32) h.frame_trail vs.frame_trail ⋆
          array (t := i32) h.frame_dec vs.frame_dec ⋆ array (t := i8) h.phases vs.phases ⋆
          array (t := i8) h.phases_target vs.phases_target ⋆
          array (t := i8) h.phases_best vs.phases_best ⋆
          array (t := i8) h.walk_best vs.walk_best ⋆ array64 h.score vs.score ⋆
          array (t := i32) h.q_stamp vs.q_stamp ⋆ array (t := i32) h.q_prev vs.q_prev ⋆
          array (t := i32) h.q_next vs.q_next ⋆ array (t := i32) h.pos vs.pos ⋆
          array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R) m1)
        ?_ ?_
      · intro J1 hJ1
        exact hJ1 ⟨0#64, vs.values, Nat.zero_le _, rfl,
          fun k hk => absurd hk (Nat.not_lt_zero k)⟩ m
          (by simp only [Std.ExtHashMap.sep_assoc] at hm ⊢; exact hm)
      · rintro J1 st1 m1 hm1 hstep1
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              change st1.i.toNat < (old_cv <<< 1#64).toNat at hc
              rw [h2old_lt] at hc
              have hi_len : st1.i.toNat < st1.valsL.length := by
                rw [st1.hlen, hvalues_len]; omega
              sym =>
                fsteps
                ftactic =>
                  rename_i m1' vals1 hvals1 hlen1 hm1'
                  have hi1 : (st1.i + 1#64).toNat = st1.i.toNat + 1 :=
                    bv64_add1_toNat (by omega)
                  have hzero' : ∀ k, k < (st1.i + 1#64).toNat → vals1[k]? = some 0#8 := by
                    rw [hi1, hvals1, Nat.div_one]
                    exact vars_loop1_step hi_len st1.hzero
                  refine hstep1 ⟨st1.i + 1#64, vals1, by have := hi1; have := hc; omega,
                    by rw [hlen1, st1.hlen], hzero'⟩
                    m1' ?_
                    (by simp only [Std.ExtHashMap.sep_assoc] at hm1' ⊢; exact hm1')
                  dsimp only; have := hi1; have := hc; omega
          · ftactic =>
              change ¬ st1.i.toNat < (old_cv <<< 1#64).toNat at hc
              rw [h2old_lt] at hc
              have hval_zero : ∀ k, k < 2 * old_cv.toNat → st1.valsL[k]? = some 0#8 :=
                fun k hk => st1.hzero k (by have := st1.hi; omega)
              refine wp_while_state
                (fun st2 : VarsLoop2St vs ncv.toNat =>
                  (st2.tgt_asg, st2.bst_asg, st2.nv, ()))
                (fun st2 => ncv.toNat - st2.nv.toNat)
                (fun st2 m2 => (Eq (h.At hp) ⋆ array (t := i8) h.values st1.valsL ⋆
                  array (t := i32) h.flags st2.mid.flagsL ⋆
                  array (t := i32) h.level st2.mid.levelL ⋆
                  array (t := i32) h.reason st2.mid.reasonL ⋆
                  array (t := i32) h.frame_trail vs.frame_trail ⋆
                  array (t := i32) h.frame_dec vs.frame_dec ⋆
                  array (t := i8) h.phases st2.mid.phL ⋆
                  array (t := i8) h.phases_target st2.mid.ptL ⋆
                  array (t := i8) h.phases_best st2.mid.pbL ⋆
                  array (t := i8) h.walk_best st2.mid.wbL ⋆
                  array64 h.score st2.mid.scL ⋆
                  array (t := i32) h.q_stamp st2.mid.qsL ⋆
                  array (t := i32) h.q_prev st2.mid.qpL ⋆
                  array (t := i32) h.q_next st2.mid.qnL ⋆
                  array (t := i32) h.pos st2.mid.posL ⋆
                  array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R) m2)
                ?_ ?_
              · intro J2 hJ2
                exact hJ2 ⟨0#64, 0#64, 0#64, ⟨vs.flags, vs.level, vs.reason, vs.phases,
                  vs.phases_target, vs.phases_best, vs.walk_best, vs.score, vs.q_stamp,
                  vs.q_prev, vs.q_next, vs.pos, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl⟩, Nat.zero_le _⟩ m1 hm1
              · rintro J2 st2 m2 hm2 hstep2
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hnv_max : st2.nv.toNat < h.max_vars.toNat := by omega
                      have hnv_wk : st2.nv.toNat < vs.work_stk2.length := by omega
                      have hnv4_div : (st2.nv * 4#64).toNat / 4 = st2.nv.toNat :=
                        bv64_mul4_div4 (by omega)
                      have hnv4_mod : (st2.nv * 4#64).toNat % 4 = 0 := bv64_mul4_mod4 (by omega)
                      have hnv_idx : (st2.nv * 4#64).toNat / 4 < vs.work_stk2.length := by
                        rw [hnv4_div]; exact hnv_wk
                      let ov := vs.work_stk2[(st2.nv * 4#64).toNat / 4]'hnv_idx
                      have hov_eq : ov = vs.work_stk2[st2.nv.toNat]'hnv_wk := by
                        dsimp only [ov]; congr 1
                      have hov_lt_old : (ov.setWidth 64).toNat < old_cv.toNat := by
                        rw [bv32_setWidth64_toNat, hov_eq]
                        have htmp := hstk_lt st2.nv.toNat hc
                        rwa [List.getElem?_eq_getElem hnv_wk, Option.getD_some] at htmp
                      have hov_lt_max : (ov.setWidth 64).toNat < h.max_vars.toNat := by omega
                      have hov_bd : (ov.setWidth 64).toNat < 2 ^ 61 := by omega
                      have hov4_div : (ov.setWidth 64 * 4#64).toNat / 4 =
                          (ov.setWidth 64).toNat := bv64_mul4_div4 (by omega)
                      have hov4_mod : (ov.setWidth 64 * 4#64).toNat % 4 = 0 :=
                        bv64_mul4_mod4 (by omega)
                      have hov8_div : (ov.setWidth 64 * 8#64).toNat / 8 =
                          (ov.setWidth 64).toNat := bv64_mul8_div8 hov_bd
                      have hov8_mod : (ov.setWidth 64 * 8#64).toNat % 8 = 0 :=
                        bv64_mul8_mod8 hov_bd
                      have hnv8_div : (st2.nv * 8#64).toNat / 8 = st2.nv.toNat :=
                        bv64_mul8_div8 (by omega)
                      have hnv8_mod : (st2.nv * 8#64).toNat % 8 = 0 := bv64_mul8_mod8 (by omega)
                      have hnv_fl : (st2.nv * 4#64).toNat / 4 < st2.mid.flagsL.length := by
                        rw [hnv4_div, st2.mid.hflags]; omega
                      have hov_fl : (ov.setWidth 64 * 4#64).toNat / 4 < st2.mid.flagsL.length := by
                        rw [hov4_div, st2.mid.hflags]; omega
                      have hnv_ph : st2.nv.toNat < st2.mid.phL.length := by
                        rw [st2.mid.hph]; omega
                      have hov_ph : (ov.setWidth 64).toNat < st2.mid.phL.length := by
                        rw [st2.mid.hph]; omega
                      have hnv_pt : st2.nv.toNat < st2.mid.ptL.length := by
                        rw [st2.mid.hpt]; omega
                      have hov_pt : (ov.setWidth 64).toNat < st2.mid.ptL.length := by
                        rw [st2.mid.hpt]; omega
                      have hnv_pb : st2.nv.toNat < st2.mid.pbL.length := by
                        rw [st2.mid.hpb]; omega
                      have hov_pb : (ov.setWidth 64).toNat < st2.mid.pbL.length := by
                        rw [st2.mid.hpb]; omega
                      have hnv_wb : st2.nv.toNat < st2.mid.wbL.length := by
                        rw [st2.mid.hwb]; omega
                      have hov_wb : (ov.setWidth 64).toNat < st2.mid.wbL.length := by
                        rw [st2.mid.hwb]; omega
                      have hnv_sc : (st2.nv * 8#64).toNat / 8 < st2.mid.scL.length := by
                        rw [hnv8_div, st2.mid.hsc]; omega
                      have hov_sc : (ov.setWidth 64 * 8#64).toNat / 8 < st2.mid.scL.length := by
                        rw [hov8_div, st2.mid.hsc]; omega
                      have hnv_qs : (st2.nv * 4#64).toNat / 4 < st2.mid.qsL.length := by
                        rw [hnv4_div, st2.mid.hqs]; omega
                      have hov_qs : (ov.setWidth 64 * 4#64).toNat / 4 < st2.mid.qsL.length := by
                        rw [hov4_div, st2.mid.hqs]; omega
                      have hnv_lv : (st2.nv * 4#64).toNat / 4 < st2.mid.levelL.length := by
                        rw [hnv4_div, st2.mid.hlevel]; omega
                      have hnv_rs : (st2.nv * 4#64).toNat / 4 < st2.mid.reasonL.length := by
                        rw [hnv4_div, st2.mid.hreason]; omega
                      have hnv_qp : (st2.nv * 4#64).toNat / 4 < st2.mid.qpL.length := by
                        rw [hnv4_div, st2.mid.hqp]; omega
                      have hnv_qn : (st2.nv * 4#64).toNat / 4 < st2.mid.qnL.length := by
                        rw [hnv4_div, st2.mid.hqn]; omega
                      have hnv_ps : (st2.nv * 4#64).toNat / 4 < st2.mid.posL.length := by
                        rw [hnv4_div, st2.mid.hpos]; omega
                      dsimp only [ov] at hov4_div hov4_mod hov8_div hov8_mod hov_fl
                      dsimp only [ov] at hov_ph hov_pt hov_pb hov_wb hov_sc hov_qs
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m_f fl1 hfl1 hlen_fl1 hm_f
                            m_ph ph1 hph1 hlen_ph1 hm_ph
                            m_pt pt1 hpt1 hlen_pt1 hm_pt
                            m_pb pb1 hpb1 hlen_pb1 hm_pb
                          refine wp_join_state (fun x : BitVec 64 => (x, ()))
                            (fun _ mx => mx = m_pb) ?_ ?_
                          · rintro _ tgt mx rfl
                            rw [Blocks.get_here]; dsimp only
                            refine wp_join_state (fun x : BitVec 64 => (x, ()))
                              (fun _ my => my = m_pb) ?_ ?_
                            · rintro _ bst my rfl
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps
                                ftactic =>
                                  rename_i m_wb wb1 _ hlen_wb1 _ m_sc sc1 _ hlen_sc1 _
                                    m_qs qs1 _ hlen_qs1 _ m_lv lv1 _ hlen_lv1 _
                                    m_rs rs1 _ hlen_rs1 hm_rs
                                  let mid2 : VarsMidSt vs :=
                                    { st2.mid with
                                      flagsL := fl1, levelL := lv1, reasonL := rs1,
                                      phL := ph1, ptL := pt1, pbL := pb1,
                                      wbL := wb1, scL := sc1, qsL := qs1,
                                      hflags := hlen_fl1.trans st2.mid.hflags,
                                      hlevel := hlen_lv1.trans st2.mid.hlevel,
                                      hreason := hlen_rs1.trans st2.mid.hreason,
                                      hph := hlen_ph1.trans st2.mid.hph,
                                      hpt := hlen_pt1.trans st2.mid.hpt,
                                      hpb := hlen_pb1.trans st2.mid.hpb,
                                      hwb := hlen_wb1.trans st2.mid.hwb,
                                      hsc := hlen_sc1.trans st2.mid.hsc,
                                      hqs := hlen_qs1.trans st2.mid.hqs }
                                  have hnv1 : (st2.nv + 1).toNat = st2.nv.toNat + 1 :=
                                    bv64_add1_toNat (by omega)
                                  refine hstep2 ⟨tgt, bst, st2.nv + 1, mid2, by rw [hnv1]; omega⟩
                                    m_rs (by rw [hnv1]; omega) ?_
                                  simp only [Std.ExtHashMap.sep_assoc] at hm_rs ⊢
                                  exact hm_rs
                            · intro Jb hJb
                              sym =>
                                fsteps_nogrp
                                · ftactic => rfl
                                · ftactic => rfl
                          · intro Jt hJt
                            sym =>
                              fsteps_nogrp
                              · ftactic => rfl
                              · ftactic => rfl
                  · ftactic =>
                      refine wp_while_state
                        (fun st3 : VarsLoop3St vs old_cv.toNat => (st3.v, ()))
                        (fun st3 => old_cv.toNat - st3.v.toNat)
                        (fun st3 m3 => (Eq (h.At hp) ⋆ array (t := i8) h.values st1.valsL ⋆
                          array (t := i32) h.flags st3.mid.flagsL ⋆
                          array (t := i32) h.level st3.mid.levelL ⋆
                          array (t := i32) h.reason st3.mid.reasonL ⋆
                          array (t := i32) h.frame_trail vs.frame_trail ⋆
                          array (t := i32) h.frame_dec vs.frame_dec ⋆
                          array (t := i8) h.phases st3.mid.phL ⋆
                          array (t := i8) h.phases_target st3.mid.ptL ⋆
                          array (t := i8) h.phases_best st3.mid.pbL ⋆
                          array (t := i8) h.walk_best st3.mid.wbL ⋆
                          array64 h.score st3.mid.scL ⋆
                          array (t := i32) h.q_stamp st3.mid.qsL ⋆
                          array (t := i32) h.q_prev st3.mid.qpL ⋆
                          array (t := i32) h.q_next st3.mid.qnL ⋆
                          array (t := i32) h.pos st3.mid.posL ⋆
                          array (t := i32) h.work_stk2 vs.work_stk2 ⋆ R) m3)
                        ?_ ?_
                      · intro J3 hJ3
                        exact hJ3 ⟨ncv, st2.mid, hncv_le⟩ m2 hm2
                      · rintro J3 st3 m3 hm3 hstep3
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fstep
                          fstep
                          · ftactic =>
                              have hv_max : st3.v.toNat < h.max_vars.toNat := by omega
                              have hv4_div : (st3.v * 4#64).toNat / 4 = st3.v.toNat :=
                                bv64_mul4_div4 (by omega)
                              have hv4_mod : (st3.v * 4#64).toNat % 4 = 0 :=
                                bv64_mul4_mod4 (by omega)
                              have hv8_div : (st3.v * 8#64).toNat / 8 = st3.v.toNat :=
                                bv64_mul8_div8 (by omega)
                              have hv8_mod : (st3.v * 8#64).toNat % 8 = 0 :=
                                bv64_mul8_mod8 (by omega)
                              have hv_fl : (st3.v * 4#64).toNat / 4 < st3.mid.flagsL.length := by
                                rw [hv4_div, st3.mid.hflags]; omega
                              have hv_lv : (st3.v * 4#64).toNat / 4 < st3.mid.levelL.length := by
                                rw [hv4_div, st3.mid.hlevel]; omega
                              have hv_rs : (st3.v * 4#64).toNat / 4 < st3.mid.reasonL.length := by
                                rw [hv4_div, st3.mid.hreason]; omega
                              have hv_sc : (st3.v * 8#64).toNat / 8 < st3.mid.scL.length := by
                                rw [hv8_div, st3.mid.hsc]; omega
                              have hv_ph : st3.v.toNat < st3.mid.phL.length := by
                                rw [st3.mid.hph]; omega
                              have hv_pt : st3.v.toNat < st3.mid.ptL.length := by
                                rw [st3.mid.hpt]; omega
                              have hv_pb : st3.v.toNat < st3.mid.pbL.length := by
                                rw [st3.mid.hpb]; omega
                              have hv_wb : st3.v.toNat < st3.mid.wbL.length := by
                                rw [st3.mid.hwb]; omega
                              have hv_qs : (st3.v * 4#64).toNat / 4 < st3.mid.qsL.length := by
                                rw [hv4_div, st3.mid.hqs]; omega
                              have hv_qp : (st3.v * 4#64).toNat / 4 < st3.mid.qpL.length := by
                                rw [hv4_div, st3.mid.hqp]; omega
                              have hv_qn : (st3.v * 4#64).toNat / 4 < st3.mid.qnL.length := by
                                rw [hv4_div, st3.mid.hqn]; omega
                              have hv_ps : (st3.v * 4#64).toNat / 4 < st3.mid.posL.length := by
                                rw [hv4_div, st3.mid.hpos]; omega
                              sym =>
                                fsteps
                                ftactic =>
                                  rename_i m_fl fl1 _ hlen_fl1 _ m_lv lv1 _ hlen_lv1 _
                                    m_rs rs1 _ hlen_rs1 _ m_sc sc1 _ hlen_sc1 _
                                    m_ph ph1 _ hlen_ph1 _ m_pt pt1 _ hlen_pt1 _
                                    m_pb pb1 _ hlen_pb1 _ m_wb wb1 _ hlen_wb1 _
                                    m_qs qs1 _ hlen_qs1 _ m_qp qp1 _ hlen_qp1 _
                                    m_qn qn1 _ hlen_qn1 _ m_ps ps1 _ hlen_ps1 hm_ps
                                  let mid3 : VarsMidSt vs :=
                                    { flagsL := fl1, levelL := lv1, reasonL := rs1,
                                      phL := ph1, ptL := pt1, pbL := pb1,
                                      wbL := wb1, scL := sc1, qsL := qs1,
                                      qpL := qp1, qnL := qn1, posL := ps1,
                                      hflags := hlen_fl1.trans st3.mid.hflags,
                                      hlevel := hlen_lv1.trans st3.mid.hlevel,
                                      hreason := hlen_rs1.trans st3.mid.hreason,
                                      hph := hlen_ph1.trans st3.mid.hph,
                                      hpt := hlen_pt1.trans st3.mid.hpt,
                                      hpb := hlen_pb1.trans st3.mid.hpb,
                                      hwb := hlen_wb1.trans st3.mid.hwb,
                                      hsc := hlen_sc1.trans st3.mid.hsc,
                                      hqs := hlen_qs1.trans st3.mid.hqs,
                                      hqp := hlen_qp1.trans st3.mid.hqp,
                                      hqn := hlen_qn1.trans st3.mid.hqn,
                                      hpos := hlen_ps1.trans st3.mid.hpos }
                                  have hv1 : (st3.v + 1).toNat = st3.v.toNat + 1 :=
                                    bv64_add1_toNat (by omega)
                                  refine hstep3 ⟨st3.v + 1, mid3, by rw [hv1]; omega⟩
                                    m_ps (by rw [hv1]; omega) ?_
                                  simp only [Std.ExtHashMap.sep_assoc] at hm_ps ⊢
                                  exact hm_ps
                          · ftactic =>
                              simp only [Std.ExtHashMap.sep_assoc] at hm3
                              rcases vars_pack_tail hm3 with ⟨R_tail, hunpack, hm3'⟩
                              clear hm3 hm2 hm1 hm
                              have h0_ft : 0 < vs.frame_trail.length := hft_len
                              have h0_fd : 0 < vs.frame_dec.length := hfd_len
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_state (fun _ : Unit => ()) (fun _ mx => Q () mx)
                                    ?_ ?_
                                  · rintro _ _ mx hmx
                                    rw [Blocks.get_here]
                                    sym => fstep; ftactic => exact hmx
                                  · intro Jt hJt
                                    rename_i m_ft ft1 hft1 hlen_ft1 _ m_fd fd1 hfd1 hlen_fd1 _
                                      m_h1 _ m_h2 _ m_h3 _ m_h4 _ m_h5 _
                                      m_h6 _ m_h7 _ m_h8 _ m_h9 _ m_h10 hm_h10
                                    refine vars_tail_if_wp Γ Q X hp ncv st2.tgt_asg st2.bst_asg
                                      h _ _ m_h10 Jt rfl hm_h10 ?_
                                    intro m_fin hm_fin
                                    apply hJt () m_fin
                                    have hm_unpack := hunpack _
                                      (array (t := i32) h.frame_trail ft1)
                                      (array (t := i32) h.frame_dec fd1) hm_fin
                                    let vs' := st3.mid.apply vs st1.valsL ft1 fd1
                                    have hlens' : Dense.ArrLensOk
                                        (compactVarsUpdHdr h ncv st2.tgt_asg st2.bst_asg)
                                        compactVarsArrs vs' :=
                                      arrLensOk_of_compactVarsUpdHdr (by omega)
                                        (vars_apply_lensOk hlens st1.hlen hlen_ft1 hlen_fd1)
                                    have hvals' : ∀ l, l < 2 * h.max_vars.toNat →
                                        l < 2 * old_cv.toNat →
                                        vs'.values[l]?.getD 0#8 = 0#8 := by
                                      intro l _ hl
                                      show st1.valsL[l]?.getD 0#8 = 0#8
                                      rw [hval_zero l hl]; rfl
                                    refine hQ st2.tgt_asg st2.bst_asg vs' m_fin hlens' hft1 hfd1
                                      hvals' rfl ?_
                                    rw [arrSet_compactVarsUpdHdr, vars_apply_arrSet]
                                    simp only [Std.ExtHashMap.sep_assoc] at hm_unpack ⊢
                                    exact hm_unpack

end LeanQbe.T.Examples.Kissat.Proofs.Compact
