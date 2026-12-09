/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Check.RulesArray
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.ArrayBridges
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
public import LeanQbe.T.Examples.Sundance.Proofs.Check.FastWp
import LeanQbe.T.Examples.Sundance.Check.HeaderElab
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate5
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Init.Omega

/-!
# FrameCalc WP Proofs & Closed Standalone `ModuleOk` for `Check/RulesArray.lean`

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings, `0` `maxHeartbeats`
bumps) all 16 functions in `Sundance/Check/RulesArray.lean` against `rulesArraySpecs` and
`scCheckArraySpec`:
1. Per-function WP theorems (`sc_arr_unwrap_not_wp` .. `sc_check_array_wp`).
2. `rulesArray_tableImpl : TableImpl Γ RulesArray.fns rulesArraySpecs`.
3. Closed standalone `sundanceArrayCheckMod` (`Validate.fns ++ RulesArray.fns`, `0` externs,
   `0` exits) and `sundanceArrayCheckModule_ok : ModuleOk sundanceArrayCheckEnv
   sundanceArrayCheckMod` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.RulesArray
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Core Equality & Justification Helpers (`sc_arr_unwrap_not` .. `sc_arr_eq_or_just`) -/

/-- `sc_arr_unwrap_not` satisfies `scArrUnwrapNotSpec`. -/
public theorem sc_arr_unwrap_not_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scArrUnwrapNotSpec xs m Q X → Func.wp Γ sc_arr_unwrap_not_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, tid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, hnode, htid, hQ⟩
  unfold Func.wp sc_arr_unwrap_not_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, _, hnop, hnar, _⟩ := hv.node_get tid.toNat htid
  have hretN : Q (0xFFFFFFFF#64, ()) mem := hQ 0xFFFFFFFF#64 (fun h => absurd rfl h)
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  sym =>
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hopEq := rd32Bv64_u16_of_off (nodeOff + tid * 16 + 8) (by bv_omega) hnop
      have harEq := rd32Bv64_hi16_u16_of_off (nodeOff + tid * 16 + 8) (by bv_omega) hnar
      generalize hg2 : rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat = w2Bv
      rw [hg2] at hopEq harEq; clear hg2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hopN : n.op = NodeOp.not.toUInt16 :=
              u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
            have har1 : n.ar = .inline1 := arityCode_eq_inline1_of_shr16 harEq (by assumption)
            have ha0lt := inline1_child_lt hwf htid hn har1
            sym =>
              fcall hRd32; fsteps_nogrp
              tactic =>
                refine hQ _ fun _ => ⟨n, hn, hopN, har1, ?_, by omega⟩
                exact rd32Bv64_u32_of_off (nodeOff + tid * 16) (by bv_omega) hna0
        · tactic => exact hretN
        · tactic => exact hretN

/-- `sc_arr_eq_matches` satisfies `scArrEqMatchesSpec`. -/
public theorem sc_arr_eq_matches_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scArrEqMatchesSpec xs m Q X → Func.wp Γ sc_arr_eq_matches_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, tid, t1, t2, wantOp, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hno, htidLt, hQ⟩
  unfold Func.wp sc_arr_eq_matches_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, hna1, hnop, hnar, _⟩ := hv.node_get tid.toNat htidLt
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound; have hnnLt := hv.nNodes_lt
  sym =>
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hopE := rd32Bv64_u16_of_off (nodeOff + tid * 16 + 8) (by bv_omega) hnop
      have harE := rd32Bv64_hi16_u16_of_off (nodeOff + tid * 16 + 8) (by bv_omega) hnar
      generalize hgw : rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat = w2Bv
      rw [hgw] at hopE harE; clear hgw
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        have ha0E := rd32Bv64_u32_of_off (nodeOff + tid * 16) (by bv_omega) hna0
        have ha1E := rd32Bv64_u32_of_off (nodeOff + tid * 16 + 4) (by bv_omega) hna1
        generalize hga : rd32Bv64 probBytes (nodeOff + tid * 16).toNat = aBv
        generalize hgb : rd32Bv64 probBytes (nodeOff + tid * 16 + 4).toNat = bBv
        rw [hga] at ha0E; rw [hgb] at ha1E; clear hga hgb
        have har2 : n.ar = .inline2 := arityCode_eq_inline2_of_shr16 harE (by assumption)
        have hopW : n.op.toNat = wantOp.toNat := by bv_omega
      fsteps
      all_goals tactic =>
        first
        | exact hret0
        | (refine hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, hopW, har2, Or.inl ⟨?_, ?_⟩⟩ <;> bv_omega)
        | (refine hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, hopW, har2, Or.inr ⟨?_, ?_⟩⟩ <;> bv_omega)

/-- `sc_arr_lit_justifies_eq` satisfies `scArrLitJustifiesEqSpec`. -/
public theorem sc_arr_lit_justifies_eq_wp (Γ : Env)
    (hUnwrap : Γ.Has "sc_arr_unwrap_not" scArrUnwrapNotSpec)
    (hEqM : Γ.Has "sc_arr_eq_matches" scArrEqMatchesSpec) :
    ∀ xs m Q X, scArrLitJustifiesEqSpec xs m Q X →
      Func.wp Γ sc_arr_lit_justifies_eq_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, tid, t1, t2, isDiseq, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hno, htidLt, hQ⟩
  unfold Func.wp sc_arr_lit_justifies_eq_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have htidU : (UInt32.ofNat tid.toNat).toNat = tid.toNat :=
    u32_ofNat_toNat (Nat.lt_trans htidLt (ProbWireView.of_decode hprob).nNodes_lt)
  sym =>
    fsteps_nogrp
    · fcall hEqM; rename_i rc hrc01 hrcOk; fsteps_nogrp
      tactic =>
        refine hQ rc hrc01 fun h1 M ρ => ?_
        obtain ⟨n, hn, hop, har, hord⟩ := hrcOk h1
        have hd0 : isDiseq = 0#64 := by assumption
        simp only [hd0, ↓reduceIte]
        have hop' : n.op = NodeOp.eq.toUInt16 :=
          u16_eq_of_toNat (by change n.op.toNat = 13; bv_omega)
        rw [evalBoolNode_eq_iff hwf htyp M ρ (by rwa [htidU]) hop' har]
        rcases hord with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]
        · rw [h0, h1]; exact eq_comm
    · fcall hEqM; rename_i rcD hrcD01 hrcDOk; fsteps_nogrp
      · tactic =>
          refine hQ 1#64 (Or.inr rfl) fun _ M ρ => ?_
          obtain ⟨n, hn, hop, har, hord⟩ := hrcDOk (by assumption)
          have hne0 : isDiseq ≠ 0#64 := by assumption
          simp only [hne0, ↓reduceIte]
          have hop' : n.op = NodeOp.distinct.toUInt16 :=
            u16_eq_of_toNat (by change n.op.toNat = 14; bv_omega)
          rw [evalBoolNode_distinct_iff hwf htyp M ρ (by rwa [htidU]) hop' har]
          rcases hord with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · rw [h0, h1]
          · rw [h0, h1]; exact ne_comm
      · fcall hUnwrap; rename_i inner hinner; fsteps_nogrp
        · tactic => exact hret0
        · ftactic =>
            obtain ⟨nNot, hnNot, hopNot, harNot, hinEq, ha0Lt⟩ := hinner (by assumption)
          fcall hEqM; rename_i rcE hrcE01 hrcEOk; fsteps_nogrp
          tactic =>
            refine hQ rcE hrcE01 fun h1 M ρ => ?_
            obtain ⟨nEq, hnEq, hopEq, harEq, hord⟩ := hrcEOk h1
            have hne0 : isDiseq ≠ 0#64 := by assumption
            simp only [hne0, ↓reduceIte]
            have hop' : nEq.op = NodeOp.eq.toUInt16 :=
              u16_eq_of_toNat (by change nEq.op.toNat = 13; bv_omega)
            rw [evalBoolNode_not_iff hwf htyp M ρ (by rwa [htidU]) hopNot harNot]
            have hinnerU : nNot.a0.toNat = inner.toNat := hinEq.symm
            rw [evalBoolNode_eq_iff hwf htyp M ρ (by rwa [hinnerU]) hop' harEq]
            rcases hord with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · rw [h0, h1]
            · rw [h0, h1]; exact ne_comm

private structure ArrCur0Inv (prob : SundanceProb) (concl : TermId) (cur0 : BitVec 64) :
    Prop where
  lt : cur0.toNat < prob.nodes.size
  not_eval : ∀ (M : Model (probToSig prob)),
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat cur0.toNat)

private structure ArrJustifyOrInv (prob : SundanceProb) (concl : TermId) (mem : Mem 64)
    (st : Tup Val [i64, i64]) (ml : Mem 64) : Prop where
  mem_eq : ml = mem
  lt : st.1.toNat < prob.nodes.size
  not_eval : ∀ (M : Model (probToSig prob)),
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat st.1.toNat)

private theorem arrJustify_from_neg_lit {prob : SundanceProb} {t1 t2 isDiseq w : BitVec 64}
    {tid : Nat} {M : Model (probToSig prob)}
    (hw : (isDiseq = 0#64 → w = 1#64) ∧ (isDiseq ≠ 0#64 → w = 0#64))
    (hnot : ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat tid))
    (hiff : evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofNat tid) ↔
      if w = 0#64 then
        evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat =
          evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat
      else
        evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat ≠
          evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat) :
    if isDiseq = 0#64 then
      evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat =
        evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat
    else
      evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat ≠
        evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat := by
  by_cases hd : isDiseq = 0#64
  · simp only [hd, ↓reduceIte]
    have hw1 : w ≠ 0#64 := by rw [hw.1 hd]; decide
    simp only [hw1, ↓reduceIte] at hiff
    exact Classical.byContradiction fun hne => hnot (hiff.mpr hne)
  · simp only [hd, ↓reduceIte]
    have hw0 : w = 0#64 := hw.2 hd
    simp only [hw0, ↓reduceIte] at hiff
    exact fun heq => hnot (hiff.mpr heq)

private theorem not_evalBoolNode_implies {prob : SundanceProb}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (M : Model (probToSig prob)) (ρ : VarEnv M)
    {tid : TermId} {n : NodeRec} (hn : prob.nodes[tid.toNat]? = some n)
    (hop : n.op = NodeOp.implies.toUInt16) (har : n.ar = .inline2)
    (hnot : ¬ evalBoolNode (probToDag prob) M ρ tid) :
    evalBoolNode (probToDag prob) M ρ n.a0 ∧ ¬ evalBoolNode (probToDag prob) M ρ n.a1 := by
  rw [evalBoolNode_implies_iff hwf htyp M ρ hn hop har] at hnot
  unfold Cpc.SmtLib2.Ops.Core.smtImp at hnot
  exact ⟨Classical.byContradiction fun hna => hnot fun ha => absurd ha hna,
         fun hb => hnot fun _ => hb⟩

private theorem wp_let_and_cmp_eq_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a mask b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : (a &&& mask) = b → wp Γ Q X eT m)
    (hF : (a &&& mask) ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (Arg.var a, Arg.imm mask, ())) fun ⟨v, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var v, Arg.imm b, ()))
        fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  simp only [wp]
  exact wp_let_cmp_eq_imm_split hT hF

private theorem wp_let_lshr_cmp_eq_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : (a >>> (16 : Nat)) = b → wp Γ Q X eT m)
    (hF : (a >>> (16 : Nat)) ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (Arg.var a, Arg.imm 16, ())) fun ⟨v, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var v, Arg.imm b, ()))
        fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

/-- `sc_arr_justify_eq` satisfies `scArrJustifyEqSpec`. -/
public theorem sc_arr_justify_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hLitEq : Γ.Has "sc_arr_lit_justifies_eq" scArrLitJustifiesEqSpec) :
    ∀ xs m Q X, scArrJustifyEqSpec xs m Q X → Func.wp Γ sc_arr_justify_eq_body xs m Q X := by
  rintro ⟨statePtr, soff, t1, t2, isDiseq, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     stepIdx, step, R, hst, hinv, htyp, hstepIdx, hstep0, hconclLt, hsoffEq, hm, hQ⟩
  subst hst; unfold Func.wp sc_arr_justify_eq_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm; clear hm
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  have hstepB := hcv.step_bound
  have hstepLt : stepIdx < cert.steps.size := by
    cases Nat.lt_or_ge stepIdx cert.steps.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hstep0; cases hstep0
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
  obtain ⟨step', hstep', hwEnd, _, _, hconclW, hnpW, _, hpremSz, _, hpremW, _, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  rw [hstep0, Option.some.injEq] at hstep'; subst step'
  sym =>
    fsteps_nogrp; fcall hProbSec; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
        (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
      generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      rw [hgn] at hnoEq; rw [hgp] at hpoEq; clear hgn hgp
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hconclE := rd32Bv64_u32_of_off (soff + 4) (by bv_omega) hconclW
      have hnpE := rd32Bv64_u32_of_off (soff + 8) (by bv_omega) hnpW
      generalize hgc : rd32Bv64 certBytes (soff + 4).toNat = conclBv
      generalize hgnp : rd32Bv64 certBytes (soff + 8).toNat = npBv
      rw [hgc] at hconclE; rw [hgnp] at hnpE; clear hgc hgnp
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (p, ()) ml => ml = mem ∧ p.toNat ≤ step.hdr.nPrem.toNat)
        (fun (p, ()) _ => step.hdr.nPrem.toNat - p.toNat) ?_ ?_
    · ftactic => rintro J hJ
      fsteps
      tactic => exact ⟨rfl, by bv_omega⟩
    · ftactic =>
        rintro J ⟨p, ⟨⟩⟩ ml ⟨rfl, hpLe⟩ ih
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · ftactic =>
          have hpLt : p.toNat < step.hdr.nPrem.toNat := by bv_omega
          have hpidW := hpremW p.toNat hpLt
        fcall hRd32
        ftactic =>
          have hpidE := rd32Bv64_eq_rd32Bs_of_off certBytes (soff + (4 + p) * 4)
            (cert.hdr.layout.stepOff +
              4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
              4 * (4 + p.toNat)) (by bv_omega)
          generalize hgpid : rd32Bv64 certBytes (soff + (4 + p) * 4).toNat = pidBv
          rw [hgpid] at hpidE; clear hgpid
          have hpidLtS : pidBv.toNat < stepIdx := by
            have hpm : step.prems[p.toNat]? = some (rd32Bs certBytes
                (cert.hdr.layout.stepOff +
                  4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                  4 * (4 + p.toNat))) := by
              rw [show cert.hdr.layout.stepOff +
                  4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                  4 * (4 + p.toNat) =
                cert.hdr.layout.stepOff +
                  (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx + 4 + p.toNat) * 4
                    by omega]
              exact hpidW
            have hmem : (rd32Bs certBytes
                (cert.hdr.layout.stepOff +
                  4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                  4 * (4 + p.toNat))) ∈ step.prems.toList := by
              rw [Array.mem_toList_iff, Array.mem_iff_getElem]
              have hlt : p.toNat < step.prems.size := by omega
              refine ⟨p.toNat, hlt, ?_⟩
              rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hpm; exact hpm
            have := (hcdag.2.2.1 stepIdx hstepLt step hstep0).2.2 _ hmem
            omega
          have hpidLtF : pidBv.toNat < factTerms.length := by omega
        fsteps_nogrp
        ftactic =>
          have hpidIdx : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by bv_omega
          have hftEq : (BitVec.setWidth 64
              (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat =
              (factTerms.getD pidBv.toNat 0xFFFFFFFF#32).toNat := by
            have hlt32 : (factTerms[pidBv.toNat]'hpidLtF).toNat < 2 ^ 64 :=
              Nat.lt_trans (BitVec.isLt _) (by decide)
            simp only [hpidIdx, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpidLtF, Option.getD_some]
          generalize hgft : BitVec.setWidth 64
            (factTerms[(pidBv * 4#64).toNat / 4]'(by omega)) = ftidBv
          rw [hgft] at hftEq; clear hgft
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        · ftactic => rintro _ _
          fsteps_nogrp
          · tactic =>
              have hpn : (p + 1).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = _; omega
              omega
          · tactic =>
              have hpn : (p + 1).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = _; omega
              exact ⟨rfl, by omega⟩
        · ftactic => rintro Jif hJif
          fsteps_nogrp
          · ftactic =>
              have hftidLt : ftidBv.toNat < prob.nodes.size := by bv_omega
            fcall hLitEq; rename_i rcE hrcE01 hrcEOk; fsteps_nogrp
            · tactic =>
                refine hQ 1#64 (Or.inr rfl) fun _ M hM hF _ => ?_
                have hrawNe : factTerms.getD pidBv.toNat 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
                  intro hEq; have := congrArg BitVec.toNat hEq
                  change _ = 0xFFFFFFFF at this; bv_omega
                have hhold := hF pidBv.toNat hpidLtS hrawNe (by rw [← hftEq]; exact hftidLt)
                have hEqU : UInt32.ofNat ftidBv.toNat =
                    UInt32.ofBitVec (factTerms.getD pidBv.toNat 0xFFFFFFFF#32) := by
                  apply u32_eq_of_toNat
                  rw [u32_ofNat_toNat (by omega), hftEq]; rfl
                rw [← hEqU] at hhold
                exact (hrcEOk (by assumption) M (defaultVarEnv M)).mp hhold
            · tactic => exact trivial
          all_goals tactic => exact trivial
      · ftactic =>
          clear hProbSec hstepIdx hftLen hftLt30 hwEnd hconclW hnpW hpremSz hpremW hnpE hnpn
          refine wp_join_grp_mem
            (fun (w, ()) => (isDiseq = 0#64 → w = 1#64) ∧ (isDiseq ≠ 0#64 → w = 0#64)) ?_ ?_
        · ftactic =>
            rintro ⟨wantBv, ⟨⟩⟩ ⟨hwant0, hwant1⟩
            obtain ⟨nc0, hnc0, hnc0a0, hnc0a1, hnc0op, hnc0ar, _⟩ :=
              hpv.node_get step.hdr.concl.toNat hconclLt
          fsteps_nogrp; fcall hRd32; fsteps_nogrp
          ftactic =>
            have hop0E := rd32Bv64_u16_of_off (nodeOff + conclBv * 16 + 8) (by bv_omega) hnc0op
            have har0E := rd32Bv64_hi16_u16_of_off (nodeOff + conclBv * 16 + 8) (by bv_omega) hnc0ar
            generalize hgcw : rd32Bv64 probBytes (nodeOff + conclBv * 16 + 8).toNat = cw2Bv
            rw [hgcw] at hop0E har0E; clear hgcw
            refine wp_join_grp_mem
              (fun (cur0, ()) => ArrCur0Inv prob step.hdr.concl cur0) ?_ ?_
          · ftactic =>
              rintro ⟨cur0, ⟨⟩⟩ ⟨hcur0Lt, hcur0Not⟩
              refine wp_loop_inv (ts := [i64, i64])
                (ArrJustifyOrInv prob step.hdr.concl ml)
                (fun (_, b, ()) _ => b.toNat) ?_ ?_
            · ftactic => rintro J2 hJ2
              fsteps
              tactic => exact ⟨rfl, hcur0Lt, hcur0Not⟩
            · ftactic =>
                rintro J2 ⟨cur, budget, ⟨⟩⟩ ml2 ⟨hml2, hcurLt, hcurNot⟩ ih2
                subst hml2; dsimp at hcurLt hcurNot
                try dsimp only [Blocks.get]
              fsteps_nogrp
              · ftactic =>
                  have hbPos : 0 < budget.toNat := by bv_omega
                fcall hLitEq; rename_i rcC hrcC01 hrcCOk; fsteps_nogrp
                · tactic =>
                    exact hQ 1#64 (Or.inr rfl) fun _ M _ _ hnc =>
                      arrJustify_from_neg_lit ⟨hwant0, hwant1⟩ (hcurNot M hnc)
                        (hrcCOk (by assumption) M (defaultVarEnv M))
                · ftactic =>
                    obtain ⟨nc, hnc, hnca0, hnca1, hncop, hncar, _⟩ :=
                      hpv.node_get cur.toNat hcurLt
                  fcall hRd32
                  ftactic =>
                    have hopE := rd32Bv64_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncop
                    have harE := rd32Bv64_hi16_u16_of_off (nodeOff + cur * 16 + 8)
                      (by bv_omega) hncar
                    generalize hgw : rd32Bv64 probBytes (nodeOff + cur * 16 + 8).toNat = w2Bv
                    rw [hgw] at hopE harE; clear hgw
                  fsteps_nogrp
                  · tactic => exact hret0
                  · ftactic =>
                      have hoOr : nc.op = NodeOp.or.toUInt16 :=
                        u16_eq_of_toNat (by change nc.op.toNat = 10; bv_omega)
                      have har2 : nc.ar = .inline2 :=
                        arityCode_eq_inline2_of_shr16 harE (by assumption)
                      have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
                    fcall hRd32
                    ftactic =>
                      have hl0E := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnca0
                      generalize hgl0 : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = l0Bv
                      rw [hgl0] at hl0E; clear hgl0
                    fcall hLitEq; rename_i rc0 hrc001 hrc0Ok; fsteps_nogrp
                    · tactic =>
                        refine hQ 1#64 (Or.inr rfl) fun _ M _ _ hncM => ?_
                        have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat :=
                          u32_ofNat_toNat (by omega)
                        have ⟨hnl0, _⟩ := not_evalBoolNode_or_inline2 hwf htyp M (defaultVarEnv M)
                          (by rwa [hcurU]) hoOr har2 (hcurNot M hncM)
                        have hl0U : UInt32.ofNat l0Bv.toNat = nc.a0 :=
                          u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hl0E])
                        rw [← hl0U] at hnl0
                        exact arrJustify_from_neg_lit ⟨hwant0, hwant1⟩ hnl0
                          (hrc0Ok (by assumption) M (defaultVarEnv M))
                    · fcall hRd32
                      ftactic =>
                        have hl1E := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4)
                          (by bv_omega) hnca1
                        generalize hgl1 : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = l1Bv
                        rw [hgl1] at hl1E; clear hgl1
                      fsteps_nogrp
                      · tactic =>
                          have hbm : (budget - 1).toNat = budget.toNat - 1 := by bv_omega
                          omega
                      · tactic =>
                          refine ⟨rfl, by dsimp; omega, fun M hncM => ?_⟩
                          dsimp
                          have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat :=
                            u32_ofNat_toNat (n := cur.toNat) (by omega)
                          have ⟨_, hnl1⟩ := not_evalBoolNode_or_inline2 hwf htyp M (defaultVarEnv M)
                            (by rwa [hcurU]) hoOr har2 (hcurNot M hncM)
                          have hl1U : UInt32.ofNat l1Bv.toNat = nc.a1 :=
                            u32_eq_of_toNat (by
                              rw [u32_ofNat_toNat (n := l1Bv.toNat) (by omega), hl1E])
                          rwa [hl1U]
                  · ftactic =>
                      have hoOr : nc.op = NodeOp.or.toUInt16 :=
                        u16_eq_of_toNat (by change nc.op.toNat = 10; bv_omega)
                      have harP : nc.ar = .pooled :=
                        arityCode_eq_pooled_of_shr16 harE (by assumption)
                      have hpb := pool_bound_of_typed_pooled htyp hcurLt hnc harP
                    fcall hRd32; fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have hpoE := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnca0
                      have hlnE := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4) (by bv_omega) hnca1
                      generalize hgpo : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = poBv
                      generalize hgln : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = lenBv
                      rw [hgpo] at hpoE; rw [hgln] at hlnE; clear hgpo hgln
                      refine wp_loop_inv (ts := [i64])
                        (fun (k, ()) ml => ml = ml2 ∧ k.toNat ≤ nc.a1.toNat)
                        (fun (k, ()) _ => nc.a1.toNat - k.toNat) ?_ ?_
                    · ftactic => rintro Jk hJk
                      fsteps
                      tactic => exact ⟨rfl, by bv_omega⟩
                    · ftactic =>
                        rintro Jk ⟨k, ⟨⟩⟩ ml3 ⟨rfl, hkLe⟩ ihK
                        try dsimp only [Blocks.get]
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt : k.toNat < nc.a1.toNat := by bv_omega
                          have hpk := hpv.pool_get (nc.a0.toNat + k.toNat) (by omega)
                        fcall hRd32
                        ftactic =>
                          have hlkR := rd32Bv64_eq_rd32Bs_of_off probBytes
                            (poolOff + (poBv + k) * 4)
                            (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat)) (by bv_omega)
                          generalize hglk : rd32Bv64 probBytes (poolOff + (poBv + k) * 4).toNat =
                            lkBv
                          rw [hglk] at hlkR; clear hglk
                          have hlkLt : lkBv.toNat < prob.nodes.size := by
                            have hlt := pooled_child_lt hwf hcurLt hnc harP
                              (by rw [hoOr]; decide) (by rw [hoOr]; decide) hpb hkLt hpk
                            omega
                        fcall hLitEq; rename_i rcK hrcK01 hrcKOk; fsteps_nogrp
                        · tactic =>
                            refine hQ 1#64 (Or.inr rfl) fun _ M _ _ hncM => ?_
                            have hcurU : (UInt32.ofNat cur.toNat).toNat = cur.toNat :=
                              u32_ofNat_toNat (by omega)
                            have hnpk := not_evalBoolNode_or_pooled hwf htyp M (defaultVarEnv M)
                              (by rwa [hcurU]) hoOr harP (hcurNot M hncM) k.toNat hkLt _ hpk
                            have hlkU : UInt32.ofNat lkBv.toNat =
                                rd32Bs probBytes
                                  (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat)) :=
                              u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hlkR])
                            rw [← hlkU] at hnpk
                            exact arrJustify_from_neg_lit ⟨hwant0, hwant1⟩ hnpk
                              (hrcKOk (by assumption) M (defaultVarEnv M))
                        · tactic =>
                            have hkn : (k + 1).toNat = k.toNat + 1 := by
                              rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                            omega
                        · tactic =>
                            have hkn : (k + 1).toNat = k.toNat + 1 := by
                              rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                            exact ⟨rfl, by omega⟩
                      · tactic => exact hret0
                  · tactic => exact hret0
              · tactic => exact hret0
          · ftactic =>
              rintro Jimp hJimp
              refine wp_let_and_cmp_eq_split (fun hop12 => ?_) (fun _ => ?_)
              · refine wp_let_lshr_cmp_eq_split (fun har2raw => ?_) (fun _ => ?_)
                · have hoImp : nc0.op = NodeOp.implies.toUInt16 :=
                    u16_eq_of_toNat (by change nc0.op.toNat = 12; bv_omega)
                  have harImp : nc0.ar = .inline2 :=
                    arityCode_eq_inline2_of_shr16 har0E har2raw
                  have ⟨hhypLt, hrhsLt⟩ := inline2_children_lt hwf hconclLt hnc0 harImp
                  sym =>
                    fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have hhypE := rd32Bv64_u32_of_off (nodeOff + conclBv * 16)
                        (by bv_omega) hnc0a0
                      generalize hghyp : rd32Bv64 probBytes (nodeOff + conclBv * 16).toNat = hypBv
                      rw [hghyp] at hhypE; clear hghyp
                    fcall hLitEq; rename_i rcH hrcH01 hrcHOk; fsteps_nogrp
                    · tactic =>
                        refine hQ 1#64 (Or.inr rfl) fun _ M _ _ hncM => ?_
                        have ⟨hhypHold, _⟩ := not_evalBoolNode_implies hwf htyp M (defaultVarEnv M)
                          hnc0 hoImp harImp hncM
                        have hhypU : UInt32.ofNat hypBv.toNat = nc0.a0 :=
                          u32_eq_of_toNat (by
                            rw [u32_ofNat_toNat (n := hypBv.toNat) (by omega), hhypE])
                        rw [← hhypU] at hhypHold
                        exact (hrcHOk (by bv_omega) M (defaultVarEnv M)).mp hhypHold
                    · fsteps_nogrp; fcall hRd32
                      tactic =>
                        simp only [wp]; dsimp [vals, Arg.val]; apply hJimp; dsimp
                        have ho : (((nodeOff.toNat +
                            conclBv.toNat * 16 % 18446744073709551616) %
                            18446744073709551616 + 4) % 18446744073709551616) =
                            prob.hdr.layout.nodeOff + 16 * step.hdr.concl.toNat + 4 := by omega
                        rw [ho]
                        have hrhsEq : (rd32Bv64 probBytes
                            (prob.hdr.layout.nodeOff + 16 * step.hdr.concl.toNat + 4)).toNat =
                            nc0.a1.toNat := by
                          rw [rd32Bv64_toNat, ← hnc0a1]
                        refine ⟨by omega, fun M hncM => ?_⟩
                        have ⟨_, hnrhs⟩ := not_evalBoolNode_implies hwf htyp M (defaultVarEnv M)
                          hnc0 hoImp harImp hncM
                        have hrhsU : UInt32.ofNat (rd32Bv64 probBytes
                            (prob.hdr.layout.nodeOff + 16 * step.hdr.concl.toNat + 4)).toNat =
                            nc0.a1 :=
                          u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hrhsEq])
                        rwa [hrhsU]
                · simp only [wp]; dsimp [vals, Arg.val]; apply hJimp; dsimp
                  refine ⟨by omega, fun M hncM => ?_⟩
                  have hcU : UInt32.ofNat conclBv.toNat = step.hdr.concl :=
                    u32_eq_of_toNat (by
                      rw [u32_ofNat_toNat (n := conclBv.toNat) (by omega), hconclE])
                  rwa [hcU]
              · simp only [wp]; dsimp [vals, Arg.val]; apply hJimp; dsimp
                refine ⟨by omega, fun M hncM => ?_⟩
                have hcU : UInt32.ofNat conclBv.toNat = step.hdr.concl :=
                  u32_eq_of_toNat (by
                    rw [u32_ofNat_toNat (n := conclBv.toNat) (by omega), hconclE])
                rwa [hcU]
        · ftactic =>
            rintro Jw hJw
            refine wp_let_cmp_eq_imm_split
              (fun h0 => by
                dsimp at h0; simp only [wp]; dsimp [vals, Arg.val]
                exact hJw _ ⟨fun _ => rfl, fun h => absurd h0 h⟩)
              (fun hne => by
                dsimp at hne; simp only [wp]; dsimp [vals, Arg.val]
                exact hJw _ ⟨fun h => absurd h hne, fun _ => rfl⟩)

/-- `sc_arr_eq_or_just` satisfies `scArrEqOrJustSpec`. -/
public theorem sc_arr_eq_or_just_wp (Γ : Env)
    (hJust : Γ.Has "sc_arr_justify_eq" scArrJustifyEqSpec) :
    ∀ xs m Q X, scArrEqOrJustSpec xs m Q X → Func.wp Γ sc_arr_eq_or_just_body xs m Q X := by
  rintro ⟨statePtr, soff, t1, t2, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     stepIdx, step, R, hst, hinv, htyp, hstepIdx, hstep0, hconclLt, hsoffEq, hm, hQ⟩
  subst hst; unfold Func.wp sc_arr_eq_or_just_body
  refine wp_let_cmp_eq_split
    (fun heq => by
      dsimp at heq; simp only [wp]
      exact hQ 1#64 (Or.inr rfl) fun _ _ _ _ _ => by rw [heq])
    (fun _ => ?_)
  simp only [wp]
  exact ⟨fun r m' => Q r m', X,
    hJust _ mem _ X ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
      stepIdx, step, R, rfl, hinv, htyp, hstepIdx, hstep0, hconclLt, hsoffEq, hm,
      fun rc h01 hok => hQ rc h01 fun h1 M hM hF hnc => by simpa using hok h1 M hM hF hnc⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. Read-Only Candidate Scanners (`sc_arr_find_pos_eq`, `sc_arr_try_*`, `sc_arr_find_*`) -/

/-- `sc_arr_find_pos_eq` satisfies `scArrProbScan4Spec`. -/
public theorem sc_arr_find_pos_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scArrProbScan4Spec xs m Q X → Func.wp Γ sc_arr_find_pos_eq_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, concl, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnoEq, hpoEq, hconclLt, hQ⟩
  unfold Func.wp sc_arr_find_pos_eq_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound
  obtain ⟨nc0, hnc0, _, hnc0a1, hnc0op, hnc0ar, _⟩ := hpv.node_get concl.toNat hconclLt
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      have hop0E := rd32Bv64_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hnc0op
      have har0E := rd32Bv64_hi16_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hnc0ar
      generalize hgcw : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = cw2Bv
      rw [hgcw] at hop0E har0E; clear hgcw
      refine wp_join_grp_mem (fun (cur0, ()) => cur0.toNat < prob.nodes.size) ?_ ?_
    · ftactic =>
        rintro ⟨cur0, ⟨⟩⟩ hcur0Lt
        refine wp_loop_inv (ts := [i64, i64])
          (fun (cur, _, ()) ml => ml = mem ∧ cur.toNat < prob.nodes.size)
          (fun (_, b, ()) _ => b.toNat) ?_ ?_
      · ftactic => rintro J hJ
        fsteps
        tactic => exact ⟨rfl, hcur0Lt⟩
      · ftactic =>
          rintro J ⟨cur, budget, ⟨⟩⟩ ml ⟨rfl, hcurLt⟩ ih
          try dsimp only [Blocks.get]
        fsteps_nogrp
        ftactic =>
          have hbPos : 0 < budget.toNat := by bv_omega
          obtain ⟨nc, hnc, hnca0, hnca1, hncop, hncar, _⟩ := hpv.node_get cur.toNat hcurLt
        fsteps_nogrp; fcall hRd32; fsteps_nogrp
        ftactic =>
          have hopE := rd32Bv64_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncop
          have harE := rd32Bv64_hi16_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncar
          generalize hgw : rd32Bv64 probBytes (nodeOff + cur * 16 + 8).toNat = w2Bv
          rw [hgw] at hopE harE; clear hgw
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        · ftactic => rintro _ _
          fsteps_nogrp
          · ftactic =>
              have hoOr : nc.op = NodeOp.or.toUInt16 :=
                u16_eq_of_toNat (by change nc.op.toNat = 10; bv_omega)
              have har2 : nc.ar = .inline2 :=
                arityCode_eq_inline2_of_shr16 harE (by assumption)
              have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
            fsteps_nogrp; fcall hRd32
            ftactic =>
              have hl0E := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnca0
              generalize hgl0 : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = l0Bv
              rw [hgl0] at hl0E; clear hgl0
            fsteps_nogrp; fcall hRd32; fsteps_nogrp
            ftactic => refine wp_join_grp_mem (fun _ => True) ?_ ?_
            · ftactic => rintro _ _
              fsteps_nogrp; fcall hRd32; fsteps_nogrp
              · tactic =>
                  have hbm : (budget - 1).toNat = budget.toNat - 1 := by bv_omega
                  omega
              · tactic =>
                  have hl1E := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4) (by bv_omega) hnca1
                  exact ⟨rfl, by omega⟩
            · ftactic => rintro _ _
              fsteps
              all_goals tactic => first | exact hQ _ | exact trivial
          · ftactic =>
              have hoOr : nc.op = NodeOp.or.toUInt16 :=
                u16_eq_of_toNat (by change nc.op.toNat = 10; bv_omega)
              have harP : nc.ar = .pooled :=
                arityCode_eq_pooled_of_shr16 harE (by assumption)
              have hpb := pool_bound_of_typed_pooled htyp hcurLt hnc harP
            fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
            ftactic =>
              have hpoE := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnca0
              have hlnE := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4) (by bv_omega) hnca1
              generalize hgpo : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = poBv
              generalize hgln : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = lenBv
              rw [hgpo] at hpoE; rw [hgln] at hlnE; clear hgpo hgln
              refine wp_loop_inv (ts := [i64])
                (fun (k, ()) ml2 => ml2 = ml ∧ k.toNat ≤ nc.a1.toNat)
                (fun (k, ()) _ => nc.a1.toNat - k.toNat) ?_ ?_
            · ftactic => rintro Jk hJk
              fsteps
              tactic => exact ⟨rfl, by bv_omega⟩
            · ftactic =>
                rintro Jk ⟨k, ⟨⟩⟩ ml2 ⟨rfl, hkLe⟩ ihK
                try dsimp only [Blocks.get]
              fsteps_nogrp
              ftactic =>
                have hkLt : k.toNat < nc.a1.toNat := by bv_omega
                have hpk := hpv.pool_get (nc.a0.toNat + k.toNat) (by omega)
              fsteps_nogrp; fcall hRd32
              ftactic =>
                have hlkR := rd32Bv64_eq_rd32Bs_of_off probBytes
                  (poolOff + (poBv + k) * 4)
                  (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat)) (by bv_omega)
                generalize hglk : rd32Bv64 probBytes (poolOff + (poBv + k) * 4).toNat = lkBv
                rw [hglk] at hlkR; clear hglk
                have hlkLt : lkBv.toNat < prob.nodes.size := by
                  have hlt := pooled_child_lt hwf hcurLt hnc harP
                    (by rw [hoOr]; decide) (by rw [hoOr]; decide) hpb hkLt hpk
                  omega
              fsteps_nogrp; fcall hRd32; fsteps_nogrp
              ftactic => refine wp_join_grp_mem (fun _ => True) ?_ ?_
              · ftactic => rintro _ _
                fsteps_nogrp
                · tactic =>
                    have : (k + 1).toNat = k.toNat + 1 := by
                      rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                    omega
                · tactic =>
                    have : (k + 1).toNat = k.toNat + 1 := by
                      rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                    exact ⟨rfl, by omega⟩
              · ftactic => rintro _ _
                fsteps
                all_goals tactic => first | exact hQ _ | exact trivial
        · ftactic => rintro _ _
          fsteps
          all_goals tactic => first | exact hQ _ | exact trivial
    · ftactic => rintro Jimp hJimp
      fsteps_nogrp
      · ftactic =>
          have harImp : nc0.ar = .inline2 :=
            arityCode_eq_inline2_of_shr16 har0E (by assumption)
          have ⟨_, hrhsLt⟩ := inline2_children_lt hwf hconclLt hnc0 harImp
        fsteps_nogrp; fcall hRd32; fsteps_nogrp
        tactic =>
          have hrhsE := rd32Bv64_u32_of_off (nodeOff + concl * 16 + 4) (by bv_omega) hnc0a1
          omega
      · tactic => exact hconclLt
      · tactic => exact hconclLt

/-- `sc_arr_match_row2_dir` satisfies `scArrMatchRow2DirSpec`. -/
public theorem sc_arr_match_row2_dir_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scArrMatchRow2DirSpec xs m Q X →
      Func.wp Γ sc_arr_match_row2_dir_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, wTid, rTid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnoEq, hpoEq, hwLt, hrLt, hQ⟩
  unfold Func.wp sc_arr_match_row2_dir_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound
  have hnnLt := hpv.nNodes_lt
  obtain ⟨wn, hwn, hwa0, hwa1, hwop, hwar, _⟩ := hpv.node_get wTid.toNat hwLt
  sym =>
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hwopE := rd32Bv64_u16_of_off (nodeOff + wTid * 16 + 8) (by bv_omega) hwop
      have hwarE := rd32Bv64_hi16_u16_of_off (nodeOff + wTid * 16 + 8) (by bv_omega) hwar
      generalize hgww : rd32Bv64 probBytes (nodeOff + wTid * 16 + 8).toNat = ww2Bv
      rw [hgww] at hwopE hwarE; clear hgww
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · ftactic =>
        have hwOp : wn.op = NodeOp.arraySelect.toUInt16 :=
          u16_eq_of_toNat (by change wn.op.toNat = 0x0080; bv_omega)
        have hwAr : wn.ar = .inline2 := arityCode_eq_inline2_of_shr16 hwarE (by assumption)
        have ⟨hstLt, hjLt⟩ := inline2_children_lt hwf hwLt hwn hwAr
      fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        have hstE := rd32Bv64_u32_of_off (nodeOff + wTid * 16) (by bv_omega) hwa0
        have hjE := rd32Bv64_u32_of_off (nodeOff + wTid * 16 + 4) (by bv_omega) hwa1
        generalize hgst : rd32Bv64 probBytes (nodeOff + wTid * 16).toNat = stBv
        generalize hgj : rd32Bv64 probBytes (nodeOff + wTid * 16 + 4).toNat = jBv
        rw [hgst] at hstE; rw [hgj] at hjE; clear hgst hgj
        have hstSz : stBv.toNat < prob.nodes.size := by omega
        obtain ⟨sn, hsn, hsa0, hsa1, hsop, hsar, _⟩ := hpv.node_get stBv.toNat hstSz
      fsteps_nogrp; fcall hRd32
      ftactic =>
        have hsopE := rd32Bv64_u16_of_off (nodeOff + stBv * 16 + 8) (by bv_omega) hsop
        have hsarE := rd32Bv64_hi16_u16_of_off (nodeOff + stBv * 16 + 8) (by bv_omega) hsar
        generalize hgsw : rd32Bv64 probBytes (nodeOff + stBv * 16 + 8).toNat = sw2Bv
        rw [hgsw] at hsopE hsarE; clear hgsw
      fsteps_nogrp
      · tactic => exact hret0
      · tactic => exact hret0
      · fsteps_nogrp; fcall hRd32
        ftactic =>
          have hsa1E := rd32Bv64_u32_of_off (nodeOff + stBv * 16 + 4) (by bv_omega) hsa1
          generalize hgsa1 : rd32Bv64 probBytes (nodeOff + stBv * 16 + 4).toNat = sa1Bv
          rw [hgsa1] at hsa1E; clear hgsa1
        fsteps_nogrp
        · tactic => exact hret0
        · ftactic =>
            have hsOp : sn.op = NodeOp.arrayStore.toUInt16 :=
              u16_eq_of_toNat (by change sn.op.toNat = 0x0081; bv_omega)
            have hsAr : sn.ar = .pooled := arityCode_eq_pooled_of_shr16 hsarE (by assumption)
            have hsa3 : sn.a1.toNat = 3 := by bv_omega
            have hpb := pool_bound_of_typed_pooled htyp hstSz hsn hsAr
            have hp0 := hpv.pool_get sn.a0.toNat (by omega)
            have hp1 := hpv.pool_get (sn.a0.toNat + 1) (by omega)
            have hp2 := hpv.pool_get (sn.a0.toNat + 2) (by omega)
          fsteps_nogrp; fcall hRd32
          ftactic =>
            have hspoE := rd32Bv64_u32_of_off (nodeOff + stBv * 16) (by bv_omega) hsa0
            generalize hgspo : rd32Bv64 probBytes (nodeOff + stBv * 16).toNat = spoBv
            rw [hgspo] at hspoE; clear hgspo
          fsteps_nogrp; fcall hRd32
          ftactic =>
            have hbaE := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + spoBv * 4)
              (prob.hdr.layout.poolOff + 4 * sn.a0.toNat) (by bv_omega)
            generalize hgba : rd32Bv64 probBytes (poolOff + spoBv * 4).toNat = baBv
            rw [hgba] at hbaE; clear hgba
            obtain ⟨rn, hrn, hra0, hra1, hrop, hrar, _⟩ := hpv.node_get rTid.toNat hrLt
          fsteps_nogrp; fcall hRd32
          ftactic =>
            have hropE := rd32Bv64_u16_of_off (nodeOff + rTid * 16 + 8) (by bv_omega) hrop
            have hrarE := rd32Bv64_hi16_u16_of_off (nodeOff + rTid * 16 + 8) (by bv_omega) hrar
            generalize hgrw : rd32Bv64 probBytes (nodeOff + rTid * 16 + 8).toNat = rw2Bv
            rw [hgrw] at hropE hrarE; clear hgrw
          fsteps_nogrp
          · tactic => exact hret0
          · tactic => exact hret0
          · ftactic =>
              have hrOp : rn.op = NodeOp.arraySelect.toUInt16 :=
                u16_eq_of_toNat (by change rn.op.toNat = 0x0080; bv_omega)
              have hrAr : rn.ar = .inline2 := arityCode_eq_inline2_of_shr16 hrarE (by assumption)
            fsteps_nogrp; fcall hRd32
            ftactic =>
              have hra0E := rd32Bv64_u32_of_off (nodeOff + rTid * 16) (by bv_omega) hra0
              generalize hgra0 : rd32Bv64 probBytes (nodeOff + rTid * 16).toNat = ra0Bv
              rw [hgra0] at hra0E; clear hgra0
            fsteps_nogrp
            · fcall hRd32
              ftactic =>
                have hra1E := rd32Bv64_u32_of_off (nodeOff + rTid * 16 + 4) (by bv_omega) hra1
                generalize hgra1 : rd32Bv64 probBytes (nodeOff + rTid * 16 + 4).toNat = ra1Bv
                rw [hgra1] at hra1E; clear hgra1
              fsteps_nogrp
              · tactic =>
                  refine hQ 1#64 (Or.inr rfl) fun _ => ?_
                  have hsnEq : prob.nodes[wn.a0.toNat]? = some sn := by rwa [← hstE]
                  refine ⟨wn, sn, _, _, _, hwn, hwOp, hwAr, hsnEq, hsOp, hsAr, hsa3,
                    hp0, hp1, hp2, rn, ?_, hrOp, hrAr, ?_, ?_⟩
                  · rwa [u32_ofNat_toNat (by omega)]
                  · exact u32_eq_of_toNat (by bv_omega)
                  · exact u32_eq_of_toNat (by bv_omega)
              · tactic => exact hret0
            · tactic => exact hret0

/-- `sc_arr_try_row2_lit` satisfies `scArrProbScan4Spec`. -/
public theorem sc_arr_try_row2_lit_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hUnwrap : Γ.Has "sc_arr_unwrap_not" scArrUnwrapNotSpec)
    (hMatch : Γ.Has "sc_arr_match_row2_dir" scArrMatchRow2DirSpec) :
    ∀ xs m Q X, scArrProbScan4Spec xs m Q X →
      Func.wp Γ sc_arr_try_row2_lit_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, litTid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnoEq, hpoEq, hlitLt, hQ⟩
  unfold Func.wp sc_arr_try_row2_lit_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hnodeB := hpv.node_bound
  sym =>
    fcall hUnwrap; rename_i inner hinner
    ftactic =>
      refine wp_join_grp_mem (fun (atom, ()) => atom.toNat < prob.nodes.size) ?_ ?_
    · ftactic =>
        rintro ⟨atom, ⟨⟩⟩ hatomLt
        obtain ⟨an, han, ha0, ha1, haop, haar, _⟩ := hpv.node_get atom.toNat hatomLt
      fsteps_nogrp; fcall hRd32; fsteps_nogrp
      ftactic =>
        have hopE := rd32Bv64_u16_of_off (nodeOff + atom * 16 + 8) (by bv_omega) haop
        have harE := rd32Bv64_hi16_u16_of_off (nodeOff + atom * 16 + 8) (by bv_omega) haar
        generalize hgw : rd32Bv64 probBytes (nodeOff + atom * 16 + 8).toNat = w2Bv
        rw [hgw] at hopE harE; clear hgw
        refine wp_join_grp_mem (fun _ => True) ?_ ?_
      · ftactic => rintro _ _
        fsteps_nogrp
        ftactic =>
          have har2 : an.ar = .inline2 := arityCode_eq_inline2_of_shr16 harE (by assumption)
          have ⟨hxLt, hyLt⟩ := inline2_children_lt hwf hatomLt han har2
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hxE := rd32Bv64_u32_of_off (nodeOff + atom * 16) (by bv_omega) ha0
          have hyE := rd32Bv64_u32_of_off (nodeOff + atom * 16 + 4) (by bv_omega) ha1
          generalize hgx : rd32Bv64 probBytes (nodeOff + atom * 16).toNat = xBv
          generalize hgy : rd32Bv64 probBytes (nodeOff + atom * 16 + 4).toNat = yBv
          rw [hgx] at hxE; rw [hgy] at hyE; clear hgx hgy
          have hxSz : xBv.toNat < prob.nodes.size := by omega
          have hySz : yBv.toNat < prob.nodes.size := by omega
        fcall hMatch; fsteps_nogrp; fcall hMatch; fsteps_nogrp
      · ftactic => rintro Jop hJop
        fsteps
        all_goals tactic => first | exact hQ _ | exact trivial
    · ftactic => rintro Jat hJat
      fsteps_nogrp
      · tactic =>
          obtain ⟨_, _, _, _, h1, h2⟩ := hinner (by assumption)
          omega
      · tactic => exact hlitLt

/-- `sc_arr_find_row2_cand` satisfies `scArrFindRow2CandSpec`. -/
public theorem sc_arr_find_row2_cand_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hTry : Γ.Has "sc_arr_try_row2_lit" scArrProbScan4Spec) :
    ∀ xs m Q X, scArrFindRow2CandSpec xs m Q X →
      Func.wp Γ sc_arr_find_row2_cand_body xs m Q X := by
  rintro ⟨statePtr, soff, concl, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     stepIdx, step, R, hst, hinv, htyp, hstepIdx, hstep0, hconclLt, hsoffEq, hm, hQ⟩
  subst hst; unfold Func.wp sc_arr_find_row2_cand_body
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm; clear hm
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hstepB := hcv.step_bound
  have hstepLt : stepIdx < cert.steps.size := by
    cases Nat.lt_or_ge stepIdx cert.steps.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hstep0; cases hstep0
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
  obtain ⟨step', hstep', hwEnd, _, _, _, hnpW, _, hpremSz, _, hpremW, _, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  rw [hstep0, Option.some.injEq] at hstep'; subst step'
  obtain ⟨nc0, hnc0, hnc0a0, hnc0a1, hnc0op, hnc0ar, _⟩ := hpv.node_get concl.toNat hconclLt
  sym =>
    fsteps_nogrp; fcall hProbSec; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
        (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
      generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      rw [hgn] at hnoEq; rw [hgp] at hpoEq; clear hgn hgp
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
    fcall hTry; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      have hop0E := rd32Bv64_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hnc0op
      have har0E := rd32Bv64_hi16_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hnc0ar
      generalize hgcw : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = cw2Bv
      rw [hgcw] at hop0E har0E; clear hgcw
      refine wp_join_grp_mem (fun (cur0, ()) => cur0.toNat < prob.nodes.size) ?_ ?_
    · ftactic =>
        rintro ⟨cur0, ⟨⟩⟩ hcur0Lt
        refine wp_loop_inv (ts := [i64, i64])
          (fun (cur, _, ()) ml => ml = mem ∧ cur.toNat < prob.nodes.size)
          (fun (_, b, ()) _ => b.toNat) ?_ ?_
      · ftactic => rintro J hJ
        fsteps
        tactic => exact ⟨rfl, hcur0Lt⟩
      · ftactic =>
          rintro J ⟨cur, budget, ⟨⟩⟩ ml ⟨rfl, hcurLt⟩ ih
          try dsimp only [Blocks.get]
        fsteps_nogrp
        · ftactic =>
            have hbPos : 0 < budget.toNat := by bv_omega
            obtain ⟨nc, hnc, hnca0, hnca1, hncop, hncar, _⟩ := hpv.node_get cur.toNat hcurLt
          fcall hTry; fsteps_nogrp; fcall hRd32
          ftactic =>
            have hopE := rd32Bv64_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncop
            have harE := rd32Bv64_hi16_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncar
            generalize hgw : rd32Bv64 probBytes (nodeOff + cur * 16 + 8).toNat = w2Bv
            rw [hgw] at hopE harE; clear hgw
            refine wp_join_grp_mem
              (fun (c', b', ()) => c'.toNat < prob.nodes.size ∧ b'.toNat < budget.toNat) ?_ ?_
          · ftactic => rintro ⟨c', b', ⟨⟩⟩ ⟨hc'Lt, hb'Lt⟩
            fsteps_nogrp
            · tactic => exact hb'Lt
            · tactic => exact ⟨rfl, hc'Lt⟩
          · ftactic => rintro Jbody hJbody
            fsteps_nogrp
            · tactic => exact ⟨hcurLt, hbPos⟩
            · ftactic =>
                refine wp_join_grp_mem
                  (fun (c', b', ()) => c'.toNat < prob.nodes.size ∧ b'.toNat < budget.toNat) ?_ ?_
              · ftactic => rintro ⟨c', b', ⟨⟩⟩ ⟨hc'Lt, hb'Lt⟩
                fsteps_nogrp
                tactic => exact ⟨hc'Lt, hb'Lt⟩
              · ftactic => rintro Jinner hJinner
                fsteps_nogrp
                · ftactic =>
                    have har2 : nc.ar = .inline2 :=
                      arityCode_eq_inline2_of_shr16 harE (by assumption)
                    have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hl0E := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnca0
                    generalize hgl0 : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = l0Bv
                    rw [hgl0] at hl0E; clear hgl0
                    have hl0Sz : l0Bv.toNat < prob.nodes.size := by omega
                  fcall hTry; fsteps_nogrp; fcall hRd32; fsteps_nogrp
                  tactic =>
                    have hl1E := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4) (by bv_omega) hnca1
                    have hbm : (budget - 1).toNat = budget.toNat - 1 := by bv_omega
                    exact ⟨by omega, by omega⟩
                · ftactic =>
                    refine wp_join_grp_mem (fun (b', ()) => b'.toNat < budget.toNat) ?_ ?_
                  · ftactic => rintro ⟨b', ⟨⟩⟩ hb'Lt
                    fsteps_nogrp
                    tactic => exact ⟨hcurLt, hb'Lt⟩
                  · ftactic => rintro Jpool hJpool
                    fsteps_nogrp
                    · ftactic =>
                        have hoOr : nc.op = NodeOp.or.toUInt16 :=
                          u16_eq_of_toNat (by change nc.op.toNat = 10; bv_omega)
                        have harP : nc.ar = .pooled :=
                          arityCode_eq_pooled_of_shr16 harE (by assumption)
                        have hpb := pool_bound_of_typed_pooled htyp hcurLt hnc harP
                      fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                      ftactic =>
                        have hpoE := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnca0
                        have hlnE := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4)
                          (by bv_omega) hnca1
                        generalize hgpo : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = poBv
                        generalize hgln : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = lenBv
                        rw [hgpo] at hpoE; rw [hgln] at hlnE; clear hgpo hgln
                        refine wp_loop_inv (ts := [i64])
                          (fun (k, ()) ml2 => ml2 = ml ∧ k.toNat ≤ nc.a1.toNat)
                          (fun (k, ()) _ => nc.a1.toNat - k.toNat) ?_ ?_
                      · ftactic => rintro Jk hJk
                        fsteps
                        tactic => exact ⟨rfl, by bv_omega⟩
                      · ftactic =>
                          rintro Jk ⟨k, ⟨⟩⟩ ml2 ⟨rfl, hkLe⟩ ihK
                          try dsimp only [Blocks.get]
                        fsteps_nogrp
                        · ftactic =>
                            have hkLt : k.toNat < nc.a1.toNat := by bv_omega
                            have hpk := hpv.pool_get (nc.a0.toNat + k.toNat) (by omega)
                          fsteps_nogrp; fcall hRd32
                          ftactic =>
                            have hlkR := rd32Bv64_eq_rd32Bs_of_off probBytes
                              (poolOff + (poBv + k) * 4)
                              (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat)) (by bv_omega)
                            generalize hglk :
                              rd32Bv64 probBytes (poolOff + (poBv + k) * 4).toNat = lkBv
                            rw [hglk] at hlkR; clear hglk
                            have hlkLt : lkBv.toNat < prob.nodes.size := by
                              have hlt := pooled_child_lt hwf hcurLt hnc harP
                                (by rw [hoOr]; decide) (by rw [hoOr]; decide) hpb hkLt hpk
                              omega
                          fcall hTry; fsteps_nogrp
                          · tactic =>
                              have : (k + 1).toNat = k.toNat + 1 := by
                                rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                              omega
                          · tactic =>
                              have : (k + 1).toNat = k.toNat + 1 := by
                                rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                              exact ⟨rfl, by omega⟩
                        · fsteps_nogrp
                          tactic => exact hbPos
                    · tactic => exact hbPos
        · fsteps_nogrp; fcall hRd32
          ftactic =>
            have hnpE := rd32Bv64_u32_of_off (soff + 8) (by bv_omega) hnpW
            generalize hgnp : rd32Bv64 certBytes (soff + 8).toNat = npBv
            rw [hgnp] at hnpE; clear hgnp
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64])
              (fun (p, ()) ml2 => ml2 = ml ∧ p.toNat ≤ step.hdr.nPrem.toNat)
              (fun (p, ()) _ => step.hdr.nPrem.toNat - p.toNat) ?_ ?_
          · ftactic => rintro Jp hJp
            fsteps
            tactic => exact ⟨rfl, by bv_omega⟩
          · ftactic =>
              rintro Jp ⟨p, ⟨⟩⟩ ml2 ⟨rfl, hpLe⟩ ihP
              try dsimp only [Blocks.get]
            fsteps_nogrp
            ftactic =>
              have hpLt : p.toNat < step.hdr.nPrem.toNat := by bv_omega
              have hpidW := hpremW p.toNat hpLt
            fsteps_nogrp; fcall hRd32
            ftactic =>
              have hpidE := rd32Bv64_eq_rd32Bs_of_off certBytes (soff + (4 + p) * 4)
                (cert.hdr.layout.stepOff +
                  4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                  4 * (4 + p.toNat)) (by bv_omega)
              generalize hgpid : rd32Bv64 certBytes (soff + (4 + p) * 4).toNat = pidBv
              rw [hgpid] at hpidE; clear hgpid
              have hpidLtS : pidBv.toNat < stepIdx := by
                have hpm : step.prems[p.toNat]? = some (rd32Bs certBytes
                    (cert.hdr.layout.stepOff +
                      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                      4 * (4 + p.toNat))) := by
                  rw [show cert.hdr.layout.stepOff +
                      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                      4 * (4 + p.toNat) =
                    cert.hdr.layout.stepOff +
                      (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                        4 + p.toNat) * 4 by omega]
                  exact hpidW
                have hmem : (rd32Bs certBytes
                    (cert.hdr.layout.stepOff +
                      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx +
                      4 * (4 + p.toNat))) ∈ step.prems.toList := by
                  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
                  have hlt : p.toNat < step.prems.size := by omega
                  refine ⟨p.toNat, hlt, ?_⟩
                  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hpm; exact hpm
                have := (hcdag.2.2.1 stepIdx hstepLt step hstep0).2.2 _ hmem
                omega
              have hpidLtF : pidBv.toNat < factTerms.length := by omega
            fsteps_nogrp
            ftactic =>
              have hpidIdx : (pidBv * 4#64).toNat / 4 = pidBv.toNat := by bv_omega
              refine wp_join_grp_mem (fun _ => True) ?_ ?_
            · ftactic => rintro _ _
              fsteps_nogrp
              · tactic =>
                  have : (p + 1).toNat = p.toNat + 1 := by
                    rw [BitVec.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = _; omega
                  omega
              · tactic =>
                  have : (p + 1).toNat = p.toNat + 1 := by
                    rw [BitVec.toNat_add]; change (p.toNat + 1) % 2 ^ 64 = _; omega
                  exact ⟨rfl, by omega⟩
            · ftactic => rintro Jpf hJpf
              fsteps_nogrp
              · ftactic =>
                  have hftLt : (BitVec.setWidth 64
                      (factTerms[(pidBv * 4#64).toNat / 4]'(by omega))).toNat <
                      prob.nodes.size := by bv_omega
                fcall hTry; fsteps_nogrp
                tactic => exact trivial
              all_goals tactic => exact trivial
    · ftactic => rintro Jimp hJimp
      fsteps_nogrp
      · ftactic =>
          have harImp : nc0.ar = .inline2 :=
            arityCode_eq_inline2_of_shr16 har0E (by assumption)
          have ⟨hhypLt, hrhsLt⟩ := inline2_children_lt hwf hconclLt hnc0 harImp
        fsteps_nogrp; fcall hRd32
        ftactic =>
          have hhypE := rd32Bv64_u32_of_off (nodeOff + concl * 16) (by bv_omega) hnc0a0
          generalize hghyp : rd32Bv64 probBytes (nodeOff + concl * 16).toNat = hypBv
          rw [hghyp] at hhypE; clear hghyp
          have hhypSz : hypBv.toNat < prob.nodes.size := by omega
        fcall hTry; fsteps_nogrp; fcall hRd32; fsteps_nogrp
        tactic =>
          have hrhsE := rd32Bv64_u32_of_off (nodeOff + concl * 16 + 4) (by bv_omega) hnc0a1
          omega
      · tactic => exact hconclLt
      · tactic => exact hconclLt

/-- `sc_arr_try_ext_lit` satisfies `scArrTryExtLitSpec`. -/
public theorem sc_arr_try_ext_lit_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hUnwrap : Γ.Has "sc_arr_unwrap_not" scArrUnwrapNotSpec) :
    ∀ xs m Q X, scArrTryExtLitSpec xs m Q X → Func.wp Γ sc_arr_try_ext_lit_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, litTid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, _htyp, hnoEq, hlitLt, hQ⟩
  unfold Func.wp sc_arr_try_ext_lit_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hnodeB := hpv.node_bound
  sym =>
    fcall hUnwrap; rename_i inner hinner
    ftactic =>
      refine wp_join_grp_mem (fun (atom, ()) => atom.toNat < prob.nodes.size) ?_ ?_
    · ftactic =>
        rintro ⟨atom, ⟨⟩⟩ hatomLt
        obtain ⟨an, han, ha0, ha1, _, haar, _⟩ := hpv.node_get atom.toNat hatomLt
        refine wp_join_grp_mem (fun _ => True) ?_ ?_
      · ftactic => rintro ⟨_, ⟨⟩⟩ _
        fsteps_nogrp; fcall hRd32
        ftactic =>
          have harE := rd32Bv64_hi16_u16_of_off (nodeOff + atom * 16 + 8) (by bv_omega) haar
          generalize hgw : rd32Bv64 probBytes (nodeOff + atom * 16 + 8).toNat = w2Bv
          rw [hgw] at harE; clear hgw
        fsteps_nogrp
        ftactic =>
          have har2 : an.ar = .inline2 := arityCode_eq_inline2_of_shr16 harE (by assumption)
          have ⟨hxLt, hyLt⟩ := inline2_children_lt hwf hatomLt han har2
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hxE := rd32Bv64_u32_of_off (nodeOff + atom * 16) (by bv_omega) ha0
          have hyE := rd32Bv64_u32_of_off (nodeOff + atom * 16 + 4) (by bv_omega) ha1
          generalize hgx : rd32Bv64 probBytes (nodeOff + atom * 16).toNat = xBv
          generalize hgy : rd32Bv64 probBytes (nodeOff + atom * 16 + 4).toNat = yBv
          rw [hgx] at hxE; rw [hgy] at hyE; clear hgx hgy
          have hxSz : xBv.toNat < prob.nodes.size := by omega
          have hySz : yBv.toNat < prob.nodes.size := by omega
          obtain ⟨xn, hxn, _, hxa1, _, hxar, _⟩ := hpv.node_get xBv.toNat hxSz
          obtain ⟨yn, hyn, _, _, _, hyar, _⟩ := hpv.node_get yBv.toNat hySz
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hxarE := rd32Bv64_hi16_u16_of_off (nodeOff + xBv * 16 + 8) (by bv_omega) hxar
          generalize hgxw : rd32Bv64 probBytes (nodeOff + xBv * 16 + 8).toNat = xw2Bv
          rw [hgxw] at hxarE; clear hgxw
        fsteps_nogrp
        ftactic =>
          have hxAr : xn.ar = .inline2 := arityCode_eq_inline2_of_shr16 hxarE (by assumption)
          have ⟨_, hkxLt⟩ := inline2_children_lt hwf hxSz hxn hxAr
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
        fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hkxE := rd32Bv64_u32_of_off (nodeOff + xBv * 16 + 4) (by bv_omega) hxa1
          generalize hgkx : rd32Bv64 probBytes (nodeOff + xBv * 16 + 4).toNat = kxBv
          rw [hgkx] at hkxE; clear hgkx
          have hkxSz : kxBv.toNat < prob.nodes.size := by omega
          obtain ⟨kn, hkn, _, _, _, hkar, _⟩ := hpv.node_get kxBv.toNat hkxSz
        fsteps_nogrp; fcall hRd32
        ftactic =>
          have hkarE := rd32Bv64_hi16_u16_of_off (nodeOff + kxBv * 16 + 8) (by bv_omega) hkar
          generalize hgkw : rd32Bv64 probBytes (nodeOff + kxBv * 16 + 8).toNat = kw2Bv
          rw [hgkw] at hkarE; clear hgkw
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps
        all_goals tactic => first | exact hQ _ | exact trivial
      · ftactic => rintro Jw hJw
        fsteps
        all_goals tactic => exact trivial
    · ftactic => rintro Jat hJat
      fsteps_nogrp
      · tactic =>
          obtain ⟨_, _, _, _, h1, h2⟩ := hinner (by assumption)
          omega
      · tactic => exact hlitLt

/-- `sc_arr_find_ext_cand` satisfies `scArrProbScan4Spec`. -/
public theorem sc_arr_find_ext_cand_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hTry : Γ.Has "sc_arr_try_ext_lit" scArrTryExtLitSpec) :
    ∀ xs m Q X, scArrProbScan4Spec xs m Q X → Func.wp Γ sc_arr_find_ext_cand_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, concl, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnoEq, hpoEq, hconclLt, hQ⟩
  unfold Func.wp sc_arr_find_ext_cand_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound
  obtain ⟨nc0, hnc0, _, hnc0a1, hnc0op, hnc0ar, _⟩ := hpv.node_get concl.toNat hconclLt
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      have hop0E := rd32Bv64_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hnc0op
      have har0E := rd32Bv64_hi16_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hnc0ar
      generalize hgcw : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = cw2Bv
      rw [hgcw] at hop0E har0E; clear hgcw
      refine wp_join_grp_mem (fun (cur0, ()) => cur0.toNat < prob.nodes.size) ?_ ?_
    · ftactic =>
        rintro ⟨cur0, ⟨⟩⟩ hcur0Lt
        refine wp_loop_inv (ts := [i64, i64])
          (fun (cur, _, ()) ml => ml = mem ∧ cur.toNat < prob.nodes.size)
          (fun (_, b, ()) _ => b.toNat) ?_ ?_
      · ftactic => rintro J hJ
        fsteps
        tactic => exact ⟨rfl, hcur0Lt⟩
      · ftactic =>
          rintro J ⟨cur, budget, ⟨⟩⟩ ml ⟨rfl, hcurLt⟩ ih
          try dsimp only [Blocks.get]
        fsteps_nogrp
        ftactic =>
          have hbPos : 0 < budget.toNat := by bv_omega
          obtain ⟨nc, hnc, hnca0, hnca1, hncop, hncar, _⟩ := hpv.node_get cur.toNat hcurLt
        fcall hTry; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hopE := rd32Bv64_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncop
          have harE := rd32Bv64_hi16_u16_of_off (nodeOff + cur * 16 + 8) (by bv_omega) hncar
          generalize hgw : rd32Bv64 probBytes (nodeOff + cur * 16 + 8).toNat = w2Bv
          rw [hgw] at hopE harE; clear hgw
        fsteps_nogrp
        · ftactic =>
            have har2 : nc.ar = .inline2 :=
              arityCode_eq_inline2_of_shr16 harE (by assumption)
            have ⟨ha0Lt, ha1Lt⟩ := inline2_children_lt hwf hcurLt hnc har2
          fsteps_nogrp; fcall hRd32
          ftactic =>
            have hl0E := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnca0
            generalize hgl0 : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = l0Bv
            rw [hgl0] at hl0E; clear hgl0
            have hl0Sz : l0Bv.toNat < prob.nodes.size := by omega
          fcall hTry; fsteps_nogrp; fcall hRd32; fsteps_nogrp
          · tactic =>
              have hbm : (budget - 1).toNat = budget.toNat - 1 := by bv_omega
              omega
          · tactic =>
              have hl1E := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4) (by bv_omega) hnca1
              exact ⟨rfl, by omega⟩
        · ftactic =>
            have hoOr : nc.op = NodeOp.or.toUInt16 :=
              u16_eq_of_toNat (by change nc.op.toNat = 10; bv_omega)
            have harP : nc.ar = .pooled :=
              arityCode_eq_pooled_of_shr16 harE (by assumption)
            have hpb := pool_bound_of_typed_pooled htyp hcurLt hnc harP
          fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
          ftactic =>
            have hpoE := rd32Bv64_u32_of_off (nodeOff + cur * 16) (by bv_omega) hnca0
            have hlnE := rd32Bv64_u32_of_off (nodeOff + cur * 16 + 4) (by bv_omega) hnca1
            generalize hgpo : rd32Bv64 probBytes (nodeOff + cur * 16).toNat = poBv
            generalize hgln : rd32Bv64 probBytes (nodeOff + cur * 16 + 4).toNat = lenBv
            rw [hgpo] at hpoE; rw [hgln] at hlnE; clear hgpo hgln
            refine wp_loop_inv (ts := [i64])
              (fun (k, ()) ml2 => ml2 = ml ∧ k.toNat ≤ nc.a1.toNat)
              (fun (k, ()) _ => nc.a1.toNat - k.toNat) ?_ ?_
          · ftactic => rintro Jk hJk
            fsteps
            tactic => exact ⟨rfl, by bv_omega⟩
          · ftactic =>
              rintro Jk ⟨k, ⟨⟩⟩ ml2 ⟨rfl, hkLe⟩ ihK
              try dsimp only [Blocks.get]
            fsteps_nogrp
            ftactic =>
              have hkLt : k.toNat < nc.a1.toNat := by bv_omega
              have hpk := hpv.pool_get (nc.a0.toNat + k.toNat) (by omega)
            fsteps_nogrp; fcall hRd32
            ftactic =>
              have hlkR := rd32Bv64_eq_rd32Bs_of_off probBytes
                (poolOff + (poBv + k) * 4)
                (prob.hdr.layout.poolOff + 4 * (nc.a0.toNat + k.toNat)) (by bv_omega)
              generalize hglk : rd32Bv64 probBytes (poolOff + (poBv + k) * 4).toNat = lkBv
              rw [hglk] at hlkR; clear hglk
              have hlkLt : lkBv.toNat < prob.nodes.size := by
                have hlt := pooled_child_lt hwf hcurLt hnc harP
                  (by rw [hoOr]; decide) (by rw [hoOr]; decide) hpb hkLt hpk
                omega
            fcall hTry; fsteps_nogrp
            · tactic =>
                have : (k + 1).toNat = k.toNat + 1 := by
                  rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                omega
            · tactic =>
                have : (k + 1).toNat = k.toNat + 1 := by
                  rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                exact ⟨rfl, by omega⟩
    · ftactic => rintro Jimp hJimp
      fsteps_nogrp
      · ftactic =>
          have harImp : nc0.ar = .inline2 :=
            arityCode_eq_inline2_of_shr16 har0E (by assumption)
          have ⟨_, hrhsLt⟩ := inline2_children_lt hwf hconclLt hnc0 harImp
        fsteps_nogrp; fcall hRd32; fsteps_nogrp
        tactic =>
          have hrhsE := rd32Bv64_u32_of_off (nodeOff + concl * 16 + 4) (by bv_omega) hnc0a1
          omega
      · tactic => exact hconclLt
      · tactic => exact hconclLt

/-! ## 3. Core Verifiers (`sc_arr_verify_row1_dir`, `sc_arr_check_row1`, `sc_arr_verify_row2`,
`sc_arr_verify_ext`) & Top-Level `sc_check_array` -/

private structure ArrVerifyGoal (prob : SundanceProb) (cert : SundanceCert)
    (factTerms : List (BitVec 32)) (stepIdx : Nat) (Q : Post [i64]) (mem : Mem 64) : Prop where
  run : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
    (rc = 1#64 → StepConclSound prob cert factTerms stepIdx) → Q (rc, ()) mem

private structure ArrDiseqFact (prob : SundanceProb) (factTerms : List (BitVec 32))
    (stepIdx : Nat) (concl : TermId) (t1 t2 : BitVec 64) : Prop where
  run : ∀ (M : Model (probToSig prob)),
    evalProb prob M →
    (∀ k < stepIdx,
      let raw := factTerms.getD k 0xFFFFFFFF#32
      raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    evalDagNode (probToDag prob) M (defaultVarEnv M) t1.toNat ≠
      evalDagNode (probToDag prob) M (defaultVarEnv M) t2.toNat

private theorem sc_arr_verify_row1_nonselect (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hJust : Γ.Has "sc_arr_justify_eq" scArrJustifyEqSpec)
    (hEqJ : Γ.Has "sc_arr_eq_or_just" scArrEqOrJustSpec)
    {statePtr soff t1 t2 : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {stepIdx : Nat} {step : DecodedStep} {R : Mem 64 → Prop}
    (hst : statePtr = st.workPtr)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (htyp : ProbTyped prob) (hstepIdx : stepIdx = st.curStep.toNat)
    (hstep0 : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hsoffEq : soff.toNat =
      cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hQ0 : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → StepConclSound prob cert factTerms stepIdx) → Q (rc, ()) mem)
    (hnotSel : ∀ n1, prob.nodes[t1.toNat]? = some n1 →
      ¬(n1.op = NodeOp.arraySelect.toUInt16 ∧ n1.ar = .inline2)) :
    Func.wp Γ sc_arr_verify_row1_dir_body (statePtr, soff, t1, t2, ()) mem Q X := by
  subst hst; unfold Func.wp sc_arr_verify_row1_dir_body
  have hGoal : ArrVerifyGoal prob cert factTerms stepIdx Q mem := ⟨hQ0⟩
  have hret0 : Q (0, ()) mem := hGoal.run 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  clear hQ0
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm
  have hinv0 := hinv
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  sym =>
    fsteps_nogrp
    ftactic =>
      have ht1Lt : t1.toNat < prob.nodes.size := by bv_omega
      have ht2Lt : t2.toNat < prob.nodes.size := by bv_omega
    fcall hJust; rename_i rcNe hrcNe01 hrcNeOk; fsteps_nogrp
    ftactic =>
      have hneFn := fun M hM hF hnc => by
        simpa using hrcNeOk (hrcNe01.resolve_left (by bv_omega)) M hM hF hnc
      clear hrcNe01 hrcNeOk
    fcall hProbSec; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
        (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
      generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      rw [hgn] at hnoEq; rw [hgp] at hpoEq; clear hgn hgp
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
      obtain ⟨n1, hn1, h1a0, h1a1, h1op, h1ar, h1sid⟩ := hpv.node_get t1.toNat ht1Lt
      obtain ⟨n2, hn2, h2a0, h2a1, h2op, h2ar, h2sid⟩ := hpv.node_get t2.toNat ht2Lt
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      sym =>
        ftactic =>
          have hop1E := rd32Bv64_u16_of_off (nodeOff + t1 * 16 + 8) (by bv_omega) h1op
          have har1E := rd32Bv64_hi16_u16_of_off (nodeOff + t1 * 16 + 8) (by bv_omega) h1ar
          have hsid1E := rd32Bv64_u32_of_off (nodeOff + t1 * 16 + 12) (by bv_omega) h1sid
          have hop2E := rd32Bv64_u16_of_off (nodeOff + t2 * 16 + 8) (by bv_omega) h2op
          have har2E := rd32Bv64_hi16_u16_of_off (nodeOff + t2 * 16 + 8) (by bv_omega) h2ar
          have hsid2E := rd32Bv64_u32_of_off (nodeOff + t2 * 16 + 12) (by bv_omega) h2sid
          generalize hgw1 : rd32Bv64 probBytes (nodeOff + t1 * 16 + 8).toNat = w1Bv
          generalize hgs1 : rd32Bv64 probBytes (nodeOff + t1 * 16 + 12).toNat = sid1Bv
          generalize hgw2 : rd32Bv64 probBytes (nodeOff + t2 * 16 + 8).toNat = w2Bv
          generalize hgs2 : rd32Bv64 probBytes (nodeOff + t2 * 16 + 12).toNat = sid2Bv
          rw [hgw1] at hop1E har1E; rw [hgs1] at hsid1E
          rw [hgw2] at hop2E har2E; rw [hgs2] at hsid2E
          clear hgw1 hgs1 hgw2 hgs2
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        · ftactic =>
            rintro _ _
            refine wp_join_grp_mem (fun _ => True) ?_ ?_
          · ftactic =>
              rintro _ _
              refine wp_join_grp_mem (fun _ => True) ?_ ?_
            · ftactic => rintro _ _
              fsteps_nogrp
            · ftactic => rintro Jst hJst
              fsteps_nogrp
              · ftactic =>
                  have h1St : n1.op = NodeOp.arrayStore.toUInt16 :=
                    u16_eq_of_toNat (by change n1.op.toNat = 0x0081; bv_omega)
                  have h1ArP : n1.ar = .pooled :=
                    arityCode_eq_pooled_of_shr16 har1E (by assumption)
                  have h2St : n2.op = NodeOp.arrayStore.toUInt16 :=
                    u16_eq_of_toNat (by change n2.op.toNat = 0x0081; bv_omega)
                  have h2ArP : n2.ar = .pooled :=
                    arityCode_eq_pooled_of_shr16 har2E (by assumption)
                  have hsidEq : n1.sortId = n2.sortId := u32_eq_of_toNat (by bv_omega)
                  have hpb1 := pool_bound_of_typed_pooled htyp ht1Lt hn1 h1ArP
                  have hpb2 := pool_bound_of_typed_pooled htyp ht2Lt hn2 h2ArP
                  refine wp_join_grp_mem (fun _ => True) ?_ ?_
                · ftactic => rintro _ _
                  fsteps_nogrp
                  tactic => exact trivial
                · ftactic => rintro _ _
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have h1a1E := rd32Bv64_u32_of_off (nodeOff + t1 * 16 + 4) (by bv_omega) h1a1
                    generalize hgl1 : rd32Bv64 probBytes (nodeOff + t1 * 16 + 4).toNat = l1Bv
                    rw [hgl1] at h1a1E; clear hgl1
                  fsteps_nogrp
                  · fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have h2a1E := rd32Bv64_u32_of_off (nodeOff + t2 * 16 + 4) (by bv_omega) h2a1
                      generalize hgl2 : rd32Bv64 probBytes (nodeOff + t2 * 16 + 4).toNat = l2Bv
                      rw [hgl2] at h2a1E; clear hgl2
                    fsteps_nogrp
                    · ftactic =>
                        have ha3_1 : n1.a1.toNat = 3 := by bv_omega
                        have ha3_2 : n2.a1.toNat = 3 := by bv_omega
                        have hp1_0 := hpv.pool_get n1.a0.toNat (by omega)
                        have hp1_1 := hpv.pool_get (n1.a0.toNat + 1) (by omega)
                        have hp1_2 := hpv.pool_get (n1.a0.toNat + 2) (by omega)
                        have hp2_0 := hpv.pool_get n2.a0.toNat (by omega)
                        have hp2_1 := hpv.pool_get (n2.a0.toNat + 1) (by omega)
                        have hp2_2 := hpv.pool_get (n2.a0.toNat + 2) (by omega)
                      fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                      ftactic =>
                        have hpo1E := rd32Bv64_u32_of_off (nodeOff + t1 * 16) (by bv_omega) h1a0
                        have hpo2E := rd32Bv64_u32_of_off (nodeOff + t2 * 16) (by bv_omega) h2a0
                        generalize hgp1 : rd32Bv64 probBytes (nodeOff + t1 * 16).toNat = po1Bv
                        generalize hgp2 : rd32Bv64 probBytes (nodeOff + t2 * 16).toNat = po2Bv
                        rw [hgp1] at hpo1E; rw [hgp2] at hpo2E; clear hgp1 hgp2
                      fsteps_nogrp
                      fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
                      fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
                      fcall hRd32; fsteps_nogrp; fcall hRd32
                      ftactic =>
                        have hb1E := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + po1Bv * 4)
                          (prob.hdr.layout.poolOff + 4 * n1.a0.toNat) (by bv_omega)
                        have hi1E := rd32Bv64_eq_rd32Bs_of_off probBytes
                          (poolOff + (po1Bv + 1) * 4)
                          (prob.hdr.layout.poolOff + 4 * (n1.a0.toNat + 1)) (by bv_omega)
                        have hv1E := rd32Bv64_eq_rd32Bs_of_off probBytes
                          (poolOff + (po1Bv + 2) * 4)
                          (prob.hdr.layout.poolOff + 4 * (n1.a0.toNat + 2)) (by bv_omega)
                        have hb2E := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + po2Bv * 4)
                          (prob.hdr.layout.poolOff + 4 * n2.a0.toNat) (by bv_omega)
                        have hi2E := rd32Bv64_eq_rd32Bs_of_off probBytes
                          (poolOff + (po2Bv + 1) * 4)
                          (prob.hdr.layout.poolOff + 4 * (n2.a0.toNat + 1)) (by bv_omega)
                        have hv2E := rd32Bv64_eq_rd32Bs_of_off probBytes
                          (poolOff + (po2Bv + 2) * 4)
                          (prob.hdr.layout.poolOff + 4 * (n2.a0.toNat + 2)) (by bv_omega)
                        generalize hgb1 : rd32Bv64 probBytes (poolOff + po1Bv * 4).toNat = b1Bv
                        generalize hgi1 : rd32Bv64 probBytes (poolOff + (po1Bv + 1) * 4).toNat =
                          i1Bv
                        generalize hgv1 : rd32Bv64 probBytes (poolOff + (po1Bv + 2) * 4).toNat =
                          v1Bv
                        generalize hgb2 : rd32Bv64 probBytes (poolOff + po2Bv * 4).toNat = b2Bv
                        generalize hgi2 : rd32Bv64 probBytes (poolOff + (po2Bv + 1) * 4).toNat =
                          i2Bv
                        generalize hgv2 : rd32Bv64 probBytes (poolOff + (po2Bv + 2) * 4).toNat =
                          v2Bv
                        rw [hgb1] at hb1E; rw [hgi1] at hi1E; rw [hgv1] at hv1E
                        rw [hgb2] at hb2E; rw [hgi2] at hi2E; rw [hgv2] at hv2E
                        clear hgb1 hgi1 hgv1 hgb2 hgi2 hgv2
                      fcall hEqJ; rename_i rcB _ hrcBOk; fsteps_nogrp
                      · fcall hEqJ; rename_i rcI _ hrcIOk; fsteps_nogrp
                        · fcall hEqJ; rename_i rcV _ hrcVOk; fsteps_nogrp
                          · tactic =>
                              refine hGoal.run 1#64 (Or.inr rfl) fun _ =>
                                stepConclSound_of_probContra hwf htyp hstep0 hconclLt
                                  fun M hM hF hnc => ?_
                              have hbEq := hrcBOk (by bv_omega) M hM hF hnc
                              have hiEq := hrcIOk (by bv_omega) M hM hF hnc
                              have hvEq := hrcVOk (by bv_omega) M hM hF hnc
                              rw [hb1E, hb2E] at hbEq
                              rw [hi1E, hi2E] at hiEq
                              rw [hv1E, hv2E] at hvEq
                              have h1U := u32_ofNat_toNat (n := t1.toNat) (by omega)
                              have h2U := u32_ofNat_toNat (n := t2.toNat) (by omega)
                              exact array_store_cong_contra hwf htyp M (defaultVarEnv M)
                                ⟨n1, by rwa [h1U], h1St, h1ArP, ha3_1, hp1_0, hp1_1, hp1_2⟩
                                ⟨n2, by rwa [h2U], h2St, h2ArP, ha3_2, hp2_0, hp2_1, hp2_2⟩
                                ⟨n1, n2, by rwa [h1U], by rwa [h2U], hsidEq⟩
                                hbEq hiEq hvEq (by rw [h1U, h2U]; exact hneFn M hM hF hnc)
                          · tactic => exact trivial
                        · tactic => exact trivial
                      · tactic => exact trivial
                    · tactic => exact trivial
                  · tactic => exact trivial
              all_goals tactic => exact trivial
          · ftactic => rintro Jcst0 hJcst0
            fsteps_nogrp
            · ftactic =>
                have h1Cst : n1.op = NodeOp.arrayConst.toUInt16 :=
                  u16_eq_of_toNat (by change n1.op.toNat = 0x0082; bv_omega)
                have h1Ar1 : n1.ar = .inline1 := arityCode_eq_inline1_of_shr16 har1E (by assumption)
                have h2Cst : n2.op = NodeOp.arrayConst.toUInt16 :=
                  u16_eq_of_toNat (by change n2.op.toNat = 0x0082; bv_omega)
                have h2Ar1 : n2.ar = .inline1 := arityCode_eq_inline1_of_shr16 har2E (by assumption)
                have hsidEq : n1.sortId = n2.sortId := u32_eq_of_toNat (by bv_omega)
              fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
              ftactic =>
                have hcv1E := rd32Bv64_u32_of_off (nodeOff + t1 * 16) (by bv_omega) h1a0
                have hcv2E := rd32Bv64_u32_of_off (nodeOff + t2 * 16) (by bv_omega) h2a0
                generalize hgc1 : rd32Bv64 probBytes (nodeOff + t1 * 16).toNat = cv1Bv
                generalize hgc2 : rd32Bv64 probBytes (nodeOff + t2 * 16).toNat = cv2Bv
                rw [hgc1] at hcv1E; rw [hgc2] at hcv2E; clear hgc1 hgc2
              fcall hEqJ; rename_i rcC hrcC01 hrcCOk; fsteps_nogrp
              tactic =>
                refine hGoal.run rcC hrcC01 fun h1 =>
                  stepConclSound_of_probContra hwf htyp hstep0 hconclLt fun M hM hF hnc => ?_
                have hvEq := hrcCOk h1 M hM hF hnc
                rw [hcv1E, hcv2E] at hvEq
                have h1U := u32_ofNat_toNat (n := t1.toNat) (by omega)
                have h2U := u32_ofNat_toNat (n := t2.toNat) (by omega)
                exact array_const_cong_contra hwf htyp M (defaultVarEnv M)
                  ⟨n1, by rwa [h1U], h1Cst, h1Ar1, rfl⟩
                  ⟨n2, by rwa [h2U], h2Cst, h2Ar1, rfl⟩
                  ⟨n1, n2, by rwa [h1U], by rwa [h2U], hsidEq⟩
                  hvEq (by rw [h1U, h2U]; exact hneFn M hM hF hnc)
            all_goals tactic => exact trivial
        · ftactic => rintro Jsel hJsel
          fsteps_nogrp
          · tactic =>
              exfalso
              exact hnotSel n1 hn1
                ⟨u16_eq_of_toNat (by change n1.op.toNat = 0x0080; bv_omega),
                 arityCode_eq_inline2_of_shr16 har1E (by assumption)⟩
          all_goals tactic => exact trivial

private theorem sc_arr_verify_row1_select (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hJust : Γ.Has "sc_arr_justify_eq" scArrJustifyEqSpec)
    (hEqJ : Γ.Has "sc_arr_eq_or_just" scArrEqOrJustSpec)
    {statePtr soff t1 t2 : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {stepIdx : Nat} {step : DecodedStep} {R : Mem 64 → Prop}
    (hst : statePtr = st.workPtr)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (htyp : ProbTyped prob) (hstepIdx : stepIdx = st.curStep.toNat)
    (hstep0 : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hsoffEq : soff.toNat =
      cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hQ0 : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → StepConclSound prob cert factTerms stepIdx) → Q (rc, ()) mem)
    (hSel : ∃ n1, prob.nodes[t1.toNat]? = some n1 ∧
      n1.op = NodeOp.arraySelect.toUInt16 ∧ n1.ar = .inline2) :
    Func.wp Γ sc_arr_verify_row1_dir_body (statePtr, soff, t1, t2, ()) mem Q X := by
  subst hst; unfold Func.wp sc_arr_verify_row1_dir_body
  have hGoal : ArrVerifyGoal prob cert factTerms stepIdx Q mem := ⟨hQ0⟩
  have hret0 : Q (0, ()) mem := hGoal.run 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  clear hQ0
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm
  have hinv0 := hinv
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  sym =>
    fsteps_nogrp
    ftactic =>
      have ht1Lt : t1.toNat < prob.nodes.size := by bv_omega
      have ht2Lt : t2.toNat < prob.nodes.size := by bv_omega
    fcall hJust; rename_i rcNe hrcNe01 hrcNeOk; fsteps_nogrp
    ftactic =>
      have hneFact : ArrDiseqFact prob factTerms stepIdx step.hdr.concl t1 t2 :=
        ⟨fun M hM hF hnc => by
          simpa using hrcNeOk (hrcNe01.resolve_left (by bv_omega)) M hM hF hnc⟩
      clear hrcNe01 hrcNeOk
    fcall hProbSec; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
        (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
      generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      rw [hgn] at hnoEq; rw [hgp] at hpoEq; clear hgn hgp
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
      obtain ⟨n1, hn1, h1a0, h1a1, h1op, h1ar, h1sid⟩ := hpv.node_get t1.toNat ht1Lt
      obtain ⟨n2, hn2, h2a0, h2a1, h2op, h2ar, h2sid⟩ := hpv.node_get t2.toNat ht2Lt
      obtain ⟨n1', hn1', h1opS, _⟩ := hSel
      rw [hn1, Option.some.injEq] at hn1'; subst n1'
      have h1op128 : n1.op.toNat = 0x0080 := by rw [h1opS]; rfl
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      sym =>
        ftactic =>
          have hop1E := rd32Bv64_u16_of_off (nodeOff + t1 * 16 + 8) (by bv_omega) h1op
          have har1E := rd32Bv64_hi16_u16_of_off (nodeOff + t1 * 16 + 8) (by bv_omega) h1ar
          have hsid1E := rd32Bv64_u32_of_off (nodeOff + t1 * 16 + 12) (by bv_omega) h1sid
          have hop2E := rd32Bv64_u16_of_off (nodeOff + t2 * 16 + 8) (by bv_omega) h2op
          have har2E := rd32Bv64_hi16_u16_of_off (nodeOff + t2 * 16 + 8) (by bv_omega) h2ar
          have hsid2E := rd32Bv64_u32_of_off (nodeOff + t2 * 16 + 12) (by bv_omega) h2sid
          generalize hgw1 : rd32Bv64 probBytes (nodeOff + t1 * 16 + 8).toNat = w1Bv
          generalize hgs1 : rd32Bv64 probBytes (nodeOff + t1 * 16 + 12).toNat = sid1Bv
          generalize hgw2 : rd32Bv64 probBytes (nodeOff + t2 * 16 + 8).toNat = w2Bv
          generalize hgs2 : rd32Bv64 probBytes (nodeOff + t2 * 16 + 12).toNat = sid2Bv
          rw [hgw1] at hop1E har1E; rw [hgs1] at hsid1E
          rw [hgw2] at hop2E har2E; rw [hgs2] at hsid2E
          clear hgw1 hgs1 hgw2 hgs2
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        · ftactic =>
            rintro _ _
            refine wp_join_grp_mem (fun _ => True) ?_ ?_
          · ftactic =>
              rintro _ _
              refine wp_join_grp_mem (fun _ => True) ?_ ?_
            · ftactic => rintro _ _
              fsteps_nogrp
            · ftactic => rintro Jst hJst
              fsteps_nogrp
              all_goals tactic => exact trivial
          · ftactic => rintro Jcst0 hJcst0
            fsteps_nogrp
            all_goals tactic => exact trivial
        · ftactic => rintro Jsel hJsel
          fsteps_nogrp
          · ftactic =>
              have h1Sel : n1.op = NodeOp.arraySelect.toUInt16 := h1opS
              have h1Ar2 : n1.ar = .inline2 :=
                arityCode_eq_inline2_of_shr16 har1E (by assumption)
              have ⟨harr1Lt, hidx1Lt⟩ := inline2_children_lt hwf ht1Lt hn1 h1Ar2
            fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
            ftactic =>
              have harr1E := rd32Bv64_u32_of_off (nodeOff + t1 * 16) (by bv_omega) h1a0
              have hidx1E := rd32Bv64_u32_of_off (nodeOff + t1 * 16 + 4) (by bv_omega) h1a1
              generalize hga1 : rd32Bv64 probBytes (nodeOff + t1 * 16).toNat = arr1Bv
              generalize hgi1 : rd32Bv64 probBytes (nodeOff + t1 * 16 + 4).toNat = idx1Bv
              rw [hga1] at harr1E; rw [hgi1] at hidx1E; clear hga1 hgi1
              have harr1Sz : arr1Bv.toNat < prob.nodes.size := by omega
              obtain ⟨an1, han1, hana0, hana1, hanop, hanar, hansid⟩ :=
                hpv.node_get arr1Bv.toNat harr1Sz
            fsteps_nogrp; fcall hRd32; fsteps_nogrp
            ftactic =>
              have hanopE := rd32Bv64_u16_of_off (nodeOff + arr1Bv * 16 + 8) (by bv_omega) hanop
              have hanarE := rd32Bv64_hi16_u16_of_off (nodeOff + arr1Bv * 16 + 8)
                (by bv_omega) hanar
              generalize hgaw : rd32Bv64 probBytes (nodeOff + arr1Bv * 16 + 8).toNat = arw2Bv
              rw [hgaw] at hanopE hanarE; clear hgaw
              refine wp_join_grp_mem (fun _ => True) ?_ ?_
            · ftactic =>
                rintro _ _
                refine wp_join_grp_mem (fun _ => True) ?_ ?_
              · ftactic =>
                  rintro _ _
                  refine wp_join_grp_mem (fun _ => True) ?_ ?_
                · ftactic => rintro _ _
                  fsteps_nogrp
                  tactic => exact trivial
                · ftactic => rintro _ _
                  fsteps_nogrp
                  · ftactic =>
                      have h2Sel : n2.op = NodeOp.arraySelect.toUInt16 :=
                        u16_eq_of_toNat (by change n2.op.toNat = 0x0080; bv_omega)
                      have h2Ar2 : n2.ar = .inline2 :=
                        arityCode_eq_inline2_of_shr16 har2E (by assumption)
                      have ⟨harr2Lt, _⟩ := inline2_children_lt hwf ht2Lt hn2 h2Ar2
                    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have harr2E := rd32Bv64_u32_of_off (nodeOff + t2 * 16) (by bv_omega) h2a0
                      have hidx2E := rd32Bv64_u32_of_off (nodeOff + t2 * 16 + 4)
                        (by bv_omega) h2a1
                      generalize hga2 : rd32Bv64 probBytes (nodeOff + t2 * 16).toNat = arr2Bv
                      generalize hgi2 : rd32Bv64 probBytes (nodeOff + t2 * 16 + 4).toNat = idx2Bv
                      rw [hga2] at harr2E; rw [hgi2] at hidx2E; clear hga2 hgi2
                      have harr2Sz : arr2Bv.toNat < prob.nodes.size := by omega
                      obtain ⟨an2, han2, _, _, _, _, han2sid⟩ := hpv.node_get arr2Bv.toNat harr2Sz
                    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have hasid1E := rd32Bv64_u32_of_off (nodeOff + arr1Bv * 16 + 12)
                        (by bv_omega) hansid
                      have hasid2E := rd32Bv64_u32_of_off (nodeOff + arr2Bv * 16 + 12)
                        (by bv_omega) han2sid
                      generalize hgas1 : rd32Bv64 probBytes (nodeOff + arr1Bv * 16 + 12).toNat =
                        asid1Bv
                      generalize hgas2 : rd32Bv64 probBytes (nodeOff + arr2Bv * 16 + 12).toNat =
                        asid2Bv
                      rw [hgas1] at hasid1E; rw [hgas2] at hasid2E; clear hgas1 hgas2
                    fsteps_nogrp
                    · fcall hEqJ; rename_i rcA _ hrcAOk; fsteps_nogrp
                      · fcall hEqJ; rename_i rcI _ hrcIOk; fsteps_nogrp
                        · tactic =>
                            refine hGoal.run 1#64 (Or.inr rfl) fun _ =>
                              stepConclSound_of_probContra hwf htyp hstep0 hconclLt
                                fun M hM hF hnc => ?_
                            have haEq := hrcAOk (by bv_omega) M hM hF hnc
                            have hiEq := hrcIOk (by bv_omega) M hM hF hnc
                            rw [harr1E, harr2E] at haEq
                            rw [hidx1E, hidx2E] at hiEq
                            have h1U := u32_ofNat_toNat (n := t1.toNat) (by omega)
                            have h2U := u32_ofNat_toNat (n := t2.toNat) (by omega)
                            exact array_select_cong_contra hwf htyp M (defaultVarEnv M)
                              ⟨n1, by rwa [h1U], h1Sel, h1Ar2, rfl, rfl⟩
                              ⟨n2, by rwa [h2U], h2Sel, h2Ar2, rfl, rfl⟩
                              ⟨an1, an2, by rwa [← harr1E], by rwa [← harr2E],
                                u32_eq_of_toNat (by bv_omega)⟩
                              haEq hiEq (by rw [h1U, h2U]; exact hneFact.run M hM hF hnc)
                        · tactic => exact trivial
                      · tactic => exact trivial
                    · tactic => exact trivial
                  all_goals tactic => exact trivial
              · ftactic => rintro Jcst hJcst
                fsteps_nogrp
                · ftactic =>
                    have hanCst : an1.op = NodeOp.arrayConst.toUInt16 :=
                      u16_eq_of_toNat (by change an1.op.toNat = 0x0082; bv_omega)
                    have hanAr1 : an1.ar = .inline1 :=
                      arityCode_eq_inline1_of_shr16 hanarE (by assumption)
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hcvalE := rd32Bv64_u32_of_off (nodeOff + arr1Bv * 16) (by bv_omega) hana0
                    generalize hgcval : rd32Bv64 probBytes (nodeOff + arr1Bv * 16).toNat = cvalBv
                    rw [hgcval] at hcvalE; clear hgcval
                  fsteps_nogrp
                  · tactic =>
                      refine hGoal.run 1#64 (Or.inr rfl) fun _ =>
                        stepConclSound_of_probContra hwf htyp hstep0 hconclLt fun M hM hF hnc => ?_
                      have h1U := u32_ofNat_toNat (n := t1.toNat) (by omega)
                      have h2U := u32_ofNat_toNat (n := t2.toNat) (by omega)
                      have hcEq : an1.a0 = UInt32.ofNat t2.toNat :=
                        u32_eq_of_toNat (by rw [h2U]; bv_omega)
                      exact array_row1_const_contra hwf htyp M (defaultVarEnv M)
                        ⟨n1, by rwa [h1U], h1Sel, h1Ar2, rfl, rfl⟩
                        ⟨an1, by rwa [← harr1E], hanCst, hanAr1, hcEq⟩
                        (by rw [h1U, h2U]; exact hneFact.run M hM hF hnc)
                  · tactic => exact trivial
                all_goals tactic => exact trivial
            · ftactic => rintro Jrow1 hJrow1
              fsteps_nogrp
              · fsteps_nogrp; fcall hRd32
                ftactic =>
                  have hana1E := rd32Bv64_u32_of_off (nodeOff + arr1Bv * 16 + 4)
                    (by bv_omega) hana1
                  generalize hgal : rd32Bv64 probBytes (nodeOff + arr1Bv * 16 + 4).toNat = alBv
                  rw [hgal] at hana1E; clear hgal
                fsteps_nogrp
                · ftactic =>
                    have hanSt : an1.op = NodeOp.arrayStore.toUInt16 :=
                      u16_eq_of_toNat (by change an1.op.toNat = 0x0081; bv_omega)
                    have hanArP : an1.ar = .pooled :=
                      arityCode_eq_pooled_of_shr16 hanarE (by assumption)
                    have hana3 : an1.a1.toNat = 3 := by bv_omega
                    have hpb := pool_bound_of_typed_pooled htyp harr1Sz han1 hanArP
                    have hp0 := hpv.pool_get an1.a0.toNat (by omega)
                    have hp1 := hpv.pool_get (an1.a0.toNat + 1) (by omega)
                    have hp2 := hpv.pool_get (an1.a0.toNat + 2) (by omega)
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hspoE := rd32Bv64_u32_of_off (nodeOff + arr1Bv * 16) (by bv_omega) hana0
                    generalize hgspo : rd32Bv64 probBytes (nodeOff + arr1Bv * 16).toNat = spoBv
                    rw [hgspo] at hspoE; clear hgspo
                  fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hstiE := rd32Bv64_eq_rd32Bs_of_off probBytes
                      (poolOff + (spoBv + 1) * 4)
                      (prob.hdr.layout.poolOff + 4 * (an1.a0.toNat + 1)) (by bv_omega)
                    have hstvE := rd32Bv64_eq_rd32Bs_of_off probBytes
                      (poolOff + (spoBv + 2) * 4)
                      (prob.hdr.layout.poolOff + 4 * (an1.a0.toNat + 2)) (by bv_omega)
                    generalize hgsti : rd32Bv64 probBytes (poolOff + (spoBv + 1) * 4).toNat =
                      stiBv
                    generalize hgstv : rd32Bv64 probBytes (poolOff + (spoBv + 2) * 4).toNat =
                      stvBv
                    rw [hgsti] at hstiE; rw [hgstv] at hstvE; clear hgsti hgstv
                  fsteps_nogrp
                  · fcall hEqJ; rename_i rcIdx _ hrcIdxOk; fsteps_nogrp
                    · tactic =>
                        refine hGoal.run 1#64 (Or.inr rfl) fun _ =>
                          stepConclSound_of_probContra hwf htyp hstep0 hconclLt
                            fun M hM hF hnc => ?_
                        have hijEq := hrcIdxOk (by bv_omega) M hM hF hnc
                        rw [hstiE, hidx1E] at hijEq
                        have h1U := u32_ofNat_toNat (n := t1.toNat) (by omega)
                        have h2U := u32_ofNat_toNat (n := t2.toNat) (by omega)
                        have htvEq : rd32Bs probBytes
                            (prob.hdr.layout.poolOff + 4 * (an1.a0.toNat + 2)) =
                            UInt32.ofNat t2.toNat :=
                          u32_eq_of_toNat (by rw [h2U]; bv_omega)
                        rw [htvEq] at hp2
                        exact array_row1_store_contra hwf htyp M (defaultVarEnv M)
                          ⟨n1, by rwa [h1U], h1Sel, h1Ar2, rfl, rfl⟩
                          ⟨an1, by rwa [← harr1E], hanSt, hanArP, hana3, hp0, hp1, hp2⟩
                          hijEq (by rw [h1U, h2U]; exact hneFact.run M hM hF hnc)
                    · tactic => exact trivial
                  · tactic => exact trivial
                · tactic => exact trivial
              all_goals tactic => exact trivial
          all_goals tactic => exact trivial

/-- `sc_arr_verify_row1_dir` satisfies `scArrVerifyPairSpec`. -/
public theorem sc_arr_verify_row1_dir_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hJust : Γ.Has "sc_arr_justify_eq" scArrJustifyEqSpec)
    (hEqJ : Γ.Has "sc_arr_eq_or_just" scArrEqOrJustSpec) :
    ∀ xs m Q X, scArrVerifyPairSpec xs m Q X →
      Func.wp Γ sc_arr_verify_row1_dir_body xs m Q X := by
  rintro ⟨statePtr, soff, t1, t2, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     stepIdx, step, R, hst, hinv, htyp, hstepIdx, hstep0, hconclLt, hsoffEq, hm, hQ0⟩
  by_cases hSel : ∃ n1, prob.nodes[t1.toNat]? = some n1 ∧
      n1.op = NodeOp.arraySelect.toUInt16 ∧ n1.ar = .inline2
  · exact sc_arr_verify_row1_select Γ hRd32 hProbSec hJust hEqJ
      hst hinv htyp hstepIdx hstep0 hconclLt hsoffEq hm hQ0 hSel
  · exact sc_arr_verify_row1_nonselect Γ hRd32 hProbSec hJust hEqJ
      hst hinv htyp hstepIdx hstep0 hconclLt hsoffEq hm hQ0
      fun n1 hn1 h => hSel ⟨n1, hn1, h.1, h.2⟩

/-- `sc_arr_check_row1` satisfies `scArrCheckRow1Spec`. -/
public theorem sc_arr_check_row1_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hFindEq : Γ.Has "sc_arr_find_pos_eq" scArrProbScan4Spec)
    (hVerify1 : Γ.Has "sc_arr_verify_row1_dir" scArrVerifyPairSpec) :
    ∀ xs m Q X, scArrCheckRow1Spec xs m Q X → Func.wp Γ sc_arr_check_row1_body xs m Q X := by
  rintro ⟨statePtr, soff, concl, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     stepIdx, step, R, hst, hinv, htyp, hstepIdx, hstep0, hconclEq, hconclLt, hsoffEq, hm, hQ⟩
  subst hst; unfold Func.wp sc_arr_check_row1_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm
  have hinv0 := hinv
  obtain ⟨hprob, _, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  sym =>
    fsteps_nogrp; fcall hProbSec; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
        (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
      generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      rw [hgn] at hnoEq; rw [hgp] at hpoEq; clear hgn hgp
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
    fcall hFindEq; rename_i eqTid; fsteps_nogrp
    · tactic => exact hret0
    · ftactic =>
        have heqLt : eqTid.toNat < prob.nodes.size := by bv_omega
        obtain ⟨en, hen, hea0, hea1, _, _, _⟩ := hpv.node_get eqTid.toNat heqLt
      fsteps_nogrp; fcall hRd32; fsteps_nogrp
      · tactic => exact hret0
      · tactic => exact hret0
      · fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
        fcall hVerify1; rename_i rc1 hrc101 hrc1Ok; fsteps_nogrp
        · tactic => exact hQ 1#64 (Or.inr rfl) fun _ => hrc1Ok (by assumption)
        · fcall hVerify1; rename_i rc2 hrc201 hrc2Ok; fsteps_nogrp
          tactic => exact hQ rc2 hrc201 hrc2Ok

/-- `sc_arr_verify_row2` satisfies `scArrVerifyPairSpec`. -/
public theorem sc_arr_verify_row2_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hMatch : Γ.Has "sc_arr_match_row2_dir" scArrMatchRow2DirSpec)
    (hJust : Γ.Has "sc_arr_justify_eq" scArrJustifyEqSpec) :
    ∀ xs m Q X, scArrVerifyPairSpec xs m Q X → Func.wp Γ sc_arr_verify_row2_body xs m Q X := by
  rintro ⟨statePtr, soff, selW, selR, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     stepIdx, step, R, hst, hinv, htyp, hstepIdx, hstep0, hconclLt, hsoffEq, hm, hQ⟩
  subst hst; unfold Func.wp sc_arr_verify_row2_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm
  have hinv0 := hinv
  obtain ⟨hprob, _, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  sym =>
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · ftactic =>
        have hwLt : selW.toNat < prob.nodes.size := by bv_omega
        have hrLt : selR.toNat < prob.nodes.size := by bv_omega
      fcall hProbSec; fsteps_nogrp; fcall hProbSec
      ftactic =>
        have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
          (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
        have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
          (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
        generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (2 : BitVec 64).toNat) = nodeOff
        generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (3 : BitVec 64).toNat) = poolOff
        rw [hgn] at hnoEq; rw [hgp] at hpoEq; clear hgn hgp
        change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
        change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
      fcall hMatch; rename_i rcM hrcM01 hrcMOk; fsteps_nogrp
      · tactic => exact hret0
      · ftactic =>
          obtain ⟨wn, sn, baseTid, iTid, valTid, hwn, hwOp, hwAr, hsn, hsOp, hsAr, hsa3,
            hp0, hp1, hp2, hselR⟩ := hrcMOk (hrcM01.resolve_left (by bv_omega))
          obtain ⟨wn', hwn', hwa0, hwa1, _, _, _⟩ := hpv.node_get selW.toNat hwLt
          rw [hwn, Option.some.injEq] at hwn'; subst wn'
          have ⟨hstLt, _⟩ := inline2_children_lt hwf hwLt hwn hwAr
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hstE := rd32Bv64_u32_of_off (nodeOff + selW * 16) (by bv_omega) hwa0
          have hjE := rd32Bv64_u32_of_off (nodeOff + selW * 16 + 4) (by bv_omega) hwa1
          generalize hgst : rd32Bv64 probBytes (nodeOff + selW * 16).toNat = stBv
          generalize hgj : rd32Bv64 probBytes (nodeOff + selW * 16 + 4).toNat = jBv
          rw [hgst] at hstE; rw [hgj] at hjE; clear hgst hgj
          have hstSz : stBv.toNat < prob.nodes.size := by omega
          obtain ⟨sn', hsn', hsa0, _, _, _, _⟩ := hpv.node_get stBv.toNat hstSz
          rw [hstE, hsn, Option.some.injEq] at hsn'; subst sn'
          have hpb := pool_bound_of_typed_pooled htyp hstSz (by rwa [hstE]) hsAr
          have hp1W := hpv.pool_get (sn.a0.toNat + 1) (by omega)
        fsteps_nogrp; fcall hRd32
        ftactic =>
          have hspoE := rd32Bv64_u32_of_off (nodeOff + stBv * 16) (by bv_omega) hsa0
          generalize hgspo : rd32Bv64 probBytes (nodeOff + stBv * 16).toNat = spoBv
          rw [hgspo] at hspoE; clear hgspo
        fsteps_nogrp; fcall hRd32
        ftactic =>
          have hiE := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (spoBv + 1) * 4)
            (prob.hdr.layout.poolOff + 4 * (sn.a0.toNat + 1)) (by bv_omega)
          generalize hgi : rd32Bv64 probBytes (poolOff + (spoBv + 1) * 4).toNat = iBv
          rw [hgi] at hiE; clear hgi
          have hiTidEq : iBv.toNat = iTid.toNat := by
            rw [hp1, Option.some.injEq] at hp1W
            rw [hiE, ← hp1W]
        fcall hJust; rename_i rcIJ hrcIJ01 hrcIJOk; fsteps_nogrp
        · tactic => exact hret0
        · fcall hJust; rename_i rcSR hrcSR01 hrcSROk; fsteps_nogrp
          tactic =>
            refine hQ rcSR hrcSR01 fun h1 =>
              stepConclSound_of_probContra hwf htyp hstep0 hconclLt fun M hM hF hnc => ?_
            have hijNe : evalDagNode (probToDag prob) M (defaultVarEnv M) iBv.toNat ≠
                evalDagNode (probToDag prob) M (defaultVarEnv M) jBv.toNat := by
              simpa using hrcIJOk (hrcIJ01.resolve_left (by bv_omega)) M hM hF hnc
            have hsrNe : evalDagNode (probToDag prob) M (defaultVarEnv M) selW.toNat ≠
                evalDagNode (probToDag prob) M (defaultVarEnv M) selR.toNat := by
              simpa using hrcSROk h1 M hM hF hnc
            rw [hiTidEq, hjE] at hijNe
            have hwU := u32_ofNat_toNat (n := selW.toNat) (by omega)
            have hrU := u32_ofNat_toNat (n := selR.toNat) (by omega)
            exact array_row2_contra hwf htyp M (defaultVarEnv M)
              ⟨wn.a0, baseTid, valTid,
                ⟨wn, by rwa [hwU], hwOp, hwAr, rfl, rfl⟩,
                ⟨sn, hsn, hsOp, hsAr, hsa3, hp0, hp1, hp2⟩, hselR⟩
              hijNe (by rw [hwU, hrU]; exact hsrNe)

/-- `sc_arr_verify_ext` satisfies `scArrVerifyPairSpec`. -/
public theorem sc_arr_verify_ext_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hJust : Γ.Has "sc_arr_justify_eq" scArrJustifyEqSpec) :
    ∀ xs m Q X, scArrVerifyPairSpec xs m Q X → Func.wp Γ sc_arr_verify_ext_body xs m Q X := by
  rintro ⟨statePtr, soff, saTid, sbTid, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     stepIdx, step, R, hst, hinv, htyp, hstepIdx, hstep0, hconclLt, hsoffEq, hm, hQ⟩
  subst hst; unfold Func.wp sc_arr_verify_ext_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm
  have hinv0 := hinv
  obtain ⟨hprob, _, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hnnLt := hpv.nNodes_lt
  sym =>
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · ftactic =>
        have hsaLt : saTid.toNat < prob.nodes.size := by bv_omega
        have hsbLt : sbTid.toNat < prob.nodes.size := by bv_omega
        obtain ⟨na, hna, haa0, haa1, haop, haar, _⟩ := hpv.node_get saTid.toNat hsaLt
        obtain ⟨nb, hnb, hba0, hba1, hbop, hbar, _⟩ := hpv.node_get sbTid.toNat hsbLt
      fcall hProbSec
      ftactic =>
        have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
          (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
        generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (2 : BitVec 64).toNat) = nodeOff
        rw [hgn] at hnoEq; clear hgn
        change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        have haopE := rd32Bv64_u16_of_off (nodeOff + saTid * 16 + 8) (by bv_omega) haop
        have haarE := rd32Bv64_hi16_u16_of_off (nodeOff + saTid * 16 + 8) (by bv_omega) haar
        have hbopE := rd32Bv64_u16_of_off (nodeOff + sbTid * 16 + 8) (by bv_omega) hbop
        have hbarE := rd32Bv64_hi16_u16_of_off (nodeOff + sbTid * 16 + 8) (by bv_omega) hbar
        generalize hgaw : rd32Bv64 probBytes (nodeOff + saTid * 16 + 8).toNat = aw2Bv
        generalize hgbw : rd32Bv64 probBytes (nodeOff + sbTid * 16 + 8).toNat = bw2Bv
        rw [hgaw] at haopE haarE; rw [hgbw] at hbopE hbarE; clear hgaw hgbw
      fsteps_nogrp
      · tactic => exact hret0
      · tactic => exact hret0
      · tactic => exact hret0
      · tactic => exact hret0
      · ftactic =>
          have haOp : na.op = NodeOp.arraySelect.toUInt16 :=
            u16_eq_of_toNat (by change na.op.toNat = 0x0080; bv_omega)
          have haAr : na.ar = .inline2 := arityCode_eq_inline2_of_shr16 haarE (by assumption)
          have hbOp : nb.op = NodeOp.arraySelect.toUInt16 :=
            u16_eq_of_toNat (by change nb.op.toNat = 0x0080; bv_omega)
          have hbAr : nb.ar = .inline2 := arityCode_eq_inline2_of_shr16 hbarE (by assumption)
          have ⟨_, hkLt⟩ := inline2_children_lt hwf hsaLt hna haAr
        fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
        fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have haE := rd32Bv64_u32_of_off (nodeOff + saTid * 16) (by bv_omega) haa0
          have hkE := rd32Bv64_u32_of_off (nodeOff + saTid * 16 + 4) (by bv_omega) haa1
          have hbE := rd32Bv64_u32_of_off (nodeOff + sbTid * 16) (by bv_omega) hba0
          have hk2E := rd32Bv64_u32_of_off (nodeOff + sbTid * 16 + 4) (by bv_omega) hba1
          generalize hga : rd32Bv64 probBytes (nodeOff + saTid * 16).toNat = aBv
          generalize hgk : rd32Bv64 probBytes (nodeOff + saTid * 16 + 4).toNat = kBv
          generalize hgb : rd32Bv64 probBytes (nodeOff + sbTid * 16).toNat = bBv
          generalize hgk2 : rd32Bv64 probBytes (nodeOff + sbTid * 16 + 4).toNat = k2Bv
          rw [hga] at haE; rw [hgk] at hkE; rw [hgb] at hbE; rw [hgk2] at hk2E
          clear hga hgk hgb hgk2
          have hkSz : kBv.toNat < prob.nodes.size := by omega
          obtain ⟨nk, hnk, hka0, hka1, hkop, hkar, _⟩ := hpv.node_get kBv.toNat hkSz
        fsteps_nogrp
        · tactic => exact hret0
        · fsteps_nogrp; fcall hRd32
          ftactic =>
            have hkopE := rd32Bv64_u16_of_off (nodeOff + kBv * 16 + 8) (by bv_omega) hkop
            have hkarE := rd32Bv64_hi16_u16_of_off (nodeOff + kBv * 16 + 8) (by bv_omega) hkar
            generalize hgkw : rd32Bv64 probBytes (nodeOff + kBv * 16 + 8).toNat = kw2Bv
            rw [hgkw] at hkopE hkarE; clear hgkw
          fsteps_nogrp
          · tactic => exact hret0
          · tactic => exact hret0
          · ftactic =>
              have hkOp : nk.op = NodeOp.arrayDeqDiff.toUInt16 :=
                u16_eq_of_toNat (by change nk.op.toNat = 0x0094; bv_omega)
              have hkAr : nk.ar = .inline2 := arityCode_eq_inline2_of_shr16 hkarE (by assumption)
            fsteps_nogrp; fcall hRd32
            ftactic =>
              have hka0E := rd32Bv64_u32_of_off (nodeOff + kBv * 16) (by bv_omega) hka0
              generalize hgka0 : rd32Bv64 probBytes (nodeOff + kBv * 16).toNat = ka0Bv
              rw [hgka0] at hka0E; clear hgka0
            fsteps_nogrp
            · tactic => exact hret0
            · fcall hRd32
              ftactic =>
                have hka1E := rd32Bv64_u32_of_off (nodeOff + kBv * 16 + 4) (by bv_omega) hka1
                generalize hgka1 : rd32Bv64 probBytes (nodeOff + kBv * 16 + 4).toNat = ka1Bv
                rw [hgka1] at hka1E; clear hgka1
              fsteps_nogrp
              · tactic => exact hret0
              · fcall hJust; rename_i rcAB hrcAB01 hrcABOk; fsteps_nogrp
                · tactic => exact hret0
                · fcall hJust; rename_i rcSAB hrcSAB01 hrcSABOk; fsteps_nogrp
                  tactic =>
                    refine hQ rcSAB hrcSAB01 fun h1 =>
                      stepConclSound_of_probContra hwf htyp hstep0 hconclLt
                        fun M hM hF hnc => ?_
                    have habNe : evalDagNode (probToDag prob) M (defaultVarEnv M) aBv.toNat ≠
                        evalDagNode (probToDag prob) M (defaultVarEnv M) bBv.toNat := by
                      simpa using hrcABOk (hrcAB01.resolve_left (by bv_omega)) M hM hF hnc
                    have hsabEq : evalDagNode (probToDag prob) M (defaultVarEnv M) saTid.toNat =
                        evalDagNode (probToDag prob) M (defaultVarEnv M) sbTid.toNat := by
                      simpa using hrcSABOk h1 M hM hF hnc
                    rw [haE, hbE] at habNe
                    have hkbEq : nb.a1 = na.a1 := u32_eq_of_toNat (by bv_omega)
                    have hkaEq : nk.a0 = na.a0 := u32_eq_of_toNat (by bv_omega)
                    have hkb2Eq : nk.a1 = nb.a0 := u32_eq_of_toNat (by bv_omega)
                    have hsaU := u32_ofNat_toNat (n := saTid.toNat) (by omega)
                    have hsbU := u32_ofNat_toNat (n := sbTid.toNat) (by omega)
                    exact array_ext_contra hwf htyp M (defaultVarEnv M)
                      ⟨na.a1,
                        ⟨na, by rwa [hsaU], haOp, haAr, rfl, rfl⟩,
                        ⟨nb, by rwa [hsbU], hbOp, hbAr, rfl, hkbEq⟩,
                        ⟨nk, by rwa [← hkE], hkOp, hkAr, hkaEq, hkb2Eq⟩⟩
                      habNe (by rw [hsaU, hsbU]; exact hsabEq)

private theorem stepOp_array_of_range {opc : UInt16}
    (hlo : 0x00B0 ≤ opc.toNat) (hhi : opc.toNat ≤ 0x00B3) :
    ∃ op : StepOp, StepOp.ofUInt16? opc = some op ∧
      (op == .arraysReadOverWrite || op == .arraysReadOverWriteContra ||
       op == .arraysReadOverWrite1 || op == .arraysExt) = true := by
  have hcases : opc.toNat = 0x00B0 ∨ opc.toNat = 0x00B1 ∨ opc.toNat = 0x00B2 ∨
      opc.toNat = 0x00B3 := by omega
  rcases hcases with h | h | h | h
  · have : opc = 0x00B0 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.arraysReadOverWrite, rfl, rfl⟩
  · have : opc = 0x00B1 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.arraysReadOverWriteContra, rfl, rfl⟩
  · have : opc = 0x00B2 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.arraysReadOverWrite1, rfl, rfl⟩
  · have : opc = 0x00B3 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.arraysExt, rfl, rfl⟩

/-- **Top-level FrameCalc WP proof for `sc_check_array` (`0x00B0..0x00B3`) (`<= std3`).** -/
public theorem sc_check_array_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hRow1 : Γ.Has "sc_arr_check_row1" scArrCheckRow1Spec)
    (hFindRow2 : Γ.Has "sc_arr_find_row2_cand" scArrFindRow2CandSpec)
    (hVerRow2 : Γ.Has "sc_arr_verify_row2" scArrVerifyPairSpec)
    (hFindExt : Γ.Has "sc_arr_find_ext_cand" scArrProbScan4Spec)
    (hVerExt : Γ.Has "sc_arr_verify_ext" scArrVerifyPairSpec) :
    ∀ xs m Q X, scCheckArraySpec xs m Q X → Func.wp Γ sc_check_array_body xs m Q X := by
  rintro ⟨statePtr, stepIdx, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs,
     R, hst, hstepEq, hstepLt, hinv, hm, hQ⟩
  subst hst; unfold Func.wp sc_check_array_body
  have hret0 : Q (0, ()) mem := hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm
  have hinv0 := hinv
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hstepB := hcv.step_bound
  sym =>
    fsteps_nogrp; fcall hCertSec; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hstoEq := certSecOff_bv64_toNat hch (5 : BitVec 64) (by simp [certSecOff]; omega)
      have hswEq := rd32Bv64_eq_of_off (32 : BitVec 64) rfl hcv.stepWords_eq
      generalize hg0 : BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
        (5 : BitVec 64).toNat) = stepOff
      generalize hg1 : rd32Bv64 certBytes (32 : BitVec 64).toNat = swBv
      rw [hg0] at hstoEq; rw [hg1] at hswEq; clear hg0 hg1
      change stepOff.toNat = cert.hdr.layout.stepOff at hstoEq
    fcall hFindStep; rename_i soff hsoffPos; fsteps_nogrp
    · tactic => exact hret0
    · ftactic =>
        obtain ⟨_, rfl, _, rfl⟩ := hsoffPos (by bv_omega)
        obtain ⟨step, hstep, hwEnd, hopcW, hflgW, hconclW, _, _, _, _, _, _, _⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        have hsoffEq : (BitVec.ofNat 64 (stepOff.toNat +
            4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat)).toNat =
            cert.hdr.layout.stepOff +
              4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat := by
          rw [hstoEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        generalize hgs : BitVec.ofNat 64 (stepOff.toNat +
          4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat) = soffBv
        rw [hgs] at hsoffEq; clear hgs
      fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        have hopcEq := rd32Bv64_u16_of_off soffBv (by bv_omega) hopcW
        have hflgEq := rd32Bv64_hi16_u16_of_off soffBv (by bv_omega) hflgW
        have hconclEq := rd32Bv64_u32_of_off (soffBv + 4) (by bv_omega) hconclW
        generalize hgw0 : rd32Bv64 certBytes soffBv.toNat = w0Bv
        generalize hgc : rd32Bv64 certBytes (soffBv + 4).toNat = conclBv
        rw [hgw0] at hopcEq hflgEq; rw [hgc] at hconclEq; clear hgw0 hgc
      fsteps_nogrp
      · tactic => exact hret0
      · tactic => exact hret0
      · tactic => exact hret0
      · tactic => exact hret0
      · ftactic =>
          have hopcLo : 0x00B0 ≤ step.hdr.opc.toNat := by
            have : ¬(w0Bv &&& 65535#64).toNat < 176 := by assumption
            omega
          have hopcHi : step.hdr.opc.toNat ≤ 0x00B3 := by
            have : ¬179 < (w0Bv &&& 65535#64).toNat := by assumption
            omega
          obtain ⟨arrOp, harrOp, harrIs⟩ := stepOp_array_of_range hopcLo hopcHi
          have hconclLt : conclBv.toNat < prob.nodes.size := by bv_omega
          have hconclLtHdr : step.hdr.concl.toNat < prob.nodes.size := by omega
          have hstepIdx : stepIdx.toNat = st.curStep.toNat := hstepEq
        fcall hTyped; rename_i rcT hrcT01 hrcTOk
        ftactic =>
          refine wp_let_cmp_eq_imm_ret0 hret0 fun hrcTNe => ?_
          have htyp : ProbTyped prob := by
            have h1 : rcT = 1#64 := hrcT01.resolve_left (by dsimp at hrcTNe; exact hrcTNe)
            exact ⟨le_refl _, fun i hi => (hrcTOk h1).2 i (by omega)⟩
          have hQ' : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
              (rc = 1#64 → StepConclSound prob cert factTerms stepIdx.toNat) →
              Q (rc, ()) mem := fun rc h01 hok =>
            hQ rc mem h01 hm fun h1 =>
              ⟨⟨step, arrOp, hstep, harrOp, harrIs⟩, hok h1⟩
          sym =>
            fsteps_nogrp
            · fcall hRow1; rename_i rc1 hrc101 hrc1Ok; fsteps_nogrp
              tactic => exact hQ' rc1 hrc101 hrc1Ok
            · ftactic =>
                refine wp_join_grp_mem (fun _ => True) ?_ ?_
              · ftactic => rintro _ _
                fcall hFindRow2; fsteps_nogrp
                · tactic => exact hret0
                · fsteps_nogrp; fcall hVerRow2; rename_i rc2 hrc201 hrc2Ok; fsteps_nogrp
                  tactic => exact hQ' rc2 hrc201 hrc2Ok
              · ftactic => rintro Jr2 hJr2
                fsteps_nogrp
                · tactic => exact trivial
                · tactic => exact trivial
                · fsteps_nogrp; fcall hProbSec; fsteps_nogrp; fcall hProbSec
                  ftactic =>
                    have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
                      (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
                    have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
                      (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
                    generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                      (2 : BitVec 64).toNat) = nodeOff
                    generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                      (3 : BitVec 64).toNat) = poolOff
                    rw [hgn] at hnoEq; rw [hgp] at hpoEq; clear hgn hgp
                    change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
                    change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
                  fcall hFindExt; fsteps_nogrp
                  · tactic => exact hret0
                  · fsteps_nogrp; fcall hVerExt; rename_i rc3 hrc301 hrc3Ok; fsteps_nogrp
                    tactic => exact hQ' rc3 hrc301 hrc3Ok

/-! ## 4. `rulesArray_tableImpl` & Standalone Closed `sundanceArrayCheckModule_ok` (`<= std3`) -/

/-- Segment certificate for all `16` functions in `Sundance/Check/RulesArray.lean`. -/
public theorem rulesArray_tableImpl (Γ : Env)
    (hVal : Γ.Sat validateSpecs) (hArr : Γ.Sat rulesArraySpecs) :
    TableImpl Γ RulesArray.fns rulesArraySpecs := by
  have hRd32     := has_sc_rd32 hVal
  have hProbSec  := has_sc_prob_section_off hVal
  have hCertSec  := has_sc_cert_section_off hVal
  have hFindStep := has_sc_find_step_off hVal
  have hTyped    := has_sc_check_prob_typed hVal
  have hUnwrap   := has_sc_arr_unwrap_not hArr
  have hEqM      := has_sc_arr_eq_matches hArr
  have hLitEq    := has_sc_arr_lit_justifies_eq hArr
  have hJust     := has_sc_arr_justify_eq hArr
  have hEqJ      := has_sc_arr_eq_or_just hArr
  have hFindEq   := has_sc_arr_find_pos_eq hArr
  have hVer1     := has_sc_arr_verify_row1_dir hArr
  have hRow1     := has_sc_arr_check_row1 hArr
  have hMatch2   := has_sc_arr_match_row2_dir hArr
  have hTry2     := has_sc_arr_try_row2_lit hArr
  have hFind2    := has_sc_arr_find_row2_cand hArr
  have hVer2     := has_sc_arr_verify_row2 hArr
  have hTryExt   := has_sc_arr_try_ext_lit hArr
  have hFindExt  := has_sc_arr_find_ext_cand hArr
  have hVerExt   := has_sc_arr_verify_ext hArr
  dsimp only [TableImpl, RulesArray.fns, rulesArraySpecs]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, sc_arr_unwrap_not_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_eq_matches_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_lit_justifies_eq_wp Γ hUnwrap hEqM⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_justify_eq_wp Γ hRd32 hProbSec hLitEq⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_eq_or_just_wp Γ hJust⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_find_pos_eq_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_verify_row1_dir_wp Γ hRd32 hProbSec hJust hEqJ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_check_row1_wp Γ hRd32 hProbSec hFindEq hVer1⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_match_row2_dir_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_try_row2_lit_wp Γ hRd32 hUnwrap hMatch2⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_find_row2_cand_wp Γ hRd32 hProbSec hTry2⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_verify_row2_wp Γ hRd32 hProbSec hMatch2 hJust⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_try_ext_lit_wp Γ hRd32 hUnwrap⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_find_ext_cand_wp Γ hRd32 hTryExt⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_arr_verify_ext_wp Γ hRd32 hProbSec hJust⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_array_wp Γ hRd32 hProbSec hCertSec hFindStep hTyped
       hRow1 hFind2 hVer2 hFindExt hVerExt⟩,
     trivial⟩

/-- Standalone function list pairing `Validate.fns` (`36` fns) + `RulesArray.fns` (`16` fns). -/
@[expose] public def sundanceArrayCheckFns : List Fn :=
  Validate.fns ++ RulesArray.fns

/-- Standalone `52`-row specification table matching `sundanceArrayCheckFns`. -/
@[expose] public def sundanceArrayCheckSpecs : List SpecEntry :=
  validateSpecs ++ rulesArraySpecs

/-- Closed, acyclic, zero-extern, zero-exit standalone `Module` for `Validate + RulesArray`. -/
@[expose] public def sundanceArrayCheckMod : Module :=
  { fns := sundanceArrayCheckFns, externs := [], exits := [] }

/-- Contract environment for `sundanceArrayCheckMod`. -/
@[expose] public def sundanceArrayCheckEnv : Env :=
  Env.ofTable sundanceArrayCheckSpecs

public theorem sundanceArrayCheckMod_checkAcyclic :
    sundanceArrayCheckMod.checkAcyclic = true := by
  sundance_kernel_rfl

public theorem sundanceArrayCheckMod_externs :
    sundanceArrayCheckMod.externs = [] := rfl

public theorem sundanceArrayCheckSpecs_sigs :
    sundanceArrayCheckSpecs.map SpecEntry.sig = sundanceArrayCheckFns.map Fn.sig := by
  simp [sundanceArrayCheckSpecs, sundanceArrayCheckFns, List.map_append,
    validateSpecs_sigs, rulesArraySpecs_sigs]

public theorem sundanceArrayCheckSpecs_names :
    sundanceArrayCheckSpecs.map SpecEntry.name = sundanceArrayCheckFns.map Fn.name :=
  names_eq_of_sigs_eq sundanceArrayCheckSpecs_sigs

public theorem sundanceArrayCheckSpecs_nodup :
    (sundanceArrayCheckSpecs.map SpecEntry.name).Nodup := by
  rw [sundanceArrayCheckSpecs_names]
  exact Module.fns_namesNodup_of_checkAcyclic sundanceArrayCheckMod_checkAcyclic

public theorem sundanceArrayCheckFns_wf : ∀ f ∈ sundanceArrayCheckFns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with hV | hA
  · exact Validate.fns_wf f hV
  · exact RulesArray.fns_wf f hA

/-- **Closed `ModuleOk` for the `52`-function standalone `Validate + RulesArray` checker
(`<= std3`, `0` externs, `0` exits).** -/
public theorem sundanceArrayCheckModule_ok :
    ModuleOk sundanceArrayCheckEnv sundanceArrayCheckMod := by
  have hSat : sundanceArrayCheckEnv.Sat sundanceArrayCheckSpecs :=
    Env.Sat.ofTable_self sundanceArrayCheckSpecs_nodup
  have hImpl : TableImpl sundanceArrayCheckEnv sundanceArrayCheckFns sundanceArrayCheckSpecs :=
    TableImpl.append_sigs
      (validate_tableImpl sundanceArrayCheckEnv hSat.left)
      validateSpecs_sigs
      (rulesArray_tableImpl sundanceArrayCheckEnv hSat.left hSat.right)
  have hFnNd : (sundanceArrayCheckFns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic sundanceArrayCheckMod_checkAcyclic
  have hSound := Env.ofTable_sound hFnNd hImpl
  exact Module.moduleOk_of_checkAcyclic sundanceArrayCheckMod_checkAcyclic
    sundanceArrayCheckFns_wf hSound

end LeanQbe.T.Examples.Sundance.Proofs.Check
