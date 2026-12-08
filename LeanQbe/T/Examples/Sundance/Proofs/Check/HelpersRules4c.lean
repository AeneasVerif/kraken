/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
public import LeanQbe.T.Examples.Sundance.Proofs.Check.FastWp
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules1
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules2a
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules2b
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules3a
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules3b
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules4a
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules4b
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proof: `sc_check_dt_quant` & `rules_tableImpl` (`HelpersRules4c`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the top-level
DT/quantifier dispatcher `sc_check_dt_quant` against frozen `scCheckDtQuantSpec`, and packages
the `16`-function `rules_tableImpl` certificate covering all of `Sundance/Check/Rules.lean`.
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
open LeanQbe.T.Examples.Sundance.Check.Rules
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem stepOp_dt_of_toNat {opc : UInt16}
    (h : opc.toNat = 0x00D0 ∨ opc.toNat = 0x00D1 ∨ opc.toNat = 0x00D2 ∨ opc.toNat = 0x00D3 ∨
      opc.toNat = 0x00D4 ∨ opc.toNat = 0x00D6 ∨ opc.toNat = 0x00D7) :
    ∃ op : StepOp, StepOp.ofUInt16? opc = some op ∧ isDtStepOp op = true := by
  rcases h with h | h | h | h | h | h | h
  · have : opc = 0x00D0 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.dtSplit, rfl, rfl⟩
  · have : opc = 0x00D1 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.dtInjective, rfl, rfl⟩
  · have : opc = 0x00D2 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.dtClash, rfl, rfl⟩
  · have : opc = 0x00D3 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.dtCollapseSelector, rfl, rfl⟩
  · have : opc = 0x00D4 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.dtCollapseTester, rfl, rfl⟩
  · have : opc = 0x00D6 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.dtCycle, rfl, rfl⟩
  · have : opc = 0x00D7 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.dtTesterSplit, rfl, rfl⟩

private theorem stepOp_quant_of_toNat {opc : UInt16}
    (h : opc.toNat = 0x00C0 ∨ opc.toNat = 0x00C1 ∨ opc.toNat = 0x00C2) :
    ∃ op : StepOp, StepOp.ofUInt16? opc = some op ∧ isQuantStepOp op = true := by
  rcases h with h | h | h
  · have : opc = 0x00C0 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.instantiate, rfl, rfl⟩
  · have : opc = 0x00C1 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.skolemize, rfl, rfl⟩
  · have : opc = 0x00C2 := u16_eq_of_toNat (by simpa using h); subst this
    exact ⟨.skolemIntro, rfl, rfl⟩

private theorem quant_node_typed_info {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {qTid : Nat} {nq : NodeRec}
    (hqLt : qTid < prob.nodes.size) (hnq : prob.nodes[qTid]? = some nq)
    (hoQ : nq.op = NodeOp.forallOp.toUInt16 ∨ nq.op = NodeOp.existsOp.toUInt16)
    (haQ : nq.ar = .pooled) :
    2 ≤ nq.a1.toNat ∧
    nq.a0.toNat + nq.a1.toNat ≤ prob.pool.size ∧
    (∀ k < nq.a1.toNat - 1, ∃ vtid, prob.pool[nq.a0.toNat + k]? = some vtid ∧
      ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
        vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
        ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
          srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId) ∧
    (∃ bodyTid, prob.pool[nq.a0.toNat + (nq.a1.toNat - 1)]? = some bodyTid ∧
      bodyTid.toNat < qTid) := by
  have hpb := pool_bound_of_typed_pooled htyp hqLt hnq haQ
  obtain ⟨nq', hnq', _, _, hbody⟩ := htyp.2 qTid hqLt
  rw [hnq, Option.some.injEq] at hnq'; subst nq'
  rw [haQ] at hbody
  obtain ⟨_, hcases⟩ := hbody
  have hqInfo : 2 ≤ nq.a1.toNat ∧
      ∀ k < nq.a1.toNat - 1, ∃ vtid, prob.pool[nq.a0.toNat + k]? = some vtid ∧
        ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
          vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
          ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
            srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId := by
    rcases hcases with ⟨_, hge2, _, hvars⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩
    · exact ⟨hge2, hvars⟩
    · rcases hoQ with h | h <;> (rw [h] at ho; simp [NodeOp.toUInt16] at ho)
    · rcases ho with ho | ho | ho <;> rcases hoQ with h | h <;>
        (rw [h] at ho; simp [NodeOp.toUInt16] at ho)
    · rcases hoQ with h | h <;> (rw [h] at ho; simp [NodeOp.toUInt16] at ho)
    · rcases hoQ with h | h <;> (rw [h] at ho; simp [NodeOp.toUInt16] at ho)
  have hge2 := hqInfo.1
  have hlast : nq.a0.toNat + (nq.a1.toNat - 1) < prob.pool.size := by omega
  have hbp : prob.pool[nq.a0.toNat + (nq.a1.toNat - 1)]? =
      some prob.pool[nq.a0.toNat + (nq.a1.toNat - 1)] := Array.getElem?_eq_getElem hlast
  have hmem : (prob.pool[nq.a0.toNat + (nq.a1.toNat - 1)]'hlast).toNat ∈
      dagNodeChildIds (probToDag prob) nq := by
    unfold dagNodeChildIds; rw [haQ]; simp only [probToDag, List.mem_map]
    refine ⟨prob.pool[nq.a0.toNat + (nq.a1.toNat - 1)]'hlast, ?_, rfl⟩
    rw [Array.mem_toList_iff, Array.mem_iff_getElem]
    refine ⟨nq.a1.toNat - 1, by simp only [Array.size_extract]; omega, ?_⟩
    rw [Array.getElem_extract]
  have hlt := (hwf.1.2 qTid hqLt nq hnq).2.2 _ hmem
  exact ⟨hge2, hpb, hqInfo.2, _, hbp, hlt⟩

private theorem dt_concl_sound_of_eval {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep} {conclBv : BitVec 64}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep0 : cert.steps[stepIdx]? = some step)
    (hconclEq : conclBv.toNat = step.hdr.concl.toNat)
    (hconclLt : conclBv.toNat < prob.nodes.size)
    (hconcl32 : conclBv.toNat < 2 ^ 32)
    (heval : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
      evalBoolNode (probToDag prob) M ρ (UInt32.ofNat conclBv.toNat)) :
    StepConclSound prob cert factTerms stepIdx := by
  apply stepConclSound_of_probDag hwf htyp hstep0 (by omega)
  intro M hM _
  have hc : UInt32.ofNat conclBv.toNat = step.hdr.concl :=
    u32_eq_of_toNat (by rw [u32_ofNat_toNat hconcl32, hconclEq])
  have h1 := heval M (defaultVarEnv M) hM.1
  rwa [hc] at h1

private theorem sc_check_dt_quant_dt (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hDtSplit : Γ.Has "sc_check_dt_split" scCheckDtSplitSpec)
    (hDtCore : Γ.Has "sc_check_dt_core" scCheckDtCoreSpec)
    (hDtCycle : Γ.Has "sc_check_dt_cycle" scCheckDtCycleSpec)
    {statePtr stepIdx : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {step : DecodedStep}
    (hst : statePtr = st.workPtr) (hstepLt : stepIdx.toNat < cert.steps.size)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hdtOpc : step.hdr.opc.toNat = 0x00D0 ∨ step.hdr.opc.toNat = 0x00D1 ∨
      step.hdr.opc.toNat = 0x00D2 ∨ step.hdr.opc.toNat = 0x00D3 ∨
      step.hdr.opc.toNat = 0x00D4 ∨ step.hdr.opc.toNat = 0x00D6 ∨ step.hdr.opc.toNat = 0x00D7)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
          StepOp.ofUInt16? s.hdr.opc = some op ∧
          (isDtStepOp op = true ∨ isQuantStepOp op = true)) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ⟨⟩) m') :
    Func.wp Γ sc_check_dt_quant_body (statePtr, stepIdx, ()) mem Q X := by
  subst hst; unfold Func.wp sc_check_dt_quant_body
  obtain ⟨dtOp, hdtOp, hdtIs⟩ := stepOp_dt_of_toNat hdtOpc
  have hQ' : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ()) mem :=
    fun rc h01 hok => hQ rc mem h01 hm fun h1 =>
      ⟨⟨step, dtOp, hstep0, hdtOp, Or.inl hdtIs⟩, hok h1⟩
  have hret0 : Q (0, ()) mem := hQ' 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm; clear hQ hm
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hnnLt := hpv.nNodes_lt; have hstepB := hcv.step_bound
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, hpremSz, hargSz, _, _, _⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        rw [hstep0, Option.some.injEq] at hstep; subst step'
        have hsoffEq : (BitVec.ofNat 64 (stepOff.toNat +
            4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat)).toNat =
            cert.hdr.layout.stepOff +
              4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat := by
          rw [hstoEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        generalize hgs : BitVec.ofNat 64 (stepOff.toNat +
          4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat) = soffBv
        rw [hgs] at hsoffEq; clear hgs
      fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
      fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        have hopcEq := rd32Bv64_u16_of_off soffBv (by bv_omega) hopcW
        have hconclEq := rd32Bv64_u32_of_off (soffBv + 4) (by bv_omega) hconclW
        have hnpEq := rd32Bv64_u32_of_off (soffBv + 8) (by bv_omega) hnpW
        have hnaEq := rd32Bv64_u32_of_off (soffBv + 12) (by bv_omega) hnaW
        generalize hgw0 : rd32Bv64 certBytes soffBv.toNat = w0Bv
        generalize hgc : rd32Bv64 certBytes (soffBv + 4).toNat = conclBv
        generalize hgp : rd32Bv64 certBytes (soffBv + 8).toNat = npBv
        generalize hga : rd32Bv64 certBytes (soffBv + 12).toNat = naBv
        rw [hgw0] at hopcEq; rw [hgc] at hconclEq; rw [hgp] at hnpEq; rw [hga] at hnaEq
        clear hgw0 hgc hgp hga
      fsteps_nogrp
      · tactic => exact hret0
      · ftactic =>
          have hconclLt : conclBv.toNat < prob.nodes.size := by bv_omega
        fcall hTyped; rename_i rcT hrcT01 hrcTOk; fsteps_nogrp
        · tactic => exact hret0
        · ftactic =>
            have htyp : ProbTyped prob := by
              have h1 : rcT = 1#64 := by
                rcases hrcT01 with rfl | rfl
                · exact absurd rfl (by assumption)
                · rfl
              exact ⟨le_refl _, fun i hi => (hrcTOk h1).2 i (by omega)⟩
          fcall hProbSec; fsteps_nogrp; fcall hProbSec; fsteps_nogrp
          fcall hProbSec; fsteps_nogrp; fcall hRd32
          ftactic =>
            have hnb := hpv.node_bound; have hpb := hpv.pool_bound
            have hdb := hpv.dt_bound; have hlt := hpv.len_lt
            have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
              (by change prob.hdr.layout.nodeOff < _; omega)
            have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
              (by change prob.hdr.layout.poolOff < _; omega)
            have hdoEq := probSecOff_bv64_toNat hph (7 : BitVec 64)
              (by change prob.hdr.layout.dtOff < _; omega)
            have hndtEq := rd32Bv64_eq_of_off (36 : BitVec 64) rfl hpv.nDt_eq
            generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (2 : BitVec 64).toNat) = nodeOff
            generalize hgp2 : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (3 : BitVec 64).toNat) = poolOff
            generalize hgd : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (7 : BitVec 64).toNat) = dtOff
            generalize hgnd : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
            rw [hgn] at hnoEq; rw [hgp2] at hpoEq; rw [hgd] at hdoEq; rw [hgnd] at hndtEq
            clear hgn hgp2 hgd hgnd
            change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
            change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
            change dtOff.toNat = prob.hdr.layout.dtOff at hdoEq
            refine wp_join_grp_mem (fun _ => True) ?_ ?_
          · ftactic => rintro _ _
            fcall hDtSplit; rename_i rcS hrcS01 hrcSOk; fsteps_nogrp
            tactic =>
              exact hQ' rcS hrcS01 fun h1 =>
                dt_concl_sound_of_eval hwf htyp hstep0 hconclEq hconclLt (by omega) (hrcSOk h1)
          · tactic =>
              rintro J1 hJ1
              refine wp_let_cmp_eq_imm_split (fun _ => by simp only [wp]; exact hJ1 () trivial)
                fun hne0 => ?_
              refine wp_let_cmp_eq_imm_split (fun _ => by simp only [wp]; exact hJ1 () trivial)
                fun hne7 => ?_
              refine wp_join_grp_mem (fun _ => True) ?_ ?_
              · rintro _ _
                sym =>
                  fcall hDtCore; rename_i rcK hrcK01 hrcKOk; fsteps_nogrp
                  tactic =>
                    exact hQ' rcK hrcK01 fun h1 =>
                      dt_concl_sound_of_eval hwf htyp hstep0 hconclEq hconclLt
                        (by omega) (hrcKOk h1)
              · rintro J2 hJ2
                refine wp_let_cmp_eq_imm_split (fun _ => by simp only [wp]; exact hJ2 () trivial)
                  fun hne2 => ?_
                refine wp_let_cmp_eq_imm_split (fun _ => by simp only [wp]; exact hJ2 () trivial)
                  fun hne1 => ?_
                refine wp_let_cmp_eq_imm_split (fun _ => by simp only [wp]; exact hJ2 () trivial)
                  fun hne3 => ?_
                refine wp_let_cmp_eq_imm_split (fun _ => by simp only [wp]; exact hJ2 () trivial)
                  fun hne4 => ?_
                refine wp_let_cmp_eq_imm_split (fun _ => ?_) (fun hne6 => by
                  exfalso
                  rcases hdtOpc with h | h | h | h | h | h | h <;> bv_omega)
                simp only [wp]
                refine ⟨fun r m' => Q r m', X, hDtCycle _ mem _ X
                  ⟨prob, cert, probBytes, certBytes, step, _,
                    by dsimp only [Arg.val]; framecalc using hmW,
                    hprob, hwf, htyp, hcert, hdoEq, hconclLt,
                    by dsimp only [Arg.val]; rw [hpremSz, hargSz, hsoffEq]; omega,
                    by dsimp only [Arg.val]; rw [hpremSz, hnpW]; congr 2; rw [hsoffEq]; omega,
                    by dsimp only [Arg.val]; rw [hargSz, hnaW]; congr 2; rw [hsoffEq]; omega,
                    fun rcC hrcC01 hrcCOk =>
                      hQ' rcC hrcC01 fun h1 =>
                        dt_concl_sound_of_eval hwf htyp hstep0 hconclEq hconclLt
                          (by omega) (hrcCOk h1)⟩,
                  fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_let_mul_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var a, Arg.imm c, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_add_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_sub_imm_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var a, Arg.imm c, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_add_imm_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm c, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_add_imm_rd32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {bufPtr base d : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes bufPtr bs ⋆ R) m) (hlen : bs.length < 2 ^ 60)
    (hoff : (base + d).toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (rd32Bv64 bs (base + d).toNat, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var base, Arg.imm d, ())) fun p =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var bufPtr, Arg.var p.fst, ()) k) m :=
  wp_let_add_imm_bv (wp_rd32_at hRd32 hm hlen hoff hk)

private theorem wp_let_and_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a &&& c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (Arg.var a, Arg.imm c, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_lshr_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a c : BitVec 64} {n : Nat} (hn : c.toNat = n) (h64 : n < 64)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a >>> n, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (Arg.var a, Arg.imm c, ())) k) m := by
  have hc : c.toNat % 64 = n := by rw [hn, Nat.mod_eq_of_lt h64]
  sym => fsteps_nogrp; tactic => simpa only [hc] using hk

private theorem wp_let_cmp_ult_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a c : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hge : c.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.imm c, ()))
      fun ⟨r, ⟨⟩⟩ => .jnz (Arg.var r) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hge (by omega)

private theorem wp_unwrap_not_at_r4c {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {prob : SundanceProb} {probBytes : List UInt8} {probPtr nodeOff tid : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hno : nodeOff.toNat = prob.hdr.layout.nodeOff) (htid : tid.toNat < prob.nodes.size)
    (hk : ∀ r, (r ≠ 0xFFFFFFFF#64 →
      ∃ n, prob.nodes[tid.toNat]? = some n ∧ n.op = NodeOp.not.toUInt16 ∧
        n.ar = .inline1 ∧ r.toNat = n.a0.toNat ∧ n.a0.toNat < prob.nodes.size) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "sc_unwrap_not"
      (Arg.var probPtr, Arg.var nodeOff, Arg.var tid, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hUnwrap (probPtr, nodeOff, tid, ()) m _ X
      ⟨prob, probBytes, R, hm, hprob, hwf, hno, htid, fun r h => hk r h⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_dt_quant_subst_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hSubst : Γ.Has "sc_check_subst_iter" scCheckSubstIterSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {wantOp : BitVec 64}
    {nodeOff poolOff qTidBv instBv naBv argsOff : BitVec 64}
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (htyp : ProbTyped prob)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hqLt : qTidBv.toNat < prob.nodes.size) (hinstLt : instBv.toNat < prob.nodes.size)
    (_hnaPos : 1 ≤ naBv.toNat) (hargsB : argsOff.toNat + 4 * naBv.toNat ≤ certBytes.length)
    (hwant : wantOp = 0x00A0#64 ∨ wantOp = 0x00A1#64)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hret0 : Q (0#64, ()) mem)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        ∃ nq, prob.nodes[qTidBv.toNat]? = some nq ∧
          nq.op.toNat = wantOp.toNat ∧ nq.ar = .pooled ∧ 2 ≤ nq.a1.toNat ∧
          ∃ bodyTid, prob.pool[nq.a0.toNat + (nq.a1.toNat - 1)]? = some bodyTid ∧
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            ∃ (vs : List (Nat × SmtSort)) (args : M.Args (vs.map Prod.snd)),
              decodeBinderVars (probToDag prob) nq.a0.toNat (nq.a1.toNat - 1) = some vs ∧
              evalDagNode (probToDag prob) M (ρ.updateList vs args) bodyTid.toNat =
                evalDagNode (probToDag prob) M ρ instBv.toNat) → Q (rc, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (Arg.var qTidBv, Arg.imm 16, ())) fun o16 =>
       .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var o16.fst, ())) fun qrec =>
       .let_ (Op.mk (.add i64) (Arg.var qrec.fst, Arg.imm 8, ())) fun p8 =>
       .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
         (Arg.var st.probPtr, Arg.var p8.fst, ()) fun qw2 =>
       .let_ (Op.mk (.and i64) (Arg.var qw2.fst, Arg.imm 0xFFFF, ())) fun qop =>
       .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var qop.fst, Arg.imm wantOp, ()))
         fun c1 =>
       .jnz (Arg.var c1.fst) (.ret (Arg.imm 0, ()))
         (.let_ (Op.mk (.lshr i64) (Arg.var qw2.fst, Arg.imm 16, ())) fun qar =>
          .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var qar.fst, Arg.imm 3, ())) fun c2 =>
          .jnz (Arg.var c2.fst) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
               (Arg.var st.probPtr, Arg.var qrec.fst, ()) fun qpo =>
             .let_ (Op.mk (.add i64) (Arg.var qrec.fst, Arg.imm 4, ())) fun p4 =>
             .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
               (Arg.var st.probPtr, Arg.var p4.fst, ()) fun qlen =>
             .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
               (Arg.var qlen.fst, Arg.var naBv, ())) fun c3 =>
             .jnz (Arg.var c3.fst) (.ret (Arg.imm 0, ()))
               (.let_ (Op.mk (.sub i64) (Arg.var qlen.fst, Arg.imm 1, ())) fun nv =>
                .let_ (Op.mk (.add i64) (Arg.var qpo.fst, Arg.var nv.fst, ())) fun idx =>
                .let_ (Op.mk (.mul i64) (Arg.var idx.fst, Arg.imm 4, ())) fun idx4 =>
                .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var idx4.fst, ())) fun poff =>
                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                  (Arg.var st.probPtr, Arg.var poff.fst, ()) fun body =>
                .let_ (Op.mk (.add i64) (Arg.var argsOff, Arg.imm 4, ())) fun toff =>
                .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_check_subst_iter"
                  (Arg.var st.workPtr, Arg.var body.fst, Arg.var instBv,
                   Arg.var qpo.fst, Arg.var nv.fst, Arg.var toff.fst, ()) fun rS =>
                .ret (Arg.var rS.fst, ()))))) mem := by
  have hprob := hinv.1; have hwf : ProbDagWf prob := hinv.2.2.1.1
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hnoB := hpv.node_bound; have hpoB := hpv.pool_bound
  have hpbMem : ∃ Rp, (bytes st.probPtr probBytes ⋆ Rp) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  obtain ⟨_, hpbM⟩ := hpbMem
  obtain ⟨nq, hnq, hqa0, hqa1, hqop, hqar, _⟩ := hpv.node_get qTidBv.toNat hqLt
  have hqrec : (nodeOff + qTidBv * 16).toNat = prob.hdr.layout.nodeOff + 16 * qTidBv.toNat := by
    have hm16 : (qTidBv * 16).toNat = 16 * qTidBv.toNat := by
      rw [BitVec.toNat_mul]; change (qTidBv.toNat * 16) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, hm16, hnoEq, Nat.mod_eq_of_lt (by omega)]
  have hq8 : (nodeOff + qTidBv * 16 + 8).toNat =
      prob.hdr.layout.nodeOff + 16 * qTidBv.toNat + 8 := by
    rw [BitVec.toNat_add, hqrec]; change (_ + 8) % _ = _; exact Nat.mod_eq_of_lt (by omega)
  have hq4 : (nodeOff + qTidBv * 16 + 4).toNat =
      prob.hdr.layout.nodeOff + 16 * qTidBv.toNat + 4 := by
    rw [BitVec.toNat_add, hqrec]; change (_ + 4) % _ = _; exact Nat.mod_eq_of_lt (by omega)
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbM hplen60
    (by change (nodeOff + qTidBv * 16 + 8).toNat + 4 ≤ _; rw [hq8]; omega) ?_; dsimp only
  let qw2Bv := rd32Bv64 probBytes (nodeOff + qTidBv * 16 + 8).toNat
  have hqopE : (qw2Bv &&& 65535#64).toNat = nq.op.toNat :=
    rd32Bv64_u16_of_off (nodeOff + qTidBv * 16 + 8) hq8 hqop
  have hqarE : (qw2Bv >>> (16 : Nat)).toNat = nq.ar.toUInt16.toNat :=
    rd32Bv64_hi16_u16_of_off (nodeOff + qTidBv * 16 + 8) hq8 hqar
  refine wp_let_and_imm ?_; refine wp_let_cmp_ne_imm_ret0 hret0 fun hopEq => ?_
  refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
  refine wp_let_cmp_ne_imm_ret0 hret0 fun harEq => ?_
  have hqopNat : nq.op.toNat = wantOp.toNat := by
    have h := congrArg BitVec.toNat hopEq; change (qw2Bv &&& 65535#64).toNat = wantOp.toNat at h
    omega
  have haQ : nq.ar = .pooled := arityCode_eq_pooled (by
    have h := congrArg BitVec.toNat harEq; change (qw2Bv >>> (16 : Nat)).toNat = 3 at h; omega)
  have hoQOr : nq.op = NodeOp.forallOp.toUInt16 ∨ nq.op = NodeOp.existsOp.toUInt16 := by
    rcases hwant with rfl | rfl
    · left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using hqopNat)
    · right; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using hqopNat)
  obtain ⟨hqPos, hqPb, hqVars, bodyTid, hbodyP, hbodyLt⟩ :=
    quant_node_typed_info hwf htyp hqLt hnq hoQOr haQ
  refine wp_rd32_at hRd32 hpbM hplen60
    (by change (nodeOff + qTidBv * 16).toNat + 4 ≤ _; rw [hqrec]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbM hplen60
    (by change (nodeOff + qTidBv * 16 + 4).toNat + 4 ≤ _; rw [hq4]; omega) ?_; dsimp only
  let qpoBv := rd32Bv64 probBytes (nodeOff + qTidBv * 16).toNat
  let qlenBv := rd32Bv64 probBytes (nodeOff + qTidBv * 16 + 4).toNat
  have hqpoE : qpoBv.toNat = nq.a0.toNat := rd32Bv64_u32_of_off _ hqrec hqa0
  have hqlenE : qlenBv.toNat = nq.a1.toNat := rd32Bv64_u32_of_off _ hq4 hqa1
  refine wp_let_cmp_ne_ret0 hret0 fun hqlenNa => ?_
  have hqlenNaN : qlenBv.toNat = naBv.toNat := congrArg BitVec.toNat hqlenNa
  refine wp_let_sub_imm_bv ?_; dsimp only
  refine wp_let_add_var ?_; dsimp only
  refine wp_let_mul_imm ?_; dsimp only
  refine wp_let_add_var ?_; dsimp only
  have hnvE : (qlenBv - 1).toNat = nq.a1.toNat - 1 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + qlenBv.toNat) % 2 ^ 64 = _; omega
  have hidxE : (qpoBv + (qlenBv - 1)).toNat = nq.a0.toNat + (nq.a1.toNat - 1) := by
    rw [BitVec.toNat_add, hqpoE, hnvE, Nat.mod_eq_of_lt (by omega)]
  have hpoffE : (poolOff + (qpoBv + (qlenBv - 1)) * 4).toNat =
      prob.hdr.layout.poolOff + 4 * (nq.a0.toNat + (nq.a1.toNat - 1)) := by
    have hm4 : ((qpoBv + (qlenBv - 1)) * 4).toNat = 4 * (nq.a0.toNat + (nq.a1.toNat - 1)) := by
      rw [BitVec.toNat_mul, hidxE]; change (_ * 4) % _ = _
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, hpoEq, hm4, Nat.mod_eq_of_lt (by omega)]
  refine wp_rd32_at hRd32 hpbM hplen60
    (by change (poolOff + (qpoBv + (qlenBv - 1)) * 4).toNat + 4 ≤ _; rw [hpoffE]; omega) ?_
  dsimp only
  have hbpRd := hpv.pool_get (nq.a0.toNat + (nq.a1.toNat - 1)) (by omega)
  rw [hbodyP, Option.some.injEq] at hbpRd
  let bodyBv := rd32Bv64 probBytes (poolOff + (qpoBv + (qlenBv - 1)) * 4).toNat
  have hbE : bodyBv.toNat = bodyTid.toNat := by
    dsimp only [bodyBv]; rw [rd32Bv64_toNat, hpoffE, hbpRd]
  refine wp_let_add_imm_bv ?_; dsimp only
  have htoffE : (argsOff + 4).toNat = argsOff.toNat + 4 := by
    rw [BitVec.toNat_add]; change (_ + 4) % _ = _
    have hclen := (CertWireView.of_decode hinv.2.1).len_lt; exact Nat.mod_eq_of_lt (by omega)
  simp only [wp]
  refine ⟨fun r m' => Q r m', X, hSubst _ mem _ X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
      rfl, hinv, htyp, by change bodyBv.toNat < _; omega, hinstLt,
      by change qpoBv.toNat + (qlenBv - 1).toNat ≤ _; omega,
      by change (argsOff + 4).toNat + 4 * (qlenBv - 1).toNat ≤ _; rw [htoffE, hnvE]; omega,
      by change ∀ k < (qlenBv - 1).toNat, ∃ vtid, prob.pool[qpoBv.toNat + k]? = some vtid ∧ _
         rw [hqpoE, hnvE]; exact hqVars, hm,
      fun rc m' h01 hm' hok => hQ rc m' h01 hm' fun h1 =>
        ⟨nq, hnq, hqopNat, haQ, hqPos, bodyTid, hbodyP, fun M ρ => by
          obtain ⟨vs, args, hvs, hsubst⟩ := hok h1 M ρ
          change decodeBinderVars (probToDag prob) qpoBv.toNat (qlenBv - 1).toNat = some vs at hvs
          change evalDagNode (probToDag prob) M (ρ.updateList vs args) bodyBv.toNat = _ at hsubst
          rw [hqpoE, hnvE] at hvs; rw [hbE] at hsubst
          exact ⟨vs, args, hvs, hsubst⟩⟩⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem sc_check_dt_quant_inst (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hSubst : Γ.Has "sc_check_subst_iter" scCheckSubstIterSpec)
    {statePtr stepIdx : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {step : DecodedStep}
    (hst : statePtr = st.workPtr) (hstepLt : stepIdx.toNat < cert.steps.size)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hinstOpc : step.hdr.opc.toNat = 0x00C0)
    (hnotDt : ¬ (step.hdr.opc.toNat = 0x00D0 ∨ step.hdr.opc.toNat = 0x00D1 ∨
      step.hdr.opc.toNat = 0x00D2 ∨ step.hdr.opc.toNat = 0x00D3 ∨
      step.hdr.opc.toNat = 0x00D4 ∨ step.hdr.opc.toNat = 0x00D6 ∨ step.hdr.opc.toNat = 0x00D7))
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
          StepOp.ofUInt16? s.hdr.opc = some op ∧
          (isDtStepOp op = true ∨ isQuantStepOp op = true)) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ⟨⟩) m') :
    Func.wp Γ sc_check_dt_quant_body (statePtr, stepIdx, ()) mem Q X := by
  subst hst; unfold Func.wp sc_check_dt_quant_body
  have hret0 : Q (0, ()) mem := hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm
  have hinv0 := hinv
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, hpremSz, hargSz, _, _, _⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        rw [hstep0, Option.some.injEq] at hstep; subst step'
        have hsoffEq : (BitVec.ofNat 64 (stepOff.toNat +
            4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat)).toNat =
            cert.hdr.layout.stepOff +
              4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat := by
          rw [hstoEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        generalize hgs : BitVec.ofNat 64 (stepOff.toNat +
          4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat) = soffBv
        rw [hgs] at hsoffEq; clear hgs
      fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
      fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        have hopcEq := rd32Bv64_u16_of_off soffBv (by bv_omega) hopcW
        have hconclEq := rd32Bv64_u32_of_off (soffBv + 4) (by bv_omega) hconclW
        have hnpEq := rd32Bv64_u32_of_off (soffBv + 8) (by bv_omega) hnpW
        have hnaEq := rd32Bv64_u32_of_off (soffBv + 12) (by bv_omega) hnaW
        generalize hgw0 : rd32Bv64 certBytes soffBv.toNat = w0Bv
        generalize hgc : rd32Bv64 certBytes (soffBv + 4).toNat = conclBv
        generalize hgp : rd32Bv64 certBytes (soffBv + 8).toNat = npBv
        generalize hga : rd32Bv64 certBytes (soffBv + 12).toNat = naBv
        rw [hgw0] at hopcEq; rw [hgc] at hconclEq; rw [hgp] at hnpEq; rw [hga] at hnaEq
        clear hgw0 hgc hgp hga
      fsteps_nogrp
      · tactic => exact hret0
      · ftactic =>
          have hconclLt : step.hdr.concl.toNat < prob.nodes.size := by bv_omega
        fcall hTyped; rename_i rcT hrcT01 hrcTOk; fsteps_nogrp
        · tactic => exact hret0
        · ftactic =>
            have htyp : ProbTyped prob := by
              have h1 : rcT = 1#64 := by
                rcases hrcT01 with rfl | rfl
                · exact absurd rfl (by assumption)
                · rfl
              exact ⟨le_refl _, fun i hi => (hrcTOk h1).2 i (by omega)⟩
          fcall hProbSec; fsteps_nogrp; fcall hProbSec; fsteps_nogrp
          fcall hProbSec; fsteps_nogrp; fcall hRd32
          ftactic =>
            have hnb := hpv.node_bound; have hpb := hpv.pool_bound; have hlt := hpv.len_lt
            have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
              (by change prob.hdr.layout.nodeOff < _; omega)
            have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
              (by change prob.hdr.layout.poolOff < _; omega)
            generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (2 : BitVec 64).toNat) = nodeOff
            generalize hgp2 : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (3 : BitVec 64).toNat) = poolOff
            rw [hgn] at hnoEq; rw [hgp2] at hpoEq; clear hgn hgp2
            change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
            change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
            refine wp_join_grp_mem (fun _ => False) ?_ ?_
          · tactic => rintro _ hf; exact hf.elim
          · ftactic =>
              rintro _ _
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inl (by bv_omega))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (by bv_omega)))))))) fun _ => ?_
              refine wp_join_grp_mem (fun _ => False) (fun _ hf => hf.elim) fun _ _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inl (by bv_omega))))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inl (by bv_omega)))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inr (Or.inl (by bv_omega)))))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (by bv_omega))))))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (by bv_omega)))))))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split ?_ ?_
            · -- `opc == 0x00C0` (`instantiate`)
              ftactic =>
                intro heqC0
                obtain ⟨qOp, hqOp, hqIs⟩ := stepOp_quant_of_toNat (opc := step.hdr.opc)
                  (Or.inl (by bv_omega))
                obtain ⟨nc, hnc, hca0, hca1, hcop, hcar, _⟩ :=
                  hpv.node_get step.hdr.concl.toNat hconclLt
              fsteps_nogrp
              · tactic => exact hret0
              · fcall hRd32
                ftactic =>
                  have hcopE := rd32Bv64_u16_of_off (nodeOff + conclBv * 16 + 8) (by bv_omega) hcop
                  have hcarE :=
                    rd32Bv64_hi16_u16_of_off (nodeOff + conclBv * 16 + 8) (by bv_omega) hcar
                  generalize hgw : rd32Bv64 probBytes (nodeOff + conclBv * 16 + 8).toNat = cw2Bv
                  rw [hgw] at hcopE hcarE; clear hgw
                fsteps_nogrp
                · tactic => exact hret0
                · tactic => exact hret0
                · ftactic =>
                    have hoO : nc.op = NodeOp.or.toUInt16 :=
                      u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                    have haO : nc.ar = .inline2 :=
                      arityCode_eq_inline2_of_shr16 hcarE (by assumption)
                    obtain ⟨hl0lt, hl1lt⟩ := inline2_children_lt hwf hconclLt hnc haO
                  fcall hRd32
                  ftactic =>
                    have hl0Eq := rd32Bv64_u32_of_off (nodeOff + conclBv * 16) (by bv_omega) hca0
                    generalize hgl0 : rd32Bv64 probBytes (nodeOff + conclBv * 16).toNat = l0Bv
                    rw [hgl0] at hl0Eq; clear hgl0
                  fcall hUnwrap; rename_i qTidBv hqUnw; fsteps_nogrp
                  fcall hRd32
                  ftactic =>
                    have hinstEq :=
                      rd32Bv64_u32_of_off (nodeOff + conclBv * 16 + 4) (by bv_omega) hca1
                    generalize hgi : rd32Bv64 probBytes (nodeOff + conclBv * 16 + 4).toNat = instBv
                    rw [hgi] at hinstEq; clear hgi
                  fsteps_nogrp
                  · tactic => exact hret0
                  · fcall hRd32; fsteps_nogrp
                    · tactic => exact hret0
                    · tactic =>
                        obtain ⟨nNot, hnNot, hoN, haN, hqEq, hqLt'⟩ := hqUnw (by assumption)
                        have hqLt : qTidBv.toNat < prob.nodes.size := by omega
                        have hinstLt : instBv.toNat < prob.nodes.size := by omega
                        have hargsB : (soffBv + (4 + npBv) * 4).toNat + 4 * naBv.toNat ≤
                            certBytes.length := by bv_omega
                        have hqU32 : UInt32.ofNat qTidBv.toNat = nNot.a0 :=
                          u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hqEq])
                        exact wp_dt_quant_subst_tail hRd32 hSubst hinv0 htyp hnoEq hpoEq
                          hqLt hinstLt (by bv_omega) hargsB (Or.inl rfl) hm hret0
                          fun rcS m' hrcS01 hm' hok => hQ rcS m' hrcS01 hm' fun h1 => by
                            obtain ⟨nq, hnq, hqopN, haQ, hqPos, bodyTid, hbodyP, hsub⟩ := hok h1
                            have hoQ : nq.op = NodeOp.forallOp.toUInt16 :=
                              u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using hqopN)
                            refine ⟨⟨step, qOp, hstep0, hqOp, Or.inr hqIs⟩,
                              stepConclSound_of_probDag hwf htyp hstep0 (by omega) fun M _ _ => ?_⟩
                            obtain ⟨vs, args, hvs, hsubst⟩ := hsub M (defaultVarEnv M)
                            rw [hinstEq] at hsubst
                            exact quant_instantiate_of_subst hwf htyp M (defaultVarEnv M) hnc hoO
                              haO rfl (by rwa [← hl0Eq]) hoN haN hqU32.symm
                              (by rwa [u32_ofNat_toNat (by omega)]) hoQ haQ hqPos hbodyP hvs hsubst
            · tactic => intro hne; exfalso; bv_omega

private theorem wp_dt_quant_skolem_body {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hSubst : Γ.Has "sc_check_subst_iter" scCheckSubstIterSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {step : DecodedStep} {stepIdx : BitVec 64}
    {soffBv conclBv npBv naBv nodeOff poolOff : BitVec 64}
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (htyp : ProbTyped prob) (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hsk : step.hdr.opc.toNat = 0x00C1 ∨ step.hdr.opc.toNat = 0x00C2)
    (hsoffEq : soffBv.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat)
    (hwEnd : stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat + 4 +
      step.hdr.nPrem.toNat + step.hdr.nArg.toNat ≤ cert.hdr.stepWords.toNat)
    (hconclEq : conclBv.toNat = step.hdr.concl.toNat) (hconclLt : conclBv.toNat < prob.nodes.size)
    (hnpEq : npBv.toNat = step.hdr.nPrem.toNat) (hnaEq : naBv.toNat = step.hdr.nArg.toNat)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hret0 : Q (0#64, ()) mem)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
          StepOp.ofUInt16? s.hdr.opc = some op ∧
          (isDtStepOp op = true ∨ isQuantStepOp op = true)) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ⟨⟩) m') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var naBv, Arg.imm 1, ())) fun c0 =>
       .jnz (Arg.var c0.fst) (.ret (Arg.imm 0, ()))
         (.let_ (Op.mk (.mul i64) (Arg.var conclBv, Arg.imm 16, ())) fun o16 =>
          .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var o16.fst, ())) fun crec =>
          .let_ (Op.mk (.add i64) (Arg.var crec.fst, Arg.imm 8, ())) fun p8 =>
          .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
            (Arg.var st.probPtr, Arg.var p8.fst, ()) fun cw2 =>
          .let_ (Op.mk (.and i64) (Arg.var cw2.fst, Arg.imm 0xFFFF, ())) fun cop =>
          .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var cop.fst, Arg.imm 10, ())) fun c1 =>
          .jnz (Arg.var c1.fst) (.ret (Arg.imm 0, ()))
            (.let_ (Op.mk (.lshr i64) (Arg.var cw2.fst, Arg.imm 16, ())) fun car =>
             .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
               (Arg.var car.fst, Arg.imm 2, ())) fun c2 =>
             .jnz (Arg.var c2.fst) (.ret (Arg.imm 0, ()))
               (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                  (Arg.var st.probPtr, Arg.var crec.fst, ()) fun l0 =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "sc_unwrap_not"
                  (Arg.var st.probPtr, Arg.var nodeOff, Arg.var l0.fst, ()) fun instT =>
                .let_ (Op.mk (.add i64) (Arg.var crec.fst, Arg.imm 4, ())) fun p4 =>
                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                  (Arg.var st.probPtr, Arg.var p4.fst, ()) fun qT =>
                .let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var npBv, ())) fun s4 =>
                .let_ (Op.mk (.mul i64) (Arg.var s4.fst, Arg.imm 4, ())) fun s44 =>
                .let_ (Op.mk (.add i64) (Arg.var soffBv, Arg.var s44.fst, ())) fun aoff =>
                .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                  (Arg.var instT.fst, Arg.imm 0xFFFFFFFF, ())) fun c3 =>
                .jnz (Arg.var c3.fst) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                     (Arg.var st.certPtr, Arg.var aoff.fst, ()) fun arg0 =>
                   .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
                     (Arg.var qT.fst, Arg.var arg0.fst, ())) fun c4 =>
                   .jnz (Arg.var c4.fst) (.ret (Arg.imm 0, ()))
                     (.let_ (Op.mk (.mul i64) (Arg.var qT.fst, Arg.imm 16, ())) fun qo16 =>
                      .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var qo16.fst, ())) fun qrec =>
                      .let_ (Op.mk (.add i64) (Arg.var qrec.fst, Arg.imm 8, ())) fun qp8 =>
                      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                        (Arg.var st.probPtr, Arg.var qp8.fst, ()) fun qw2 =>
                      .let_ (Op.mk (.and i64) (Arg.var qw2.fst, Arg.imm 0xFFFF, ())) fun qop =>
                      .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
                        (Arg.var qop.fst, Arg.imm 0xA1, ())) fun qc1 =>
                      .jnz (Arg.var qc1.fst) (.ret (Arg.imm 0, ()))
                        (.let_ (Op.mk (.lshr i64) (Arg.var qw2.fst, Arg.imm 16, ())) fun qar =>
                         .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
                           (Arg.var qar.fst, Arg.imm 3, ())) fun qc2 =>
                         .jnz (Arg.var qc2.fst) (.ret (Arg.imm 0, ()))
                           (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                              (Arg.var st.probPtr, Arg.var qrec.fst, ()) fun qpo =>
                            .let_ (Op.mk (.add i64) (Arg.var qrec.fst, Arg.imm 4, ())) fun qp4 =>
                            .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                              (Arg.var st.probPtr, Arg.var qp4.fst, ()) fun qlen =>
                            .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
                              (Arg.var qlen.fst, Arg.var naBv, ())) fun qc3 =>
                            .jnz (Arg.var qc3.fst) (.ret (Arg.imm 0, ()))
                              (.let_ (Op.mk (.sub i64) (Arg.var qlen.fst, Arg.imm 1, ())) fun nv =>
                               .let_ (Op.mk (.add i64) (Arg.var qpo.fst, Arg.var nv.fst, ()))
                                 fun idx =>
                               .let_ (Op.mk (.mul i64) (Arg.var idx.fst, Arg.imm 4, ())) fun idx4 =>
                               .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var idx4.fst, ()))
                                 fun poff =>
                               .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                 (Arg.var st.probPtr, Arg.var poff.fst, ()) fun body =>
                               .let_ (Op.mk (.add i64) (Arg.var aoff.fst, Arg.imm 4, ()))
                                 fun toff =>
                               .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                                 "sc_check_subst_iter"
                                 (Arg.var st.workPtr, Arg.var body.fst, Arg.var instT.fst,
                                  Arg.var qpo.fst, Arg.var nv.fst, Arg.var toff.fst, ()) fun rS =>
                               .ret (Arg.var rS.fst, ())))))))))) mem := by
  have hprob := hinv.1; have hcert := hinv.2.1; have hwf : ProbDagWf prob := hinv.2.2.1.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hnoB := hpv.node_bound; have hclen60 := hcv.len_lt
  have hstepB := hcv.step_bound
  have hpbMem : ∃ Rp, (bytes st.probPtr probBytes ⋆ Rp) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  have hcbMem : ∃ Rc, (bytes st.certPtr certBytes ⋆ Rc) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  obtain ⟨_, hpbM⟩ := hpbMem; obtain ⟨_, hcbM⟩ := hcbMem
  obtain ⟨qOp, hqOp, hqIs⟩ := stepOp_quant_of_toNat (opc := step.hdr.opc) (Or.inr hsk)
  obtain ⟨nc, hnc, hca0, hca1, hcop, hcar, _⟩ := hpv.node_get step.hdr.concl.toNat (by omega)
  refine wp_let_cmp_ult_imm_ret0 hret0 fun hna1 => ?_
  change 1 ≤ naBv.toNat at hna1
  have hcrec : (nodeOff + conclBv * 16).toNat = prob.hdr.layout.nodeOff + 16 * conclBv.toNat := by
    have hm16 : (conclBv * 16).toNat = 16 * conclBv.toNat := by
      rw [BitVec.toNat_mul]; change (conclBv.toNat * 16) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, hm16, hnoEq, Nat.mod_eq_of_lt (by omega)]
  have hc8 : (nodeOff + conclBv * 16 + 8).toNat =
      prob.hdr.layout.nodeOff + 16 * conclBv.toNat + 8 := by
    rw [BitVec.toNat_add, hcrec]; change (_ + 8) % _ = _; exact Nat.mod_eq_of_lt (by omega)
  have hc4 : (nodeOff + conclBv * 16 + 4).toNat =
      prob.hdr.layout.nodeOff + 16 * conclBv.toNat + 4 := by
    rw [BitVec.toNat_add, hcrec]; change (_ + 4) % _ = _; exact Nat.mod_eq_of_lt (by omega)
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbM hplen60
    (by change (nodeOff + conclBv * 16 + 8).toNat + 4 ≤ _; rw [hc8]; omega) ?_; dsimp only
  let cw2Bv := rd32Bv64 probBytes (nodeOff + conclBv * 16 + 8).toNat
  have hcopE : (cw2Bv &&& 65535#64).toNat = nc.op.toNat :=
    rd32Bv64_u16_of_off _ (by rw [hc8, hconclEq]) hcop
  have hcarE : (cw2Bv >>> (16 : Nat)).toNat = nc.ar.toUInt16.toNat :=
    rd32Bv64_hi16_u16_of_off _ (by rw [hc8, hconclEq]) hcar
  refine wp_let_and_imm ?_; refine wp_let_cmp_ne_imm_ret0 hret0 fun hop10 => ?_
  refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
  refine wp_let_cmp_ne_imm_ret0 hret0 fun har2 => ?_
  have hoO : nc.op = NodeOp.or.toUInt16 := u16_eq_of_toNat (by
    have h := congrArg BitVec.toNat hop10; change (cw2Bv &&& 65535#64).toNat = 10 at h
    simpa [NodeOp.toUInt16] using hcopE.symm.trans h)
  have haO : nc.ar = .inline2 := arityCode_eq_inline2 (by
    have h := congrArg BitVec.toNat har2; change (cw2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
  obtain ⟨hl0lt, hl1lt⟩ := inline2_children_lt hwf (by omega) hnc haO
  refine wp_rd32_at hRd32 hpbM hplen60
    (by change (nodeOff + conclBv * 16).toNat + 4 ≤ _; rw [hcrec]; omega) ?_; dsimp only
  let l0Bv := rd32Bv64 probBytes (nodeOff + conclBv * 16).toNat
  have hl0Eq : l0Bv.toNat = nc.a0.toNat := rd32Bv64_u32_of_off _ (by rw [hcrec, hconclEq]) hca0
  refine wp_unwrap_not_at_r4c hUnwrap hpbM hprob hwf hnoEq
    (by change l0Bv.toNat < _; omega) fun instBv hiUnw => ?_
  dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbM hplen60
    (by change (nodeOff + conclBv * 16 + 4).toNat + 4 ≤ _; rw [hc4]; omega) ?_; dsimp only
  let qTidBv := rd32Bv64 probBytes (nodeOff + conclBv * 16 + 4).toNat
  have hqTidEq : qTidBv.toNat = nc.a1.toNat := rd32Bv64_u32_of_off _ (by rw [hc4, hconclEq]) hca1
  have hargsOff : (soffBv + (4 + npBv) * 4).toNat =
      cert.hdr.layout.stepOff +
        4 * (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat + 4 +
          step.hdr.nPrem.toNat) := by
    have h4p : (4 + npBv).toNat = 4 + step.hdr.nPrem.toNat := by
      rw [BitVec.toNat_add]; change (4 + npBv.toNat) % _ = _
      rw [hnpEq]; exact Nat.mod_eq_of_lt (by omega)
    have hm4 : ((4 + npBv) * 4).toNat = 4 * (4 + step.hdr.nPrem.toNat) := by
      rw [BitVec.toNat_mul, h4p]; change (_ * 4) % _ = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, hsoffEq, hm4, Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_let_add_imm_bv ?_; dsimp only; refine wp_let_mul_imm ?_; dsimp only
  refine wp_let_add_var ?_; dsimp only
  refine wp_let_cmp_eq_imm_ret0 hret0 fun hiNe => ?_
  refine wp_rd32_at hRd32 hcbM hclen60
    (by change (soffBv + (4 + npBv) * 4).toNat + 4 ≤ _; rw [hargsOff]; omega) ?_; dsimp only
  refine wp_let_cmp_ne_ret0 hret0 fun _ => ?_
  obtain ⟨nNot, hnNot, hoN, haN, hiEq, hiLt'⟩ := hiUnw (by simpa using hiNe)
  have hqLt : qTidBv.toNat < prob.nodes.size := by omega
  have hinstLt : instBv.toNat < prob.nodes.size := by omega
  have hargsB : (soffBv + (4 + npBv) * 4).toNat + 4 * naBv.toNat ≤ certBytes.length := by
    rw [hargsOff]; omega
  exact wp_dt_quant_subst_tail hRd32 hSubst hinv htyp hnoEq hpoEq
    hqLt hinstLt hna1 hargsB (Or.inr rfl) hm hret0
    fun rcS m' hrcS01 hm' hok => hQ rcS m' hrcS01 hm' fun h1 => by
      obtain ⟨nq, hnq, hqopN, haQ, hqPos, bodyTid, hbodyP, hsub⟩ := hok h1
      have hoQ : nq.op = NodeOp.existsOp.toUInt16 :=
        u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using hqopN)
      refine ⟨⟨step, qOp, hstep0, hqOp, Or.inr hqIs⟩,
        stepConclSound_of_probDag hwf htyp hstep0 (by omega) fun M _ _ => ?_⟩
      obtain ⟨vs, args, hvs, hsubst⟩ := hsub M (defaultVarEnv M)
      rw [hiEq] at hsubst
      exact quant_exists_intro_of_subst hwf htyp M (defaultVarEnv M)
        hnc hoO haO rfl (by rwa [← hl0Eq]) hoN haN rfl
        (by rwa [← hqTidEq]) hoQ haQ hqPos hbodyP hvs hsubst

private theorem sc_check_dt_quant_skolem (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hSubst : Γ.Has "sc_check_subst_iter" scCheckSubstIterSpec)
    {statePtr stepIdx : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {step : DecodedStep}
    (hst : statePtr = st.workPtr) (hstepLt : stepIdx.toNat < cert.steps.size)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hnotInst : step.hdr.opc.toNat ≠ 0x00C0)
    (hnotDt : ¬ (step.hdr.opc.toNat = 0x00D0 ∨ step.hdr.opc.toNat = 0x00D1 ∨
      step.hdr.opc.toNat = 0x00D2 ∨ step.hdr.opc.toNat = 0x00D3 ∨
      step.hdr.opc.toNat = 0x00D4 ∨ step.hdr.opc.toNat = 0x00D6 ∨ step.hdr.opc.toNat = 0x00D7))
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
          StepOp.ofUInt16? s.hdr.opc = some op ∧
          (isDtStepOp op = true ∨ isQuantStepOp op = true)) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ⟨⟩) m') :
    Func.wp Γ sc_check_dt_quant_body (statePtr, stepIdx, ()) mem Q X := by
  subst hst; unfold Func.wp sc_check_dt_quant_body
  have hret0 : Q (0, ()) mem := hQ 0#64 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm
  have hinv0 := hinv
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, hpremSz, hargSz, _, _, _⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        rw [hstep0, Option.some.injEq] at hstep; subst step'
        have hsoffEq : (BitVec.ofNat 64 (stepOff.toNat +
            4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat)).toNat =
            cert.hdr.layout.stepOff +
              4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat := by
          rw [hstoEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        generalize hgs : BitVec.ofNat 64 (stepOff.toNat +
          4 * stepWordOff certBytes stepOff.toNat stepIdx.toNat) = soffBv
        rw [hgs] at hsoffEq; clear hgs
      fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
      fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        have hopcEq := rd32Bv64_u16_of_off soffBv (by bv_omega) hopcW
        have hconclEq := rd32Bv64_u32_of_off (soffBv + 4) (by bv_omega) hconclW
        have hnpEq := rd32Bv64_u32_of_off (soffBv + 8) (by bv_omega) hnpW
        have hnaEq := rd32Bv64_u32_of_off (soffBv + 12) (by bv_omega) hnaW
        generalize hgw0 : rd32Bv64 certBytes soffBv.toNat = w0Bv
        generalize hgc : rd32Bv64 certBytes (soffBv + 4).toNat = conclBv
        generalize hgp : rd32Bv64 certBytes (soffBv + 8).toNat = npBv
        generalize hga : rd32Bv64 certBytes (soffBv + 12).toNat = naBv
        rw [hgw0] at hopcEq; rw [hgc] at hconclEq; rw [hgp] at hnpEq; rw [hga] at hnaEq
        clear hgw0 hgc hgp hga
      fsteps_nogrp
      · tactic => exact hret0
      · ftactic =>
          have hconclLt : step.hdr.concl.toNat < prob.nodes.size := by bv_omega
        fcall hTyped; rename_i rcT hrcT01 hrcTOk; fsteps_nogrp
        · tactic => exact hret0
        · ftactic =>
            have htyp : ProbTyped prob := by
              have h1 : rcT = 1#64 := by
                rcases hrcT01 with rfl | rfl
                · exact absurd rfl (by assumption)
                · rfl
              exact ⟨le_refl _, fun i hi => (hrcTOk h1).2 i (by omega)⟩
          fcall hProbSec; fsteps_nogrp; fcall hProbSec; fsteps_nogrp
          fcall hProbSec; fsteps_nogrp; fcall hRd32
          ftactic =>
            have hnb := hpv.node_bound; have hpb := hpv.pool_bound; have hlt := hpv.len_lt
            have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
              (by change prob.hdr.layout.nodeOff < _; omega)
            have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
              (by change prob.hdr.layout.poolOff < _; omega)
            generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (2 : BitVec 64).toNat) = nodeOff
            generalize hgp2 : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (3 : BitVec 64).toNat) = poolOff
            rw [hgn] at hnoEq; rw [hgp2] at hpoEq; clear hgn hgp2
            change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
            change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
            refine wp_join_grp_mem (fun _ => False) ?_ ?_
          · tactic => rintro _ hf; exact hf.elim
          · ftactic =>
              rintro _ _
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inl (by bv_omega))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (by bv_omega)))))))) fun _ => ?_
              refine wp_join_grp_mem (fun _ => False) (fun _ hf => hf.elim) fun _ _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inl (by bv_omega))))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inl (by bv_omega)))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inr (Or.inl (by bv_omega)))))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (by bv_omega))))))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split (fun heq => by
                exfalso; exact hnotDt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (by bv_omega)))))))) fun _ => ?_
              refine wp_let_cmp_eq_imm_split ?_ ?_
            · tactic => intro heq; exfalso; bv_omega
            · -- `opc == 0x00C1 || opc == 0x00C2` (`skolemize` / `skolemIntro`) or `0`
              tactic =>
                intro _
                refine wp_join_grp_mem (fun _ =>
                  step.hdr.opc.toNat = 0x00C1 ∨ step.hdr.opc.toNat = 0x00C2) ?_ ?_
                · rintro _ hsk
                  exact wp_dt_quant_skolem_body hRd32 hUnwrap hSubst hinv0 htyp hstep0 hsk
                    hsoffEq hwEnd hconclEq (by rw [hconclEq]; exact hconclLt)
                    hnpEq hnaEq hnoEq hpoEq hm hret0 hQ
                · rintro Jsk hJsk
                  refine wp_let_cmp_eq_imm_split (fun heq => by
                    simp only [wp]; exact hJsk () (Or.inl (by bv_omega))) fun _ => ?_
                  refine wp_let_cmp_eq_imm_split (fun heq => by
                    simp only [wp]; exact hJsk () (Or.inr (by bv_omega))) fun _ => ?_
                  simp only [wp]; exact hret0

/-- `sc_check_dt_quant` satisfies the frozen `scCheckDtQuantSpec`. -/
theorem sc_check_dt_quant_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hDtSplit : Γ.Has "sc_check_dt_split" scCheckDtSplitSpec)
    (hDtCore : Γ.Has "sc_check_dt_core" scCheckDtCoreSpec)
    (hDtCycle : Γ.Has "sc_check_dt_cycle" scCheckDtCycleSpec)
    (hSubst : Γ.Has "sc_check_subst_iter" scCheckSubstIterSpec) :
    ∀ xs m Q X, scCheckDtQuantSpec xs m Q X →
      Func.wp Γ sc_check_dt_quant_body xs m Q X := by
  rintro ⟨statePtr, stepIdx, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
      hst, _hcurEq, hstepLt, hinv, hm, hQ⟩
  obtain ⟨step, hstep, _⟩ := decodeCertBytes?_stepWordOff hinv.2.1 hstepLt
  by_cases hdt : step.hdr.opc.toNat = 0x00D0 ∨ step.hdr.opc.toNat = 0x00D1 ∨
      step.hdr.opc.toNat = 0x00D2 ∨ step.hdr.opc.toNat = 0x00D3 ∨
      step.hdr.opc.toNat = 0x00D4 ∨ step.hdr.opc.toNat = 0x00D6 ∨ step.hdr.opc.toNat = 0x00D7
  · exact sc_check_dt_quant_dt Γ hRd32 hProbSec hCertSec hFindStep hTyped hDtSplit hDtCore hDtCycle
      hst hstepLt hinv hm hstep hdt hQ
  · by_cases hinst : step.hdr.opc.toNat = 0x00C0
    · exact sc_check_dt_quant_inst Γ hRd32 hProbSec hCertSec hFindStep hTyped hUnwrap hSubst
        hst hstepLt hinv hm hstep hinst hdt hQ
    · exact sc_check_dt_quant_skolem Γ hRd32 hProbSec hCertSec hFindStep hTyped hUnwrap hSubst
        hst hstepLt hinv hm hstep hinst hdt hQ

/-- Segment certificate for all `16` functions in `Sundance/Check/Rules.lean`. -/
theorem rules_tableImpl (Γ : Env) (hVal : Γ.Sat validateSpecs) (hSat : Γ.Sat rulesSpecs) :
    TableImpl Γ Rules.fns rulesSpecs := by
  have hRd32 := has_sc_rd32 hVal
  have hProbSec := has_sc_prob_section_off hVal
  have hCertSec := has_sc_cert_section_off hVal
  have hFindStep := has_sc_find_step_off hVal
  have hTyped := has_sc_check_prob_typed hVal
  have hMatchNot := has_sc_match_not hSat
  have hUnwrap := has_sc_unwrap_not hSat
  have hFact := has_sc_is_fact_proven hSat
  have hChild := has_sc_child_in_op hSat
  have h2Lit := has_sc_check_tseitin_2lit hSat
  have h3Lit := has_sc_check_tseitin_3lit hSat
  have hNary := has_sc_check_tseitin_nary hSat
  have hFindCtor := has_sc_dt_find_ctor hSat
  have hFindPair := has_sc_dt_find_pair hSat
  have hTermCtor := has_sc_dt_term_ctor hSat
  have hDtSplit := has_sc_check_dt_split hSat
  have hDtCore := has_sc_check_dt_core hSat
  have hDtCycle := has_sc_check_dt_cycle hSat
  have hSubst := has_sc_check_subst_iter hSat
  dsimp only [TableImpl, Rules.fns, rulesSpecs]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, sc_match_not_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_unwrap_not_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_is_fact_proven_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_child_in_op_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_tseitin_2lit_wp Γ hRd32 hMatchNot hUnwrap hChild⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_tseitin_3lit_wp Γ hRd32 hProbSec hMatchNot hUnwrap⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_tseitin_nary_wp Γ hRd32 hMatchNot hUnwrap⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_tseitin_wp Γ hRd32 hProbSec hCertSec hFindStep hTyped hFact h2Lit
       h3Lit hNary⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_dt_find_ctor_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_dt_find_pair_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_dt_term_ctor_wp Γ hRd32 hProbSec⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_dt_split_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_dt_core_wp Γ hRd32 hProbSec hUnwrap hTermCtor hFindCtor hFindPair⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_dt_cycle_wp Γ hRd32 hProbSec hUnwrap hFindCtor⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_subst_iter_wp Γ hRd32 hProbSec⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_dt_quant_wp Γ hRd32 hProbSec hCertSec hFindStep hTyped hUnwrap
       hDtSplit hDtCore hDtCycle hSubst⟩,
     trivial⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
