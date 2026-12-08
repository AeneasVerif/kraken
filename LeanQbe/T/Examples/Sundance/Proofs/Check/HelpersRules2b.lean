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
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules2c
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proof: `sc_check_tseitin` (`HelpersRules2b`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the top-level
Tseitin checker `sc_check_tseitin` against the frozen `scCheckTseitinSpec` in
`Sundance.Spec.Check`. Non-fast cases live here; fast-path cases (`opc = 0x0040 ∧ nArg = 2`)
are imported from `HelpersRules2c`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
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

private theorem sc_check_tseitin_nofast_in2 (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (h2Lit : Γ.Has "sc_check_tseitin_2lit" scCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "sc_check_tseitin_3lit" scCheckTseitin3LitSpec)
    {statePtr stepIdx : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {step : DecodedStep} {cn0 : NodeRec}
    (hst : statePtr = st.workPtr) (hstepLt : stepIdx.toNat < cert.steps.size)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hnofast : ¬ (step.hdr.opc.toNat = 0x0040 ∧ step.hdr.nArg.toNat = 2))
    (hcn0 : prob.nodes[step.hdr.concl.toNat]? = some cn0) (hca0 : cn0.ar = .inline2)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
          StepOp.ofUInt16? s.hdr.opc = some op ∧ isTseitinStepOp op = true) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ⟨⟩) m') :
    Func.wp Γ sc_check_tseitin_body (statePtr, stepIdx, ()) mem Q X := by
  subst hst; unfold Func.wp sc_check_tseitin_body
  have hQ' : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
        StepOp.ofUInt16? s.hdr.opc = some op ∧ isTseitinStepOp op = true) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ()) mem :=
    fun rc h01 hok => hQ rc mem h01 hm hok
  have hret0 : Q (0, ()) mem := hQ' 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm; clear hQ hm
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
      have hstoEq := certSecOff_bv64_toNat hch (5 : BitVec 64)
        (by change cert.hdr.layout.stepOff < 2 ^ 64; omega)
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, _, _, _, _, _⟩ :=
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
      all_goals ftactic => try exact hret0
      · ftactic =>
          obtain ⟨stepOp, hstepOp, hstepTs⟩ :=
            isTseitinStepOp_of_range (opc := step.hdr.opc) (by bv_omega) (by bv_omega)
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
          fcall hProbSec; fsteps_nogrp; fcall hProbSec
          ftactic =>
            have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
              (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
            have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
              (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
            generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (2 : BitVec 64).toNat) = nodeOff
            generalize hgp2 : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (3 : BitVec 64).toNat) = poolOff
            rw [hgn] at hnoEq; rw [hgp2] at hpoEq; clear hgn hgp2
            change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
            change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
            refine wp_join_grp_mem (fun _ => True) ?_ ?_
          · ftactic =>
              rintro _ _
              obtain ⟨cn, hcn, hcna0, hcna1, hcnop, hcnar, _⟩ :=
                hpv.node_get step.hdr.concl.toNat hconclLt
              rw [hcn0, Option.some.injEq] at hcn; subst cn
            fsteps_nogrp; fcall hRd32
            ftactic =>
              have hcop := rd32Bv64_u16_of_off (nodeOff + conclBv * 16 + 8) (by bv_omega) hcnop
              have hcar := rd32Bv64_hi16_u16_of_off (nodeOff + conclBv * 16 + 8) (by bv_omega) hcnar
              generalize hgw : rd32Bv64 probBytes (nodeOff + conclBv * 16 + 8).toNat = cw2Bv
              rw [hgw] at hcop hcar; clear hgw
            fsteps_nogrp
            · tactic => exact hret0
            · ftactic =>
                have hcoO : cn0.op = NodeOp.or.toUInt16 :=
                  u16_eq_of_toNat (by change cn0.op.toNat = 10; bv_omega)
                obtain ⟨hl0lt, hl1lt⟩ := inline2_children_lt hwf hconclLt hcn0 hca0
              fcall hRd32; fsteps_nogrp; fcall hRd32
              ftactic =>
                have hl0Eq := rd32Bv64_u32_of_off (nodeOff + conclBv * 16) (by bv_omega) hcna0
                have hl1Eq := rd32Bv64_u32_of_off (nodeOff + conclBv * 16 + 4) (by bv_omega) hcna1
                generalize hg0 : rd32Bv64 probBytes (nodeOff + conclBv * 16).toNat = l0Bv
                generalize hg1 : rd32Bv64 probBytes (nodeOff + conclBv * 16 + 4).toNat = l1Bv
                rw [hg0] at hl0Eq; rw [hg1] at hl1Eq; clear hg0 hg1
                obtain ⟨sn, ssr, hsn, hssr, hsb⟩ :=
                  prob_child_bool_of_or_inline2 htyp hcn0 hcoO hca0
                rw [← hl0Eq] at hsn
              fcall h2Lit; rename_i rc2 _ hrc2Ok; fsteps_nogrp
              · tactic =>
                  obtain ⟨_, _, hts, hev⟩ := hrc2Ok (by assumption)
                  exact hQ' 1#64 (Or.inr rfl) fun _ =>
                    ⟨⟨step, stepOp, hstep0, hstepOp, hstepTs⟩,
                     concl_2lit_in2 hwf htyp hstep0 hcn0 hcoO hca0 hl0Eq hl1Eq
                       (by omega) (by omega) hts hev⟩
              · ftactic =>
                  obtain ⟨rn, hrn, hr0, hr1, hrop, hrar, _⟩ := hpv.node_get cn0.a1.toNat (by omega)
                fcall hRd32
                ftactic =>
                  have hropE := rd32Bv64_u16_of_off (nodeOff + l1Bv * 16 + 8) (by bv_omega) hrop
                  have hrarE :=
                    rd32Bv64_hi16_u16_of_off (nodeOff + l1Bv * 16 + 8) (by bv_omega) hrar
                  generalize hgw : rd32Bv64 probBytes (nodeOff + l1Bv * 16 + 8).toNat = rw2Bv
                  rw [hgw] at hropE hrarE; clear hgw
                  refine wp_join_grp_mem (fun _ => True) ?_ ?_
                · ftactic => rintro _ _
                  fsteps_nogrp
                  tactic => exact hret0
                · ftactic => rintro _ _
                  fsteps_nogrp
                  · ftactic =>
                      have hroO : rn.op = NodeOp.or.toUInt16 :=
                        u16_eq_of_toNat (by change rn.op.toNat = 10; bv_omega)
                      have hra2 : rn.ar = .inline2 :=
                        arityCode_eq_inline2_of_shr16 hrarE (by assumption)
                      obtain ⟨hr0lt, hr1lt⟩ := inline2_children_lt hwf (by omega) hrn hra2
                    fcall hRd32; fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have hr0Eq := rd32Bv64_u32_of_off (nodeOff + l1Bv * 16) (by bv_omega) hr0
                      have hr1Eq := rd32Bv64_u32_of_off (nodeOff + l1Bv * 16 + 4) (by bv_omega) hr1
                      generalize hgr0 : rd32Bv64 probBytes (nodeOff + l1Bv * 16).toNat = r0Bv
                      generalize hgr1 : rd32Bv64 probBytes (nodeOff + l1Bv * 16 + 4).toNat = r1Bv
                      rw [hgr0] at hr0Eq; rw [hgr1] at hr1Eq; clear hgr0 hgr1
                      have hpk := bv64_pack32_toNat (a := r0Bv) (b := r1Bv) (by omega) (by omega)
                    fsteps_nogrp; fcall h3Lit; rename_i rc3 _ hrc3Ok; fsteps_nogrp
                    · tactic =>
                        obtain ⟨_, _, hts, hev⟩ := hrc3Ok (by assumption)
                        exact hQ' 1#64 (Or.inr rfl) fun _ =>
                          ⟨⟨step, stepOp, hstep0, hstepOp, hstepTs⟩,
                           concl_3lit_in2 hwf htyp hstep0 hcn0 hcoO hca0 hrn hroO hra2
                             hl0Eq hr0Eq hr1Eq (by omega) (by omega) (by omega) hts hev⟩
                    · tactic => exact trivial
                  all_goals tactic => exact trivial
            · tactic =>
                exfalso
                have h := arityCode_eq_pooled_of_shr16 hcar (by assumption)
                rw [hca0] at h; cases h
            · tactic => exact hret0
          · tactic =>
              rintro Jf hJf
              refine wp_let_cmp_eq_imm_split (fun hopc64 => ?_)
                (fun _ => by simp only [wp]; exact hJf () trivial)
              refine wp_let_cmp_eq_imm_split (fun hna2 => ?_)
                (fun _ => by simp only [wp]; exact hJf () trivial)
              exact absurd ⟨by rw [← hopcEq]; change (w0Bv &&& 65535).toNat = 0x0040
                               rw [hopc64]; rfl,
                by rw [← hnaEq, hna2]; rfl⟩ hnofast

private theorem sc_check_tseitin_nofast_nonin2 (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (h2Lit : Γ.Has "sc_check_tseitin_2lit" scCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "sc_check_tseitin_3lit" scCheckTseitin3LitSpec)
    (hNary : Γ.Has "sc_check_tseitin_nary" scCheckTseitinNarySpec)
    {statePtr stepIdx : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {step : DecodedStep}
    (hst : statePtr = st.workPtr) (hstepLt : stepIdx.toNat < cert.steps.size)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hnofast : ¬ (step.hdr.opc.toNat = 0x0040 ∧ step.hdr.nArg.toNat = 2))
    (hnonin2 : ∀ cn, prob.nodes[step.hdr.concl.toNat]? = some cn → cn.ar ≠ .inline2)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
          StepOp.ofUInt16? s.hdr.opc = some op ∧ isTseitinStepOp op = true) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ⟨⟩) m') :
    Func.wp Γ sc_check_tseitin_body (statePtr, stepIdx, ()) mem Q X := by
  subst hst; unfold Func.wp sc_check_tseitin_body
  have hQ' : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
        StepOp.ofUInt16? s.hdr.opc = some op ∧ isTseitinStepOp op = true) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ()) mem :=
    fun rc h01 hok => hQ rc mem h01 hm hok
  have hret0 : Q (0, ()) mem := hQ' 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨R', hmW⟩ := checkMem_focus_hpcf_cells hm; clear hQ hm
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
      have hstoEq := certSecOff_bv64_toNat hch (5 : BitVec 64)
        (by change cert.hdr.layout.stepOff < 2 ^ 64; omega)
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, _, _, _, _, _⟩ :=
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
      all_goals ftactic => try exact hret0
      · ftactic =>
          obtain ⟨stepOp, hstepOp, hstepTs⟩ :=
            isTseitinStepOp_of_range (opc := step.hdr.opc) (by bv_omega) (by bv_omega)
          have hconclLt : step.hdr.concl.toNat < prob.nodes.size := by bv_omega
          have hconclU32 : UInt32.ofNat conclBv.toNat = step.hdr.concl :=
            u32_eq_of_toNat (by rw [u32_ofNat_toNat (by omega), hconclEq])
        fcall hTyped; rename_i rcT hrcT01 hrcTOk; fsteps_nogrp
        · tactic => exact hret0
        · ftactic =>
            have htyp : ProbTyped prob := by
              have h1 : rcT = 1#64 := by
                rcases hrcT01 with rfl | rfl
                · exact absurd rfl (by assumption)
                · rfl
              exact ⟨le_refl _, fun i hi => (hrcTOk h1).2 i (by omega)⟩
          fcall hProbSec; fsteps_nogrp; fcall hProbSec
          ftactic =>
            have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
              (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
            have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64)
              (by change prob.hdr.layout.poolOff < 2 ^ 64; omega)
            generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (2 : BitVec 64).toNat) = nodeOff
            generalize hgp2 : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
              (3 : BitVec 64).toNat) = poolOff
            rw [hgn] at hnoEq; rw [hgp2] at hpoEq; clear hgn hgp2
            change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
            change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
            refine wp_join_grp_mem (fun _ => True) ?_ ?_
          · ftactic =>
              rintro _ _
              obtain ⟨cn, hcn, hcna0, hcna1, hcnop, hcnar, _⟩ :=
                hpv.node_get step.hdr.concl.toNat hconclLt
            fsteps_nogrp; fcall hRd32
            ftactic =>
              have hcop := rd32Bv64_u16_of_off (nodeOff + conclBv * 16 + 8) (by bv_omega) hcnop
              have hcar := rd32Bv64_hi16_u16_of_off (nodeOff + conclBv * 16 + 8) (by bv_omega) hcnar
              generalize hgw : rd32Bv64 probBytes (nodeOff + conclBv * 16 + 8).toNat = cw2Bv
              rw [hgw] at hcop hcar; clear hgw
            fsteps_nogrp
            · tactic => exact hret0
            · tactic =>
                exact absurd (arityCode_eq_inline2_of_shr16 hcar (by assumption)) (hnonin2 cn hcn)
            · ftactic =>
                have hcoO : cn.op = NodeOp.or.toUInt16 :=
                  u16_eq_of_toNat (by change cn.op.toNat = 10; bv_omega)
                have hcaP : cn.ar = .pooled := arityCode_eq_pooled_of_shr16 hcar (by assumption)
                have hcpb := pool_bound_of_typed_pooled htyp hconclLt hcn hcaP
              fcall hRd32; fsteps_nogrp; fcall hRd32
              ftactic =>
                have hcpoEq := rd32Bv64_u32_of_off (nodeOff + conclBv * 16) (by bv_omega) hcna0
                have hclenEq := rd32Bv64_u32_of_off (nodeOff + conclBv * 16 + 4) (by bv_omega) hcna1
                generalize hgp : rd32Bv64 probBytes (nodeOff + conclBv * 16).toNat = cpoBv
                generalize hgl : rd32Bv64 probBytes (nodeOff + conclBv * 16 + 4).toNat = clenBv
                rw [hgp] at hcpoEq; rw [hgl] at hclenEq; clear hgp hgl
              fsteps_nogrp
              · ftactic =>
                  have hlen2 : cn.a1.toNat = 2 := by bv_omega
                  obtain ⟨hp0, hp1, h0lt, h1lt⟩ :=
                    pooled_pair_r2b hpv hwf hconclLt hcn hcoO hcaP hcpb hlen2
                fcall hRd32; fsteps_nogrp; fcall hRd32
                ftactic =>
                  have h0Eq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + cpoBv * 4)
                    (prob.hdr.layout.poolOff + 4 * cn.a0.toNat) (by bv_omega)
                  have h1Eq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (cpoBv + 1) * 4)
                    (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 1)) (by bv_omega)
                  generalize hg0 : rd32Bv64 probBytes (poolOff + cpoBv * 4).toNat = l0Bv
                  generalize hg1 : rd32Bv64 probBytes (poolOff + (cpoBv + 1) * 4).toNat = l1Bv
                  rw [hg0] at h0Eq; rw [hg1] at h1Eq; clear hg0 hg1
                fcall h2Lit; rename_i rc2 hrc201 hrc2Ok; fsteps_nogrp
                tactic =>
                  refine hQ' rc2 hrc201 fun h1 => ?_
                  obtain ⟨_, _, hts, hev⟩ := hrc2Ok h1
                  exact ⟨⟨step, stepOp, hstep0, hstepOp, hstepTs⟩,
                    concl_2lit_pool hwf htyp hstep0 hcn hcoO hcaP hlen2 hp0 hp1 h0Eq h1Eq hts hev⟩
              · ftactic => refine wp_join_grp_mem (fun _ => True) ?_ ?_
                · ftactic => rintro _ _
                  fcall hNary; rename_i rcN hrcN01 hrcNOk; fsteps_nogrp
                  tactic =>
                    refine hQ' rcN hrcN01 fun h1 => ?_
                    obtain ⟨op, _, hts, hev⟩ := hrcNOk h1
                    refine ⟨⟨step, stepOp, hstep0, hstepOp, hstepTs⟩,
                      stepConclSound_of_probDag hwf htyp hstep0 (by omega) fun M _ _ => ?_⟩
                    obtain ⟨ps, p, q, r, himp⟩ := hev M (defaultVarEnv M)
                    have h1' := himp (tseitin_rule_prop_valid op hts ps p q r)
                    rwa [hconclU32] at h1'
                · ftactic => rintro _ _
                  fsteps_nogrp
                  · ftactic =>
                      have hlen3 : cn.a1.toNat = 3 := by bv_omega
                      obtain ⟨hp0, hp1, hp2, h0lt, h1lt, h2lt, _⟩ :=
                        pooled_triple_r2b hpv hwf htyp hconclLt hcn hcoO hcaP hcpb hlen3
                    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have h0Eq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + cpoBv * 4)
                        (prob.hdr.layout.poolOff + 4 * cn.a0.toNat) (by bv_omega)
                      have h1Eq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (cpoBv + 1) * 4)
                        (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 1)) (by bv_omega)
                      have h2Eq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (cpoBv + 2) * 4)
                        (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 2)) (by bv_omega)
                      generalize hg0 : rd32Bv64 probBytes (poolOff + cpoBv * 4).toNat = l0Bv
                      generalize hg1 : rd32Bv64 probBytes (poolOff + (cpoBv + 1) * 4).toNat = l1Bv
                      generalize hg2 : rd32Bv64 probBytes (poolOff + (cpoBv + 2) * 4).toNat = l2Bv
                      rw [hg0] at h0Eq; rw [hg1] at h1Eq; rw [hg2] at h2Eq; clear hg0 hg1 hg2
                      obtain ⟨sn, ssr, hsn, hssr, hsb⟩ :=
                        prob_child_bool_of_or_pooled htyp hcn hcoO hcaP (k := 0) (by omega)
                          (by simpa using hp0)
                      rw [← h0Eq] at hsn
                      have hpk := bv64_pack32_toNat (a := l1Bv) (b := l2Bv) (by omega) (by omega)
                    fsteps_nogrp; fcall h3Lit; rename_i rc3 _ hrc3Ok; fsteps_nogrp
                    · tactic =>
                        obtain ⟨_, _, hts, hev⟩ := hrc3Ok (by assumption)
                        exact hQ' 1#64 (Or.inr rfl) fun _ =>
                          ⟨⟨step, stepOp, hstep0, hstepOp, hstepTs⟩,
                           concl_3lit_pool hwf htyp hstep0 hcn hcoO hcaP hlen3 hp0 hp1 hp2
                             h0Eq h1Eq h2Eq hts hev⟩
                    · tactic => exact trivial
                  · tactic => exact trivial
            · tactic => exact hret0
          · tactic =>
              rintro Jf hJf
              refine wp_let_cmp_eq_imm_split (fun hopc64 => ?_)
                (fun _ => by simp only [wp]; exact hJf () trivial)
              refine wp_let_cmp_eq_imm_split (fun hna2 => ?_)
                (fun _ => by simp only [wp]; exact hJf () trivial)
              exact absurd ⟨by rw [← hopcEq]; change (w0Bv &&& 65535).toNat = 0x0040
                               rw [hopc64]; rfl,
                by rw [← hnaEq, hna2]; rfl⟩ hnofast

/-- `sc_check_tseitin` satisfies the frozen `scCheckTseitinSpec`. -/
theorem sc_check_tseitin_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hFact : Γ.Has "sc_is_fact_proven" scIsFactProvenSpec)
    (h2Lit : Γ.Has "sc_check_tseitin_2lit" scCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "sc_check_tseitin_3lit" scCheckTseitin3LitSpec)
    (hNary : Γ.Has "sc_check_tseitin_nary" scCheckTseitinNarySpec) :
    ∀ xs m Q X, scCheckTseitinSpec xs m Q X →
      Func.wp Γ sc_check_tseitin_body xs m Q X := by
  rintro ⟨statePtr, stepIdx, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
     hst, _hcurEq, hstepLt, hinv, hm, hQ⟩
  obtain ⟨step, hstep, _⟩ := decodeCertBytes?_stepWordOff hinv.2.1 hstepLt
  by_cases hfast : step.hdr.opc.toNat = 0x0040 ∧ step.hdr.nArg.toNat = 2
  · cases hcn : prob.nodes[step.hdr.concl.toNat]? with
    | none =>
      cases han : prob.nodes[(step.args.getD 0 0).toNat]? with
      | none =>
        exact sc_check_tseitin_fast_nonin2_anonin2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
          hFact h2Lit h3Lit hNary hst hstepLt hinv hm hstep hfast
          (fun _ h => by rw [hcn] at h; cases h) (fun _ h => by rw [han] at h; cases h) hQ
      | some an =>
        by_cases haa : an.ar = .inline2
        · exact sc_check_tseitin_fast_nonin2_ain2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
            hFact h2Lit h3Lit hNary hst hstepLt hinv hm hstep hfast
            (fun _ h => by rw [hcn] at h; cases h) han haa hQ
        · exact sc_check_tseitin_fast_nonin2_anonin2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
            hFact h2Lit h3Lit hNary hst hstepLt hinv hm hstep hfast
            (fun _ h => by rw [hcn] at h; cases h)
            (fun an' h => by rw [han, Option.some.injEq] at h; subst h; exact haa) hQ
    | some cn =>
      by_cases hca : cn.ar = .inline2
      · cases han : prob.nodes[(step.args.getD 0 0).toNat]? with
        | none =>
          exact sc_check_tseitin_fast_in2_anonin2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
            hFact h2Lit h3Lit hst hstepLt hinv hm hstep hfast hcn hca
            (fun _ h => by rw [han] at h; cases h) hQ
        | some an =>
          by_cases haa : an.ar = .inline2
          · exact sc_check_tseitin_fast_in2_ain2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
              hFact h2Lit h3Lit hst hstepLt hinv hm hstep hfast hcn hca han haa hQ
          · exact sc_check_tseitin_fast_in2_anonin2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
              hFact h2Lit h3Lit hst hstepLt hinv hm hstep hfast hcn hca
              (fun an' h => by rw [han, Option.some.injEq] at h; subst h; exact haa) hQ
      · cases han : prob.nodes[(step.args.getD 0 0).toNat]? with
        | none =>
          exact sc_check_tseitin_fast_nonin2_anonin2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
            hFact h2Lit h3Lit hNary hst hstepLt hinv hm hstep hfast
            (fun cn' h => by rw [hcn, Option.some.injEq] at h; subst h; exact hca)
            (fun _ h => by rw [han] at h; cases h) hQ
        | some an =>
          by_cases haa : an.ar = .inline2
          · exact sc_check_tseitin_fast_nonin2_ain2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
              hFact h2Lit h3Lit hNary hst hstepLt hinv hm hstep hfast
              (fun cn' h => by rw [hcn, Option.some.injEq] at h; subst h; exact hca) han haa hQ
          · exact sc_check_tseitin_fast_nonin2_anonin2 Γ hRd32 hProbSec hCertSec hFindStep hTyped
              hFact h2Lit h3Lit hNary hst hstepLt hinv hm hstep hfast
              (fun cn' h => by rw [hcn, Option.some.injEq] at h; subst h; exact hca)
              (fun an' h => by rw [han, Option.some.injEq] at h; subst h; exact haa) hQ
  · cases hcn : prob.nodes[step.hdr.concl.toNat]? with
    | none =>
      exact sc_check_tseitin_nofast_nonin2 Γ hRd32 hProbSec hCertSec hFindStep hTyped h2Lit
        h3Lit hNary hst hstepLt hinv hm hstep hfast (fun _ h => by rw [hcn] at h; cases h) hQ
    | some cn =>
      by_cases hca : cn.ar = .inline2
      · exact sc_check_tseitin_nofast_in2 Γ hRd32 hProbSec hCertSec hFindStep hTyped h2Lit
          h3Lit hst hstepLt hinv hm hstep hfast hcn hca hQ
      · exact sc_check_tseitin_nofast_nonin2 Γ hRd32 hProbSec hCertSec hFindStep hTyped h2Lit
          h3Lit hNary hst hstepLt hinv hm hstep hfast
          (fun cn' h => by rw [hcn, Option.some.injEq] at h; subst h; exact hca) hQ

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
