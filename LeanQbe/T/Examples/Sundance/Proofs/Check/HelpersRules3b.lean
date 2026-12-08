/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proof: `sc_check_dt_core` (`HelpersRules3b`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) `sc_check_dt_core`
(`dtClash`, `dtInjective`, `dtCollapseSelector`, `dtCollapseTester`) against `scCheckDtCoreSpec`.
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

private def DtTestIsNegF (prob : SundanceProb) (concl inner : BitVec 64)
    (res : Tup Val [i64]) : Prop :=
  (res.1 = 1#64 ∧ ∃ nc, prob.nodes[concl.toNat]? = some nc ∧
    nc.op = NodeOp.not.toUInt16 ∧ nc.ar = .inline1 ∧
    inner.toNat = nc.a0.toNat ∧ nc.a0.toNat < prob.nodes.size) ∨
  res.1 = 0#64

private def DtTestTidF (prob : SundanceProb) (concl isNeg : BitVec 64)
    (res : Tup Val [i64]) : Prop :=
  res.1.toNat < prob.nodes.size ∧
  ((isNeg = 1#64 ∧ ∃ nc, prob.nodes[concl.toNat]? = some nc ∧
      nc.op = NodeOp.not.toUInt16 ∧ nc.ar = .inline1 ∧ res.1.toNat = nc.a0.toNat) ∨
   (isNeg = 0#64 ∧ res.1 = concl))

private theorem ctor_term_of_spec {prob : SundanceProb} {nd : NodeRec} {cBv : BitVec 64}
    {target : Nat}
    (hspec : ((nd.ar = .inline0 ∨ nd.ar = .symRef) ∧ nd.op = NodeOp.symRef.toUInt16 ∧
        ∃ sr, prob.syms[nd.a0.toNat]? = some sr ∧ sr.kind ≠ .varSym ∧ cBv.toNat = nd.a0.toNat) ∨
      (nd.ar = .symApp ∧ nd.op = NodeOp.symApp.toUInt16 ∧ 1 ≤ nd.a1.toNat ∧
        ∃ cid, prob.pool[nd.a0.toNat]? = some cid ∧ cBv.toNat = cid.toNat))
    (hEq : target = cBv.toNat) :
    ((nd.ar = .inline0 ∨ nd.ar = .symRef) ∧ nd.op = NodeOp.symRef.toUInt16 ∧
      nd.a0.toNat = target ∧ ∃ sr, prob.syms[target]? = some sr ∧ sr.kind ≠ .varSym) ∨
    (nd.ar = .symApp ∧ nd.op = NodeOp.symApp.toUInt16 ∧ 1 ≤ nd.a1.toNat ∧
      ∃ cid, prob.pool[nd.a0.toNat]? = some cid ∧ cid.toNat = target) := by
  rcases hspec with ⟨har, hop, sr, hsr, hnv, hca⟩ | ⟨har, hop, ha1, cid, hcid, hca⟩
  · refine Or.inl ⟨har, hop, by omega, sr, ?_, hnv⟩; rwa [hEq, hca]
  · exact Or.inr ⟨har, hop, ha1, cid, hcid, by omega⟩

private theorem dtInj_finish {prob : SundanceProb} {probBytes : List UInt8}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {concl k a1Bv a2Bv sidBv : BitVec 64}
    {cn nNot nt na n1 n2 : NodeRec} {sr : SortRec} {dw : DtDeclWire} {cw : DtCtorWire}
    (hconcl : concl.toNat < prob.nodes.size) (hnnLt : prob.nodes.size < 2 ^ 32)
    (hcn : prob.nodes[concl.toNat]? = some cn) (hoO : cn.op = NodeOp.or.toUInt16)
    (haO : cn.ar = .inline2) (hnNot : prob.nodes[cn.a0.toNat]? = some nNot)
    (hoN : nNot.op = NodeOp.not.toUInt16) (haN : nNot.ar = .inline1)
    (hnt : prob.nodes[nNot.a0.toNat]? = some nt) (hoT : nt.op = NodeOp.eq.toUInt16)
    (haT : nt.ar = .inline2) (hna : prob.nodes[cn.a1.toNat]? = some na)
    (hoA : na.op = NodeOp.eq.toUInt16) (haA : na.ar = .inline2)
    (hn1 : prob.nodes[nt.a0.toNat]? = some n1) (ho1 : n1.op = NodeOp.symApp.toUInt16)
    (har1 : n1.ar = .symApp) (hn2 : prob.nodes[nt.a1.toNat]? = some n2)
    (ho2 : n2.op = NodeOp.symApp.toUInt16) (har2 : n2.ar = .symApp)
    (hlenE : n1.a1 = n2.a1) (hge2 : 2 ≤ n1.a1.toNat)
    (hsr : prob.sorts[n1.sortId.toNat]? = some sr) (hdtK : sr.kind = .dt)
    (hdw : dw ∈ prob.dts.toList) (hds : dw.sortId.toNat = sidBv.toNat)
    (hsidEq : sidBv.toNat = n1.sortId.toNat) (hcw : cw ∈ dw.ctors.toList)
    (hp1C : prob.pool[n1.a0.toNat]? = some cw.ctorSym)
    (hp2C : prob.pool[n2.a0.toNat]? = some cw.ctorSym)
    (hk1 : 1 ≤ k.toNat) (hkLt : k.toNat < n1.a1.toNat)
    (hpk1 : prob.pool[n1.a0.toNat + k.toNat]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (n1.a0.toNat + k.toNat))))
    (hpk2 : prob.pool[n2.a0.toNat + k.toNat]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (n2.a0.toNat + k.toNat))))
    (ha1Eq : a1Bv.toNat = na.a0.toNat) (ha2Eq : a2Bv.toNat = na.a1.toNat)
    {m1Bv m2Bv : BitVec 64}
    (hm1R : m1Bv.toNat =
      (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (n1.a0.toNat + k.toNat))).toNat)
    (hm2R : m2Bv.toNat =
      (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (n2.a0.toNat + k.toNat))).toNat)
    (hm1 : m1Bv = a1Bv) (hm2 : m2Bv = a2Bv) :
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
      evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat) := by
  intro M ρ hdtAx
  have hcid : (UInt32.ofNat concl.toNat).toNat = concl.toNat := u32_ofNat_toNat (by omega)
  have hka1 : prob.pool[n1.a0.toNat + k.toNat]? = some na.a0 := by
    rw [hpk1]; congr 1
    exact u32_eq_of_toNat (by rw [← hm1R, hm1, ha1Eq])
  have hka2 : prob.pool[n2.a0.toNat + k.toNat]? = some na.a1 := by
    rw [hpk2]; congr 1
    exact u32_eq_of_toNat (by rw [← hm2R, hm2, ha2Eq])
  exact dtInjective_of_check hwf htyp M ρ hdtAx (by rwa [hcid]) hoO haO rfl hnNot hoN haN rfl
    hnt hoT haT rfl rfl hna hoA haA rfl rfl hn1 ho1 har1 hn2 ho2 har2 hlenE hge2 hsr hdtK
    hdw (u32_eq_of_toNat (by rw [hds, hsidEq])) hcw hp1C hp2C hk1 hkLt hka1 hka2

private theorem dtSel_finish {prob : SundanceProb} {probBytes : List UInt8}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {concl selPos j selBv rhsBv sidBv : BitVec 64}
    {ne nl na : NodeRec} {sr : SortRec} {dw : DtDeclWire} {cw : DtCtorWire}
    (hconcl : concl.toNat < prob.nodes.size) (hnnLt : prob.nodes.size < 2 ^ 32)
    (hne : prob.nodes[concl.toNat]? = some ne) (hoE : ne.op = NodeOp.eq.toUInt16)
    (haE : ne.ar = .inline2) (hnl : prob.nodes[ne.a0.toNat]? = some nl)
    (hoL : nl.op = NodeOp.symApp.toUInt16) (haL : nl.ar = .symApp) (hl2 : nl.a1.toNat = 2)
    (hselP : prob.pool[nl.a0.toNat]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * nl.a0.toNat)))
    (happP : prob.pool[nl.a0.toNat + 1]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nl.a0.toNat + 1))))
    (hna : prob.nodes[(rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (nl.a0.toNat + 1))).toNat]? =
      some na)
    (hoA : na.op = NodeOp.symApp.toUInt16) (haA : na.ar = .symApp) (haGe2 : 2 ≤ na.a1.toNat)
    (hcpC : prob.pool[na.a0.toNat]? = some cw.ctorSym)
    (hsr : prob.sorts[na.sortId.toNat]? = some sr) (hdtK : sr.kind = .dt)
    (hdw : dw ∈ prob.dts.toList) (hds : dw.sortId.toNat = sidBv.toNat)
    (hsidEq : sidBv.toNat = na.sortId.toNat) (hcw : cw ∈ dw.ctors.toList)
    (hjN : j.toNat < cw.selSyms.size) (hjA : j.toNat + 1 < na.a1.toNat)
    (hselR : prob.dtRaw[selPos.toNat + j.toNat]? = cw.selSyms[j.toNat]?)
    (hdtJ : prob.dtRaw[selPos.toNat + j.toNat]? =
      some (rd32Bs probBytes (prob.hdr.layout.dtOff + 4 * (selPos.toNat + j.toNat))))
    (hplJ : prob.pool[na.a0.toNat + 1 + j.toNat]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (na.a0.toNat + 1 + j.toNat))))
    (hselEq : selBv.toNat = (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * nl.a0.toNat)).toNat)
    (hrhsEq : rhsBv.toNat = ne.a1.toNat)
    {m1Bv m2Bv : BitVec 64}
    (hm1R : m1Bv.toNat =
      (rd32Bs probBytes (prob.hdr.layout.dtOff + 4 * (selPos.toNat + j.toNat))).toNat)
    (hm2R : m2Bv.toNat =
      (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (na.a0.toNat + 1 + j.toNat))).toNat)
    (hm1 : m1Bv = selBv) (hm2 : m2Bv = rhsBv) :
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
      evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat) := by
  intro M ρ hdtAx
  have hcid : (UInt32.ofNat concl.toNat).toNat = concl.toNat := u32_ofNat_toNat (by omega)
  have hsj : cw.selSyms[j.toNat]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * nl.a0.toNat)) := by
    rw [← hselR, hdtJ]; congr 1
    exact u32_eq_of_toNat (by rw [← hm1R, hm1, hselEq])
  have hrj : prob.pool[na.a0.toNat + 1 + j.toNat]? = some ne.a1 := by
    rw [hplJ]; congr 1
    exact u32_eq_of_toNat (by rw [← hm2R, hm2, hrhsEq])
  exact dtCollapseSel_of_check hwf htyp M ρ hdtAx (by rwa [hcid]) hoE haE rfl rfl hnl hoL haL
    hl2 hselP happP hna hoA haA haGe2 hcpC hsr hdtK hdw
    (u32_eq_of_toNat (by rw [hds, hsidEq])) hcw hjN hjA hsj hrj

private theorem sc_check_dt_core_clash (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hTermCtor : Γ.Has "sc_dt_term_ctor" scDtTermCtorSpec)
    (hFindPair : Γ.Has "sc_dt_find_pair" scDtFindPairSpec)
    {probPtr nodeOff poolOff dtOff opc concl : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hdt : dtOff.toNat = prob.hdr.layout.dtOff)
    (hconcl : concl.toNat < prob.nodes.size)
    (hopc : opc.toNat = 0x00D2)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) → Q (rc, ()) mem) :
    Func.wp Γ sc_check_dt_core_body (probPtr, nodeOff, poolOff, dtOff, opc, concl, ()) mem Q X := by
  unfold Func.wp sc_check_dt_core_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound; have hnnLt := hv.nNodes_lt
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hndtEq := rd32Bv64_eq_of_off (36 : BitVec 64) rfl hv.nDt_eq
      have hsoEq := probSecOff_bv64_toNat hph (0 : BitVec 64) (by simp [probSecOff]; omega)
      generalize hgnd : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
      generalize hgso : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (0 : BitVec 64).toNat) = sortOff
      rw [hgnd] at hndtEq; rw [hgso] at hsoEq; clear hgnd hgso
      change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
      sym =>
        fsteps_nogrp
        · fcall hUnwrap; rename_i eqTid heqOk; fsteps_nogrp
          · tactic => exact hret0
          · ftactic =>
              obtain ⟨nc, hnc, hoN, haN, heqE, heqLt⟩ := heqOk (by assumption)
              obtain ⟨ne, hne, hne0, hne1, hneop, hnear, _⟩ := hv.node_get nc.a0.toNat heqLt
              sym =>
                fcall hRd32
                ftactic =>
                  have heop := rd32Bv64_u16_of_off (nodeOff + eqTid * 16 + 8) (by bv_omega) hneop
                  have hear :=
                    rd32Bv64_hi16_u16_of_off (nodeOff + eqTid * 16 + 8) (by bv_omega) hnear
                  generalize hgw : rd32Bv64 probBytes (nodeOff + eqTid * 16 + 8).toNat = ew2Bv
                  rw [hgw] at heop hear; clear hgw
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hret0
                    · tactic => exact hret0
                    · ftactic =>
                        have hoE : ne.op = NodeOp.eq.toUInt16 :=
                          u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                        have haE : ne.ar = .inline2 :=
                          arityCode_eq_inline2_of_shr16 hear (by assumption)
                        obtain ⟨ht1lt, ht2lt⟩ := inline2_children_lt hwf heqLt hne haE
                        obtain ⟨n1, hn1, _, _, _, _, hns1⟩ := hv.node_get ne.a0.toNat (by omega)
                        obtain ⟨n2, hn2, _, _, _, _, _⟩ := hv.node_get ne.a1.toNat (by omega)
                        have hsidLt := node_sortId_lt htyp (by omega) hn1
                        obtain ⟨sr, hsr, hsk, _⟩ := hv.sort_get n1.sortId.toNat hsidLt
                        sym =>
                          fcall hRd32; fsteps_nogrp; fcall hRd32
                          ftactic =>
                            have ht1Eq := rd32Bv64_u32_of_off (nodeOff + eqTid * 16)
                              (by bv_omega) hne0
                            have ht2Eq := rd32Bv64_u32_of_off (nodeOff + eqTid * 16 + 4)
                              (by bv_omega) hne1
                            generalize hgt1 : rd32Bv64 probBytes (nodeOff + eqTid * 16).toNat = t1Bv
                            generalize hgt2 : rd32Bv64 probBytes
                              (nodeOff + eqTid * 16 + 4).toNat = t2Bv
                            rw [hgt1] at ht1Eq; rw [hgt2] at ht2Eq; clear hgt1 hgt2
                            sym =>
                              fsteps_nogrp; fcall hRd32
                              ftactic =>
                                have hsidEq := rd32Bv64_u32_of_off (nodeOff + t1Bv * 16 + 12)
                                  (by bv_omega) hns1
                                generalize hgs : rd32Bv64 probBytes
                                  (nodeOff + t1Bv * 16 + 12).toNat = sidBv
                                rw [hgs] at hsidEq; clear hgs
                                sym =>
                                  fsteps_nogrp; fcall hRd32
                                  ftactic =>
                                    have hskEq := rd32Bv64_u32_of_off (sortOff + sidBv * 16 + 4)
                                      (by bv_omega) hsk
                                    generalize hgsk : rd32Bv64 probBytes
                                      (sortOff + sidBv * 16 + 4).toNat = skBv
                                    rw [hgsk] at hskEq; clear hgsk
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => exact hret0
                                      · ftactic =>
                                          have hdtK : sr.kind = .dt :=
                                            (sortKind_of_toNat hskEq.symm).2.2.2.2 (by bv_omega)
                                          sym =>
                                            fcall hTermCtor; rename_i c1 hc1Ok; fsteps_nogrp
                                            fcall hTermCtor; rename_i c2 hc2Ok; fsteps_nogrp
                                            · tactic => exact hret0
                                            · tactic => exact hret0
                                            · tactic => exact hret0
                                            · fcall hFindPair; rename_i rcP hrcP01 hrcPOk
                                              fsteps_nogrp
                                              tactic =>
                                                refine hQ rcP hrcP01 fun h1 M ρ hdtAx => ?_
                                                obtain ⟨n1', hn1', htm1⟩ := hc1Ok (by assumption)
                                                rw [ht1Eq, hn1, Option.some.injEq] at hn1'
                                                subst n1'
                                                obtain ⟨n2', hn2', htm2⟩ := hc2Ok (by assumption)
                                                rw [ht2Eq, hn2, Option.some.injEq] at hn2'
                                                subst n2'
                                                obtain ⟨dw, hdw, dc1, hdc1, dc2, hdc2, hds, hc1E,
                                                  hc2E⟩ := hrcPOk h1
                                                have hcid : (UInt32.ofNat concl.toNat).toNat =
                                                    concl.toNat := u32_ofNat_toNat (by omega)
                                                have hdiff : dc1.ctorSym ≠ dc2.ctorSym := by
                                                  intro heq; apply (by assumption : c1 ≠ c2)
                                                  exact BitVec.eq_of_toNat_eq
                                                    (by rw [← hc1E, ← hc2E, heq])
                                                exact dtClash_of_check hwf htyp M ρ hdtAx
                                                  (by rwa [hcid]) hoN haN rfl hne hoE haE rfl rfl
                                                  hn1 hn2 hsr hdtK hdw
                                                  (u32_eq_of_toNat (by rw [hds, hsidEq]))
                                                  hdc1 hdc2 hdiff
                                                  (ctor_term_of_spec htm1 hc1E)
                                                  (ctor_term_of_spec htm2 hc2E)

private theorem sc_check_dt_core_inj (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hFindCtor : Γ.Has "sc_dt_find_ctor" scDtFindCtorSpec)
    {probPtr nodeOff poolOff dtOff opc concl : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hdt : dtOff.toNat = prob.hdr.layout.dtOff)
    (hconcl : concl.toNat < prob.nodes.size)
    (hopc : opc.toNat = 0x00D1)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) → Q (rc, ()) mem) :
    Func.wp Γ sc_check_dt_core_body (probPtr, nodeOff, poolOff, dtOff, opc, concl, ()) mem Q X := by
  unfold Func.wp sc_check_dt_core_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound; have hnnLt := hv.nNodes_lt
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨cn, hcn, hcna0, hcna1, hcnop, hcnar, _⟩ := hv.node_get concl.toNat hconcl
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hndtEq := rd32Bv64_eq_of_off (36 : BitVec 64) rfl hv.nDt_eq
      have hsoEq := probSecOff_bv64_toNat hph (0 : BitVec 64) (by simp [probSecOff]; omega)
      generalize hgnd : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
      generalize hgso : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (0 : BitVec 64).toNat) = sortOff
      rw [hgnd] at hndtEq; rw [hgso] at hsoEq; clear hgnd hgso
      change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hcop := rd32Bv64_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hcnop
      have hcar := rd32Bv64_hi16_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hcnar
      generalize hgw : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = cw2Bv
      rw [hgw] at hcop hcar; clear hgw
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have hoO : cn.op = NodeOp.or.toUInt16 :=
        u16_eq_of_toNat (by change cn.op.toNat = 10; bv_omega)
      have haO : cn.ar = .inline2 := arityCode_eq_inline2_of_shr16 hcar (by assumption)
      obtain ⟨hc0lt, hc1lt⟩ := inline2_children_lt hwf hconcl hcn haO
    fcall hRd32
    ftactic =>
      have hc0Eq := rd32Bv64_u32_of_off (nodeOff + concl * 16) (by bv_omega) hcna0
      generalize hgc0 : rd32Bv64 probBytes (nodeOff + concl * 16).toNat = c0Bv
      rw [hgc0] at hc0Eq; clear hgc0
    fcall hUnwrap; rename_i eqTop heqTOk; fsteps_nogrp; fcall hRd32
    ftactic =>
      have heqAEq := rd32Bv64_u32_of_off (nodeOff + concl * 16 + 4) (by bv_omega) hcna1
      generalize hgea : rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat = eqArgBv
      rw [hgea] at heqAEq; clear hgea
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      obtain ⟨nNot, hnNot, hoN, haN, heqTE, heqTLt⟩ := heqTOk (by assumption)
      obtain ⟨nt, hnt, hnt0, hnt1, hntop, hntar, _⟩ := hv.node_get nNot.a0.toNat heqTLt
      obtain ⟨na, hna, hna0, hna1, hnaop, hnaar, _⟩ := hv.node_get cn.a1.toNat (by omega)
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have htop := rd32Bv64_u16_of_off (nodeOff + eqTop * 16 + 8) (by bv_omega) hntop
      have htar := rd32Bv64_hi16_u16_of_off (nodeOff + eqTop * 16 + 8) (by bv_omega) hntar
      have haop := rd32Bv64_u16_of_off (nodeOff + eqArgBv * 16 + 8) (by bv_omega) hnaop
      have haar := rd32Bv64_hi16_u16_of_off (nodeOff + eqArgBv * 16 + 8) (by bv_omega) hnaar
      generalize hgtw : rd32Bv64 probBytes (nodeOff + eqTop * 16 + 8).toNat = tw2Bv
      generalize hgaw : rd32Bv64 probBytes (nodeOff + eqArgBv * 16 + 8).toNat = aw2Bv
      rw [hgtw] at htop htar; rw [hgaw] at haop haar; clear hgtw hgaw
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have hoT : nt.op = NodeOp.eq.toUInt16 :=
        u16_eq_of_toNat (by change nt.op.toNat = 13; bv_omega)
      have haT : nt.ar = .inline2 := arityCode_eq_inline2_of_shr16 htar (by assumption)
      have hoA : na.op = NodeOp.eq.toUInt16 :=
        u16_eq_of_toNat (by change na.op.toNat = 13; bv_omega)
      have haA : na.ar = .inline2 := arityCode_eq_inline2_of_shr16 haar (by assumption)
      obtain ⟨ht1lt, ht2lt⟩ := inline2_children_lt hwf heqTLt hnt haT
      obtain ⟨n1, hn1, hn10, hn11, hn1op, hn1ar, hn1s⟩ := hv.node_get nt.a0.toNat (by omega)
      obtain ⟨n2, hn2, hn20, hn21, hn2op, hn2ar, _⟩ := hv.node_get nt.a1.toNat (by omega)
      have hsidLt := node_sortId_lt htyp (by omega) hn1
      obtain ⟨sr, hsr, hsk, _⟩ := hv.sort_get n1.sortId.toNat hsidLt
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have ht1Eq := rd32Bv64_u32_of_off (nodeOff + eqTop * 16) (by bv_omega) hnt0
      have ht2Eq := rd32Bv64_u32_of_off (nodeOff + eqTop * 16 + 4) (by bv_omega) hnt1
      have ha1Eq := rd32Bv64_u32_of_off (nodeOff + eqArgBv * 16) (by bv_omega) hna0
      have ha2Eq := rd32Bv64_u32_of_off (nodeOff + eqArgBv * 16 + 4) (by bv_omega) hna1
      generalize h1 : rd32Bv64 probBytes (nodeOff + eqTop * 16).toNat = t1Bv
      generalize h2 : rd32Bv64 probBytes (nodeOff + eqTop * 16 + 4).toNat = t2Bv
      generalize h3 : rd32Bv64 probBytes (nodeOff + eqArgBv * 16).toNat = a1Bv
      generalize h4 : rd32Bv64 probBytes (nodeOff + eqArgBv * 16 + 4).toNat = a2Bv
      rw [h1] at ht1Eq; rw [h2] at ht2Eq; rw [h3] at ha1Eq; rw [h4] at ha2Eq; clear h1 h2 h3 h4
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hsidEq := rd32Bv64_u32_of_off (nodeOff + t1Bv * 16 + 12) (by bv_omega) hn1s
      generalize hgs : rd32Bv64 probBytes (nodeOff + t1Bv * 16 + 12).toNat = sidBv
      rw [hgs] at hsidEq; clear hgs
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hskEq := rd32Bv64_u32_of_off (sortOff + sidBv * 16 + 4) (by bv_omega) hsk
      generalize hgsk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = skBv
      rw [hgsk] at hskEq; clear hgsk
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      have hdtK : sr.kind = .dt := (sortKind_of_toNat hskEq.symm).2.2.2.2 (by bv_omega)
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have h1op := rd32Bv64_u16_of_off (nodeOff + t1Bv * 16 + 8) (by bv_omega) hn1op
      have h1ar := rd32Bv64_hi16_u16_of_off (nodeOff + t1Bv * 16 + 8) (by bv_omega) hn1ar
      have h2op := rd32Bv64_u16_of_off (nodeOff + t2Bv * 16 + 8) (by bv_omega) hn2op
      have h2ar := rd32Bv64_hi16_u16_of_off (nodeOff + t2Bv * 16 + 8) (by bv_omega) hn2ar
      generalize gw1 : rd32Bv64 probBytes (nodeOff + t1Bv * 16 + 8).toNat = w1Bv
      generalize gw2 : rd32Bv64 probBytes (nodeOff + t2Bv * 16 + 8).toNat = w2Bv
      rw [gw1] at h1op h1ar; rw [gw2] at h2op h2ar; clear gw1 gw2
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have ho1 : n1.op = NodeOp.symApp.toUInt16 :=
        u16_eq_of_toNat (by change n1.op.toNat = 1; bv_omega)
      have har1 : n1.ar = .symApp := arityCode_eq_symApp_of_shr16 h1ar (by assumption)
      have ho2 : n2.op = NodeOp.symApp.toUInt16 :=
        u16_eq_of_toNat (by change n2.op.toNat = 1; bv_omega)
      have har2 : n2.ar = .symApp := arityCode_eq_symApp_of_shr16 h2ar (by assumption)
      obtain ⟨_, hpb1⟩ := pool_bound_of_typed_symApp htyp (by omega) hn1 har1
      obtain ⟨_, hpb2⟩ := pool_bound_of_typed_symApp htyp (by omega) hn2 har2
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hp1E := rd32Bv64_u32_of_off (nodeOff + t1Bv * 16) (by bv_omega) hn10
      have hn1E := rd32Bv64_u32_of_off (nodeOff + t1Bv * 16 + 4) (by bv_omega) hn11
      have hp2E := rd32Bv64_u32_of_off (nodeOff + t2Bv * 16) (by bv_omega) hn20
      have hn2E := rd32Bv64_u32_of_off (nodeOff + t2Bv * 16 + 4) (by bv_omega) hn21
      generalize gp1 : rd32Bv64 probBytes (nodeOff + t1Bv * 16).toNat = p1Bv
      generalize gn1 : rd32Bv64 probBytes (nodeOff + t1Bv * 16 + 4).toNat = n1Bv
      generalize gp2 : rd32Bv64 probBytes (nodeOff + t2Bv * 16).toNat = p2Bv
      generalize gn2 : rd32Bv64 probBytes (nodeOff + t2Bv * 16 + 4).toNat = n2Bv
      rw [gp1] at hp1E; rw [gn1] at hn1E; rw [gp2] at hp2E; rw [gn2] at hn2E; clear gp1 gn1 gp2 gn2
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have hlenE : n1.a1 = n2.a1 := u32_eq_of_toNat (by bv_omega)
      have hge2 : 2 ≤ n1.a1.toNat := by bv_omega
      have hpp1 := hv.pool_get n1.a0.toNat (by omega)
      have hpp2 := hv.pool_get n2.a0.toNat (by omega)
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hcs1 := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + p1Bv * 4)
        (prob.hdr.layout.poolOff + 4 * n1.a0.toNat) (by bv_omega)
      have hcs2 := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + p2Bv * 4)
        (prob.hdr.layout.poolOff + 4 * n2.a0.toNat) (by bv_omega)
      generalize gc1 : rd32Bv64 probBytes (poolOff + p1Bv * 4).toNat = csymBv
      generalize gc2 : rd32Bv64 probBytes (poolOff + p2Bv * 4).toNat = csym2Bv
      rw [gc1] at hcs1; rw [gc2] at hcs2; clear gc1 gc2
    fsteps_nogrp
    · tactic => exact hret0
    fcall hFindCtor; rename_i fcR hfcOk; fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      obtain ⟨dw, hdw, cw, hcw, hds, hcsM, _⟩ := hfcOk (by assumption)
      have hp1C : prob.pool[n1.a0.toNat]? = some cw.ctorSym := by
        rw [hpp1]; congr 1; exact u32_eq_of_toNat (by omega)
      have hp2C : prob.pool[n2.a0.toNat]? = some cw.ctorSym := by
        rw [hpp2]; congr 1
        have hcm : csymBv = csym2Bv := by assumption
        exact u32_eq_of_toNat (by rw [← hcs2, ← hcm, ← hcsM])
      clear hProbSec hUnwrap hFindCtor hdt hph hsortB hnodeB hndtEq hsoEq
        hcna0 hcna1 hcnop hcnar hnt0 hnt1 hntop hntar hna0 hna1 hnaop hnaar
        hn10 hn11 hn1op hn1ar hn20 hn21 hn2op hn2ar hsk hpp1 hpp2 hfcOk hcs1 hcs2
        hcop hcar heqTOk htop htar haop haar h1op h1ar h2op h2ar hskEq
      refine wp_loop_inv (ts := [i64])
        (fun (k, ()) ml => ml = mem ∧ 1 ≤ k.toNat ∧ k.toNat ≤ n1.a1.toNat)
        (fun (k, ()) _ => n1.a1.toNat - k.toNat) ?_ ?_
    · ftactic => rintro J hJ
      fsteps
      tactic => exact ⟨rfl, by bv_omega, by bv_omega⟩
    · ftactic =>
        rintro J ⟨k, ⟨⟩⟩ ml hi ih
        rcases hi with ⟨rfl, hk1, hkLe⟩
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < n1.a1.toNat := by bv_omega
          have hpk1 := hv.pool_get (n1.a0.toNat + k.toNat) (by omega)
          have hpk2 := hv.pool_get (n2.a0.toNat + k.toNat)
            (by have := congrArg UInt32.toNat hlenE; omega)
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        · ftactic => rintro Jstep _
          fsteps_nogrp
          tactic => bv_omega
          tactic => exact ⟨rfl, by bv_omega, by bv_omega⟩
        · ftactic => rintro _ _
          fsteps_nogrp; fcall hRd32
          ftactic =>
            have hm1R := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (p1Bv + k) * 4)
              (prob.hdr.layout.poolOff + 4 * (n1.a0.toNat + k.toNat)) (by bv_omega)
            generalize gm1 : rd32Bv64 probBytes (poolOff + (p1Bv + k) * 4).toNat = m1Bv
            rw [gm1] at hm1R; clear gm1
          fsteps_nogrp
          · fcall hRd32
            ftactic =>
              have hm2R := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (p2Bv + k) * 4)
                (prob.hdr.layout.poolOff + 4 * (n2.a0.toNat + k.toNat)) (by bv_omega)
              generalize gm2 : rd32Bv64 probBytes (poolOff + (p2Bv + k) * 4).toNat = m2Bv
              rw [gm2] at hm2R; clear gm2
            fsteps_nogrp
            · tactic =>
                exact hQ 1#64 (Or.inr rfl) fun _ => dtInj_finish hwf htyp hconcl hnnLt
                  hcn hoO haO (by rwa [← hc0Eq]) hoN haN hnt hoT haT hna hoA haA hn1 ho1 har1
                  hn2 ho2 har2 hlenE hge2 hsr hdtK hdw hds hsidEq hcw hp1C hp2C hk1 hkLt
                  hpk1 hpk2 ha1Eq ha2Eq hm1R hm2R (by assumption) (by assumption)
            · tactic => exact trivial
          · tactic => exact trivial
      · tactic => exact hret0

private theorem sc_check_dt_core_sel (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hFindCtor : Γ.Has "sc_dt_find_ctor" scDtFindCtorSpec)
    {probPtr nodeOff poolOff dtOff opc concl : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hdt : dtOff.toNat = prob.hdr.layout.dtOff)
    (hconcl : concl.toNat < prob.nodes.size)
    (hopc : opc.toNat = 0x00D3)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) → Q (rc, ()) mem) :
    Func.wp Γ sc_check_dt_core_body (probPtr, nodeOff, poolOff, dtOff, opc, concl, ()) mem Q X := by
  unfold Func.wp sc_check_dt_core_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound; have hdtB := hv.dt_bound; have hnnLt := hv.nNodes_lt
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  obtain ⟨ne, hne, hne0, hne1, hneop, hnear, _⟩ := hv.node_get concl.toNat hconcl
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hndtEq := rd32Bv64_eq_of_off (36 : BitVec 64) rfl hv.nDt_eq
      have hsoEq := probSecOff_bv64_toNat hph (0 : BitVec 64) (by simp [probSecOff]; omega)
      generalize hgnd : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
      generalize hgso : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (0 : BitVec 64).toNat) = sortOff
      rw [hgnd] at hndtEq; rw [hgso] at hsoEq; clear hgnd hgso
      change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have heop := rd32Bv64_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hneop
      have hear := rd32Bv64_hi16_u16_of_off (nodeOff + concl * 16 + 8) (by bv_omega) hnear
      generalize hgw : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = ew2Bv
      rw [hgw] at heop hear; clear hgw
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have hoE : ne.op = NodeOp.eq.toUInt16 := u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
      have haE : ne.ar = .inline2 := arityCode_eq_inline2_of_shr16 hear (by assumption)
      obtain ⟨hlhsLt, hrhsLt⟩ := inline2_children_lt hwf hconcl hne haE
      obtain ⟨nl, hnl, hnl0, hnl1, hnlop, hnlar, _⟩ := hv.node_get ne.a0.toNat (by omega)
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hlhsEq := rd32Bv64_u32_of_off (nodeOff + concl * 16) (by bv_omega) hne0
      have hrhsEq := rd32Bv64_u32_of_off (nodeOff + concl * 16 + 4) (by bv_omega) hne1
      generalize hgl : rd32Bv64 probBytes (nodeOff + concl * 16).toNat = lhsBv
      generalize hgr : rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat = rhsBv
      rw [hgl] at hlhsEq; rw [hgr] at hrhsEq; clear hgl hgr
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hlop := rd32Bv64_u16_of_off (nodeOff + lhsBv * 16 + 8) (by bv_omega) hnlop
      have hlar := rd32Bv64_hi16_u16_of_off (nodeOff + lhsBv * 16 + 8) (by bv_omega) hnlar
      generalize hglw : rd32Bv64 probBytes (nodeOff + lhsBv * 16 + 8).toNat = lw2Bv
      rw [hglw] at hlop hlar; clear hglw
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have hoL : nl.op = NodeOp.symApp.toUInt16 :=
        u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
      have haL : nl.ar = .symApp := arityCode_eq_symApp_of_shr16 hlar (by assumption)
      obtain ⟨_, hpbl⟩ := pool_bound_of_typed_symApp htyp (by omega) hnl haL
    fcall hRd32
    ftactic =>
      have hllEq := rd32Bv64_u32_of_off (nodeOff + lhsBv * 16 + 4) (by bv_omega) hnl1
      generalize hgln : rd32Bv64 probBytes (nodeOff + lhsBv * 16 + 4).toNat = llenBv
      rw [hgln] at hllEq; clear hgln
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      have hl2 : nl.a1.toNat = 2 := by bv_omega
      have hselP := hv.pool_get nl.a0.toNat (by omega)
      have happP := hv.pool_get (nl.a0.toNat + 1) (by omega)
      have happLt := Nat.lt_trans (symApp_child_lt hwf (by omega) hnl haL hpbl (k := 1)
        (by omega) (by omega) happP) (by omega)
    fcall hRd32
    ftactic =>
      have hlpoE := rd32Bv64_u32_of_off (nodeOff + lhsBv * 16) (by bv_omega) hnl0
      generalize hlp : rd32Bv64 probBytes (nodeOff + lhsBv * 16).toNat = lpoBv
      rw [hlp] at hlpoE; clear hlp
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hselEq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + lpoBv * 4)
        (prob.hdr.layout.poolOff + 4 * nl.a0.toNat) (by bv_omega)
      have happEq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (lpoBv + 1) * 4)
        (prob.hdr.layout.poolOff + 4 * (nl.a0.toNat + 1)) (by bv_omega)
      generalize hgs : rd32Bv64 probBytes (poolOff + lpoBv * 4).toNat = selBv
      generalize hga : rd32Bv64 probBytes (poolOff + (lpoBv + 1) * 4).toNat = appBv
      rw [hgs] at hselEq; rw [hga] at happEq; clear hgs hga
      obtain ⟨na, hna, hna0, hna1, hnaop, hnaar, hnas⟩ := hv.node_get appBv.toNat (by omega)
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have haop := rd32Bv64_u16_of_off (nodeOff + appBv * 16 + 8) (by bv_omega) hnaop
      have haar := rd32Bv64_hi16_u16_of_off (nodeOff + appBv * 16 + 8) (by bv_omega) hnaar
      generalize hgaw : rd32Bv64 probBytes (nodeOff + appBv * 16 + 8).toNat = aw2Bv
      rw [hgaw] at haop haar; clear hgaw
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have hoA : na.op = NodeOp.symApp.toUInt16 :=
        u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
      have haA : na.ar = .symApp := arityCode_eq_symApp_of_shr16 haar (by assumption)
      obtain ⟨_, hpba⟩ := pool_bound_of_typed_symApp htyp (by omega) hna haA
      have hsidLt := node_sortId_lt htyp (by omega) hna
      obtain ⟨sr, hsr, hsk, _⟩ := hv.sort_get na.sortId.toNat hsidLt
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hapoE := rd32Bv64_u32_of_off (nodeOff + appBv * 16) (by bv_omega) hna0
      have halenE := rd32Bv64_u32_of_off (nodeOff + appBv * 16 + 4) (by bv_omega) hna1
      generalize gap : rd32Bv64 probBytes (nodeOff + appBv * 16).toNat = apoBv
      generalize gal : rd32Bv64 probBytes (nodeOff + appBv * 16 + 4).toNat = alenBv
      rw [gap] at hapoE; rw [gal] at halenE; clear gap gal
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      have haGe2 : 2 ≤ na.a1.toNat := by bv_omega
      have hctorP := hv.pool_get na.a0.toNat (by omega)
    fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hcsEq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + apoBv * 4)
        (prob.hdr.layout.poolOff + 4 * na.a0.toNat) (by bv_omega)
      have hsidEq := rd32Bv64_u32_of_off (nodeOff + appBv * 16 + 12) (by bv_omega) hnas
      generalize gcs : rd32Bv64 probBytes (poolOff + apoBv * 4).toNat = csymBv
      generalize gsi : rd32Bv64 probBytes (nodeOff + appBv * 16 + 12).toNat = sidBv
      rw [gcs] at hcsEq; rw [gsi] at hsidEq; clear gcs gsi
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have hskEq := rd32Bv64_u32_of_off (sortOff + sidBv * 16 + 4) (by bv_omega) hsk
      generalize gsk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = skBv
      rw [gsk] at hskEq; clear gsk
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      have hdtK : sr.kind = .dt := (sortKind_of_toNat hskEq.symm).2.2.2.2 (by bv_omega)
    fcall hFindCtor; rename_i selPos hspOk; fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      obtain ⟨dw, hdw, cw, hcw, hds, hcsM, hsp1, hspB, hnsR, hselR⟩ := hspOk (by assumption)
      have hnsD := hv.dt_get (selPos.toNat - 1) (by omega)
      rw [hnsR, Option.some.injEq] at hnsD
      have hcpC : prob.pool[na.a0.toNat]? = some cw.ctorSym := by
        rw [hctorP]; congr 1; exact u32_eq_of_toNat (by omega)
    fcall hRd32
    ftactic =>
      have hndtLt : prob.dtRaw.size < 2 ^ 32 := by
        rw [← hv.nDt_eq]; exact (rd32Bs probBytes 36).toNat_lt
      have hnsE :
          (rd32Bv64 probBytes (dtOff + (selPos - 1) * 4).toNat).toNat = cw.selSyms.size := by
        have h1 := rd32Bv64_u32_of_off (dtOff + (selPos - 1) * 4) (by bv_omega) hnsD
        rw [h1, u32_ofNat_toNat (by omega)]
      generalize gns : rd32Bv64 probBytes (dtOff + (selPos - 1) * 4).toNat = nsBv
      rw [gns] at hnsE; clear gns
      refine wp_loop_inv (ts := [i64]) (fun (j, ()) ml => ml = mem ∧ j.toNat ≤ cw.selSyms.size)
        (fun (j, ()) _ => cw.selSyms.size - j.toNat) ?_ ?_
    · ftactic => rintro J hJ
      fsteps
      tactic => exact ⟨rfl, Nat.zero_le _⟩
    · ftactic =>
        rintro J ⟨j, ⟨⟩⟩ ml hi ih
        rcases hi with ⟨rfl, hjLe⟩
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · ftactic =>
          have hjN : j.toNat < cw.selSyms.size := by bv_omega
          have hjA : j.toNat + 1 < na.a1.toNat := by bv_omega
          have hdtJ := hv.dt_get (selPos.toNat + j.toNat) (by omega)
          have hplJ := hv.pool_get (na.a0.toNat + 1 + j.toNat) (by omega)
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        · ftactic => rintro Jstep _
          fsteps_nogrp
          tactic => bv_omega
          tactic => exact ⟨rfl, by bv_omega⟩
        · ftactic => rintro _ _
          fsteps_nogrp; fcall hRd32
          ftactic =>
            have hm1R := rd32Bv64_eq_rd32Bs_of_off probBytes (dtOff + (selPos + j) * 4)
              (prob.hdr.layout.dtOff + 4 * (selPos.toNat + j.toNat)) (by bv_omega)
            generalize gm1 : rd32Bv64 probBytes (dtOff + (selPos + j) * 4).toNat = m1Bv
            rw [gm1] at hm1R; clear gm1
          fsteps_nogrp
          · fcall hRd32
            ftactic =>
              have hm2R := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (apoBv + 1 + j) * 4)
                (prob.hdr.layout.poolOff + 4 * (na.a0.toNat + 1 + j.toNat)) (by bv_omega)
              generalize gm2 : rd32Bv64 probBytes (poolOff + (apoBv + 1 + j) * 4).toNat = m2Bv
              rw [gm2] at hm2R; clear gm2
            fsteps_nogrp
            · tactic =>
                exact hQ 1#64 (Or.inr rfl) fun _ => dtSel_finish hwf htyp hconcl hnnLt
                  (selPos := selPos) hne hoE haE hnl hoL haL hl2 hselP happP (by rwa [← happEq])
                  hoA haA haGe2 hcpC hsr hdtK hdw hds hsidEq hcw hjN hjA (hselR j.toNat hjN)
                  hdtJ hplJ hselEq hrhsEq hm1R hm2R (by assumption) (by assumption)
            · tactic => exact trivial
          · tactic => exact trivial
      all_goals tactic => exact hret0

private theorem sc_check_dt_core_test (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hTermCtor : Γ.Has "sc_dt_term_ctor" scDtTermCtorSpec)
    (hFindPair : Γ.Has "sc_dt_find_pair" scDtFindPairSpec)
    {probPtr nodeOff poolOff dtOff opc concl : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hdt : dtOff.toNat = prob.hdr.layout.dtOff)
    (hconcl : concl.toNat < prob.nodes.size)
    (hopc : opc.toNat = 0x00D4)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        DtModelAxioms (probToSig prob) (probToDtDecls prob) M →
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) → Q (rc, ()) mem) :
    Func.wp Γ sc_check_dt_core_body (probPtr, nodeOff, poolOff, dtOff, opc, concl, ()) mem Q X := by
  unfold Func.wp sc_check_dt_core_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound; have hnnLt := hv.nNodes_lt
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hndtEq := rd32Bv64_eq_of_off (36 : BitVec 64) rfl hv.nDt_eq
      have hsoEq := probSecOff_bv64_toNat hph (0 : BitVec 64) (by simp [probSecOff]; omega)
      generalize hgnd : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
      generalize hgso : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (0 : BitVec 64).toNat) = sortOff
      rw [hgnd] at hndtEq; rw [hgso] at hsoEq; clear hgnd hgso
      change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
      sym =>
        fsteps_nogrp
        · fcall hUnwrap; rename_i inner hinnerOk
          ftactic =>
            refine wp_join_grp_mem (DtTestIsNegF prob concl inner)
              (fun (isNeg, ()) hisN => ?_) (fun _ _ => ?_)
            · refine wp_join_grp_mem (DtTestTidF prob concl isNeg)
                (fun (testTid, ()) htid => ?_) (fun _ _ => ?_)
              · rcases htid with ⟨htidLt, htidCase⟩
                obtain ⟨nt, hnt, hnt0, hnt1, hntop, hntar, _⟩ := hv.node_get testTid.toNat htidLt
                sym =>
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have htop :=
                      rd32Bv64_u16_of_off (nodeOff + testTid * 16 + 8) (by bv_omega) hntop
                    have htar :=
                      rd32Bv64_hi16_u16_of_off (nodeOff + testTid * 16 + 8) (by bv_omega) hntar
                    generalize hgw : rd32Bv64 probBytes (nodeOff + testTid * 16 + 8).toNat = tw2Bv
                    rw [hgw] at htop htar; clear hgw
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hret0
                      · tactic => exact hret0
                      · ftactic =>
                          have hoT : nt.op = NodeOp.dtTester.toUInt16 :=
                            u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                          have haT : nt.ar = .inline1 :=
                            arityCode_eq_inline1_of_shr16 htar (by assumption)
                          have hargLt := Nat.lt_trans (inline1_child_lt hwf htidLt hnt haT) htidLt
                          obtain ⟨na, hna, _, _, _, _, hnas⟩ := hv.node_get nt.a0.toNat hargLt
                          have hsidLt := node_sortId_lt htyp hargLt hna
                          obtain ⟨sr, hsr, hsk, _⟩ := hv.sort_get na.sortId.toNat hsidLt
                          sym =>
                            fcall hRd32; fsteps_nogrp; fcall hRd32
                            ftactic =>
                              have hargEq := rd32Bv64_u32_of_off
                                (nodeOff + testTid * 16) (by bv_omega) hnt0
                              have hwcEq := rd32Bv64_u32_of_off
                                (nodeOff + testTid * 16 + 4) (by bv_omega) hnt1
                              generalize hga : rd32Bv64 probBytes
                                (nodeOff + testTid * 16).toNat = argBv
                              generalize hgw2 : rd32Bv64 probBytes
                                (nodeOff + testTid * 16 + 4).toNat = wantBv
                              rw [hga] at hargEq; rw [hgw2] at hwcEq; clear hga hgw2
                              sym =>
                                fsteps_nogrp; fcall hRd32
                                ftactic =>
                                  have hsidEq := rd32Bv64_u32_of_off
                                    (nodeOff + argBv * 16 + 12) (by bv_omega) hnas
                                  generalize hgs : rd32Bv64 probBytes
                                    (nodeOff + argBv * 16 + 12).toNat = sidBv
                                  rw [hgs] at hsidEq; clear hgs
                                  sym =>
                                    fsteps_nogrp; fcall hRd32
                                    ftactic =>
                                      have hskEq := rd32Bv64_u32_of_off
                                        (sortOff + sidBv * 16 + 4) (by bv_omega) hsk
                                      generalize hgsk : rd32Bv64 probBytes
                                        (sortOff + sidBv * 16 + 4).toNat = skBv
                                      rw [hgsk] at hskEq; clear hgsk
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => exact hret0
                                        · ftactic =>
                                            have hdtK : sr.kind = .dt :=
                                              (sortKind_of_toNat hskEq.symm).2.2.2.2 (by bv_omega)
                                            sym =>
                                              fcall hTermCtor; rename_i gotC hgotOk; fsteps_nogrp
                                              · tactic => exact hret0
                                              · ftactic =>
                                                  obtain ⟨na', hna', htm⟩ := hgotOk (by assumption)
                                                  rw [hargEq, hna, Option.some.injEq] at hna'
                                                  subst na'
                                                  refine wp_ret_val_grp fun _ _ => ?_
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic =>
                                                        refine hQ 1#64 (Or.inr rfl)
                                                          fun _ M ρ hdtAx => ?_
                                                        have hcid : (UInt32.ofNat
                                                            concl.toNat).toNat = concl.toNat :=
                                                          u32_ofNat_toNat (by omega)
                                                        have h0 : isNeg = 0#64 := by assumption
                                                        rcases htidCase with ⟨h1, _⟩ | ⟨_, htc⟩
                                                        · rw [h0] at h1; cases h1
                                                        · subst htc
                                                          have hwg : wantBv = gotC := by assumption
                                                          exact dtCollapseTest_of_check hwf htyp M ρ
                                                            hdtAx (testTid := UInt32.ofNat
                                                              testTid.toNat) (by rwa [hcid]) hoT haT
                                                            rfl hna hsr hdtK
                                                            (ctor_term_of_spec htm rfl)
                                                            (Or.inl ⟨rfl, by rw [← hwcEq, hwg]⟩)
                                                    · tactic => exact hret0
                                              · tactic => exact hret0
                                              · fcall hFindPair; rename_i rcP hrcP01 hrcPOk
                                                fsteps_nogrp
                                                tactic =>
                                                  refine hQ rcP hrcP01 fun h1 M ρ hdtAx => ?_
                                                  obtain ⟨na', hna', htm⟩ := hgotOk (by assumption)
                                                  rw [hargEq, hna, Option.some.injEq] at hna'
                                                  subst na'
                                                  obtain ⟨dw, hdw, dc1, hdc1, dc2, hdc2, hds, hc1E,
                                                    hc2E⟩ := hrcPOk h1
                                                  have hcid : (UInt32.ofNat concl.toNat).toNat =
                                                      concl.toNat := u32_ofNat_toNat (by omega)
                                                  rcases htidCase with
                                                    ⟨_, nc, hnc, hoN, haN, hta⟩ | ⟨h0, _⟩
                                                  · have hdiff : nt.a1.toNat ≠ gotC.toNat := by
                                                      intro heq; apply (by assumption : wantBv ≠
                                                        gotC)
                                                      exact BitVec.eq_of_toNat_eq
                                                        (by rw [hwcEq, heq])
                                                    exact dtCollapseTest_of_check hwf htyp M ρ hdtAx
                                                      (testTid := nc.a0) (by rwa [← hta]) hoT haT
                                                      rfl hna hsr hdtK (ctor_term_of_spec htm rfl)
                                                      (Or.inr ⟨nc, dw, dc1, dc2, by rwa [hcid], hoN,
                                                        haN, rfl, hdw,
                                                        u32_eq_of_toNat (by rw [hds, hsidEq]),
                                                        hdc1, hdc2,
                                                        u32_eq_of_toNat (by rw [hc1E, hwcEq]),
                                                        hc2E, hdiff⟩)
                                                  · exact absurd h0 (by assumption)
              · sym =>
                  fsteps_nogrp
                  · tactic =>
                      rcases hisN with ⟨h1, nc, hnc, hoN, haN, he, hlt⟩ | h0
                      · exact ⟨by dsimp only; omega, Or.inl ⟨h1, nc, hnc, hoN, haN, he⟩⟩
                      · exact absurd h0 (by bv_omega)
                  · tactic =>
                      rcases hisN with ⟨h1, _⟩ | h0
                      · exact absurd h1 (by bv_omega)
                      · exact ⟨hconcl, Or.inr ⟨h0, rfl⟩⟩
            · sym =>
                fsteps_nogrp
                · tactic => exact Or.inl ⟨rfl, hinnerOk (by assumption)⟩
                · tactic => exact Or.inr rfl

private theorem sc_check_dt_core_other (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    {probPtr nodeOff poolOff dtOff opc concl : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hne2 : opc.toNat ≠ 0x00D2) (hne1 : opc.toNat ≠ 0x00D1)
    (hne3 : opc.toNat ≠ 0x00D3) (hne4 : opc.toNat ≠ 0x00D4)
    (hret0 : Q (0#64, ()) mem) :
    Func.wp Γ sc_check_dt_core_body (probPtr, nodeOff, poolOff, dtOff, opc, concl, ()) mem Q X := by
  unfold Func.wp sc_check_dt_core_body
  have hv := ProbWireView.of_decode hprob
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hProbSec; fsteps_nogrp

/-- `sc_check_dt_core` satisfies `scCheckDtCoreSpec`. -/
theorem sc_check_dt_core_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hTermCtor : Γ.Has "sc_dt_term_ctor" scDtTermCtorSpec)
    (hFindCtor : Γ.Has "sc_dt_find_ctor" scDtFindCtorSpec)
    (hFindPair : Γ.Has "sc_dt_find_pair" scDtFindPairSpec) :
    ∀ xs m Q X, scCheckDtCoreSpec xs m Q X →
      Func.wp Γ sc_check_dt_core_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, dtOff, opc, concl, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnode, hpool, hdt, hconcl, hQ⟩
  by_cases h2 : opc.toNat = 0x00D2
  · exact sc_check_dt_core_clash Γ hRd32 hProbSec hUnwrap hTermCtor hFindPair hm hprob hwf htyp
      hnode hpool hdt hconcl h2 hQ
  · by_cases h1 : opc.toNat = 0x00D1
    · exact sc_check_dt_core_inj Γ hRd32 hProbSec hUnwrap hFindCtor hm hprob hwf htyp hnode hpool
        hdt hconcl h1 hQ
    · by_cases h3 : opc.toNat = 0x00D3
      · exact sc_check_dt_core_sel Γ hRd32 hProbSec hFindCtor hm hprob hwf htyp hnode hpool hdt
          hconcl h3 hQ
      · by_cases h4 : opc.toNat = 0x00D4
        · exact sc_check_dt_core_test Γ hRd32 hProbSec hUnwrap hTermCtor hFindPair hm hprob hwf
            htyp hnode hpool hdt hconcl h4 hQ
        · exact sc_check_dt_core_other Γ hRd32 hProbSec hm hprob h2 h1 h3 h4
            (hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide)))

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
