/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Helpers: `sc_check_tseitin` Fast Path & Shared Lemmas (`HelpersRules2c`)

Shared pure Tseitin conclusion bridges and the four fast-path (`opc = 0x0040 ∧ nArg = 2`)
case lemmas for `sc_check_tseitin`, split cleanly by `(concl.ar =
  .inline2?) × (arg0.ar = .inline2?)`
so every declaration stays well below `<= 200` lines and `< 120k` heartbeats (`0` bumps, `<= std3`).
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

@[expose] public section

def AndPosChF (cIdxBv : BitVec 64) (an : NodeRec) (res : Tup Val [i64]) : Prop :=
  (cIdxBv.toNat = 0 ∧ res.1.toNat = an.a0.toNat) ∨
  (cIdxBv.toNat ≠ 0 ∧ res.1.toNat = an.a1.toNat)

end

public section

theorem pooled_pair_r2b {prob : SundanceProb} {probBytes : List UInt8}
    (hpv : ProbWireView probBytes prob) (hwf : ProbDagWf prob)
    {cid : TermId} {cn : NodeRec} (hid : cid.toNat < prob.nodes.size)
    (hcn : prob.nodes[cid.toNat]? = some cn) (hcoO : cn.op = NodeOp.or.toUInt16)
    (hcaP : cn.ar = .pooled) (hcpb : cn.a0.toNat + cn.a1.toNat ≤ prob.pool.size)
    (hlen2 : cn.a1.toNat = 2) :
    prob.pool[cn.a0.toNat]? = some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * cn.a0.toNat)) ∧
    prob.pool[cn.a0.toNat + 1]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 1))) ∧
    (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * cn.a0.toNat)).toNat < cid.toNat ∧
    (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 1))).toNat < cid.toNat := by
  have hp0 := hpv.pool_get cn.a0.toNat (by omega)
  have hp1 := hpv.pool_get (cn.a0.toNat + 1) (by omega)
  have hnf : cn.op ≠ NodeOp.forallOp.toUInt16 := by rw [hcoO]; decide
  have hne : cn.op ≠ NodeOp.existsOp.toUInt16 := by rw [hcoO]; decide
  exact ⟨hp0, hp1,
    pooled_child_lt hwf hid hcn hcaP hnf hne hcpb (k := 0) (by omega) (by simpa using hp0),
    pooled_child_lt hwf hid hcn hcaP hnf hne hcpb (k := 1) (by omega) hp1⟩

theorem pooled_triple_r2b {prob : SundanceProb} {probBytes : List UInt8}
    (hpv : ProbWireView probBytes prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {cid : TermId} {cn : NodeRec} (hid : cid.toNat < prob.nodes.size)
    (hcn : prob.nodes[cid.toNat]? = some cn) (hcoO : cn.op = NodeOp.or.toUInt16)
    (hcaP : cn.ar = .pooled) (hcpb : cn.a0.toNat + cn.a1.toNat ≤ prob.pool.size)
    (hlen3 : cn.a1.toNat = 3) :
    prob.pool[cn.a0.toNat]? = some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * cn.a0.toNat)) ∧
    prob.pool[cn.a0.toNat + 1]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 1))) ∧
    prob.pool[cn.a0.toNat + 2]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 2))) ∧
    (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * cn.a0.toNat)).toNat < cid.toNat ∧
    (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 1))).toNat < cid.toNat ∧
    (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (cn.a0.toNat + 2))).toNat < cid.toNat ∧
    (∃ sn, prob.nodes[(rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * cn.a0.toNat)).toNat]? =
      some sn ∧ ∃ ssr, prob.sorts[sn.sortId.toNat]? = some ssr ∧ ssr.kind = .bool) := by
  have hp0 := hpv.pool_get cn.a0.toNat (by omega)
  have hp1 := hpv.pool_get (cn.a0.toNat + 1) (by omega)
  have hp2 := hpv.pool_get (cn.a0.toNat + 2) (by omega)
  have hnf : cn.op ≠ NodeOp.forallOp.toUInt16 := by rw [hcoO]; decide
  have hne : cn.op ≠ NodeOp.existsOp.toUInt16 := by rw [hcoO]; decide
  obtain ⟨sn, ssr, hsn, hssr, hsb⟩ := prob_child_bool_of_or_pooled htyp hcn hcoO hcaP
    (k := 0) (by omega) (by simpa using hp0)
  exact ⟨hp0, hp1, hp2,
    pooled_child_lt hwf hid hcn hcaP hnf hne hcpb (k := 0) (by omega) (by simpa using hp0),
    pooled_child_lt hwf hid hcn hcaP hnf hne hcpb (k := 1) (by omega) hp1,
    pooled_child_lt hwf hid hcn hcaP hnf hne hcpb (k := 2) (by omega) hp2,
    ⟨sn, hsn, ssr, hssr, hsb⟩⟩

theorem concl_2lit_in2 {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep} {cn : NodeRec}
    {l0Bv l1Bv : BitVec 64} {op : StepOp}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hcn : prob.nodes[step.hdr.concl.toNat]? = some cn)
    (hcoO : cn.op = NodeOp.or.toUInt16) (hca2 : cn.ar = .inline2)
    (hl0 : l0Bv.toNat = cn.a0.toNat) (hl1 : l1Bv.toNat = cn.a1.toNat)
    (hl0Lt : l0Bv.toNat < 2 ^ 32) (hl1Lt : l1Bv.toNat < 2 ^ 32)
    (hts : isTseitinStepOp op = true)
    (hev : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      ∃ ps p q r, TseitinRuleProp op ps p q r →
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0Bv.toNat) ∨
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l1Bv.toNat)) :
    StepConclSound prob cert factTerms stepIdx := by
  have hcLt : step.hdr.concl.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge step.hdr.concl.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hcn; cases hcn
  apply stepConclSound_of_probDag hwf htyp hstep hcLt
  intro M _ _
  rw [evalBoolNode_or_inline2_iff hwf htyp M _ hcn hcoO hca2]
  obtain ⟨ps, p, q, r, himp⟩ := hev M (defaultVarEnv M)
  have h1 := himp (tseitin_rule_prop_valid op hts ps p q r)
  have ha0 : UInt32.ofNat l0Bv.toNat = cn.a0 := u32_eq_of_toNat (by rw [u32_ofNat_toNat hl0Lt, hl0])
  have ha1 : UInt32.ofNat l1Bv.toNat = cn.a1 := u32_eq_of_toNat (by rw [u32_ofNat_toNat hl1Lt, hl1])
  rwa [ha0, ha1] at h1

theorem concl_3lit_in2 {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep} {cn rn : NodeRec}
    {l0Bv r0Bv r1Bv : BitVec 64} {op : StepOp}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hcn : prob.nodes[step.hdr.concl.toNat]? = some cn)
    (hcoO : cn.op = NodeOp.or.toUInt16) (hca2 : cn.ar = .inline2)
    (hrn : prob.nodes[cn.a1.toNat]? = some rn)
    (hroO : rn.op = NodeOp.or.toUInt16) (hra2 : rn.ar = .inline2)
    (hl0 : l0Bv.toNat = cn.a0.toNat) (hr0 : r0Bv.toNat = rn.a0.toNat)
    (hr1 : r1Bv.toNat = rn.a1.toNat)
    (hl0Lt : l0Bv.toNat < 2 ^ 32) (hr0Lt : r0Bv.toNat < 2 ^ 32) (hr1Lt : r1Bv.toNat < 2 ^ 32)
    (hts : isTseitinStepOp op = true)
    (hev : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      ∃ ps p q r, TseitinRuleProp op ps p q r →
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0Bv.toNat) ∨
        evalBoolNode (probToDag prob) M ρ
          (UInt32.ofNat ((r0Bv ||| (r1Bv <<< (32 : BitVec 64))).toNat % 2 ^ 32)) ∨
        evalBoolNode (probToDag prob) M ρ
          (UInt32.ofNat ((r0Bv ||| (r1Bv <<< (32 : BitVec 64))).toNat / 2 ^ 32))) :
    StepConclSound prob cert factTerms stepIdx := by
  have hcLt : step.hdr.concl.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge step.hdr.concl.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hcn; cases hcn
  apply stepConclSound_of_probDag hwf htyp hstep hcLt
  intro M _ _
  rw [evalBoolNode_or_inline2_iff hwf htyp M _ hcn hcoO hca2,
      evalBoolNode_or_inline2_iff hwf htyp M _ hrn hroO hra2]
  obtain ⟨ps, p, q, r, himp⟩ := hev M (defaultVarEnv M)
  have h1 := himp (tseitin_rule_prop_valid op hts ps p q r)
  have hpk := bv64_pack32_toNat hr0Lt hr1Lt
  have ha0 : UInt32.ofNat l0Bv.toNat = cn.a0 := u32_eq_of_toNat (by rw [u32_ofNat_toNat hl0Lt, hl0])
  have ha1 : UInt32.ofNat ((r0Bv ||| (r1Bv <<< (32 : BitVec 64))).toNat % 2 ^ 32) = rn.a0 :=
    u32_eq_of_toNat (by rw [hpk.1, u32_ofNat_toNat hr0Lt, hr0])
  have ha2 : UInt32.ofNat ((r0Bv ||| (r1Bv <<< (32 : BitVec 64))).toNat / 2 ^ 32) = rn.a1 :=
    u32_eq_of_toNat (by rw [hpk.2, u32_ofNat_toNat hr1Lt, hr1])
  rwa [ha0, ha1, ha2] at h1

theorem concl_2lit_pool {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep} {cn : NodeRec}
    {p0 p1 : TermId} {l0Bv l1Bv : BitVec 64} {op : StepOp}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hcn : prob.nodes[step.hdr.concl.toNat]? = some cn)
    (hcoO : cn.op = NodeOp.or.toUInt16) (hcaP : cn.ar = .pooled) (hlen : cn.a1.toNat = 2)
    (hp0 : prob.pool[cn.a0.toNat]? = some p0) (hp1 : prob.pool[cn.a0.toNat + 1]? = some p1)
    (hl0 : l0Bv.toNat = p0.toNat) (hl1 : l1Bv.toNat = p1.toNat)
    (hts : isTseitinStepOp op = true)
    (hev : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      ∃ ps p q r, TseitinRuleProp op ps p q r →
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0Bv.toNat) ∨
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l1Bv.toNat)) :
    StepConclSound prob cert factTerms stepIdx := by
  have hcLt : step.hdr.concl.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge step.hdr.concl.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hcn; cases hcn
  apply stepConclSound_of_probDag hwf htyp hstep hcLt
  intro M _ _
  rw [evalBoolNode_or_pooled_iff hwf htyp M _ hcn hcoO hcaP]
  obtain ⟨ps, p, q, r, himp⟩ := hev M (defaultVarEnv M)
  have hlt0 : l0Bv.toNat < 2 ^ 32 := by rw [hl0]; exact UInt32.toNat_lt_size _
  have hlt1 : l1Bv.toNat < 2 ^ 32 := by rw [hl1]; exact UInt32.toNat_lt_size _
  have ha0 : UInt32.ofNat l0Bv.toNat = p0 := u32_eq_of_toNat (by rw [u32_ofNat_toNat hlt0, hl0])
  have ha1 : UInt32.ofNat l1Bv.toNat = p1 := u32_eq_of_toNat (by rw [u32_ofNat_toNat hlt1, hl1])
  rcases himp (tseitin_rule_prop_valid op hts ps p q r) with hA | hB
  · exact ⟨0, by omega, p0, by simpa using hp0, by rwa [ha0] at hA⟩
  · exact ⟨1, by omega, p1, hp1, by rwa [ha1] at hB⟩

theorem concl_3lit_pool {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep} {cn : NodeRec}
    {p0 p1 p2 : TermId} {l0Bv l1Bv l2Bv : BitVec 64} {op : StepOp}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hcn : prob.nodes[step.hdr.concl.toNat]? = some cn)
    (hcoO : cn.op = NodeOp.or.toUInt16) (hcaP : cn.ar = .pooled) (hlen : cn.a1.toNat = 3)
    (hp0 : prob.pool[cn.a0.toNat]? = some p0) (hp1 : prob.pool[cn.a0.toNat + 1]? = some p1)
    (hp2 : prob.pool[cn.a0.toNat + 2]? = some p2)
    (hl0 : l0Bv.toNat = p0.toNat) (hl1 : l1Bv.toNat = p1.toNat) (hl2 : l2Bv.toNat = p2.toNat)
    (hts : isTseitinStepOp op = true)
    (hev : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      ∃ ps p q r, TseitinRuleProp op ps p q r →
        evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0Bv.toNat) ∨
        evalBoolNode (probToDag prob) M ρ
          (UInt32.ofNat ((l1Bv ||| (l2Bv <<< (32 : BitVec 64))).toNat % 2 ^ 32)) ∨
        evalBoolNode (probToDag prob) M ρ
          (UInt32.ofNat ((l1Bv ||| (l2Bv <<< (32 : BitVec 64))).toNat / 2 ^ 32))) :
    StepConclSound prob cert factTerms stepIdx := by
  have hcLt : step.hdr.concl.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge step.hdr.concl.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hcn; cases hcn
  apply stepConclSound_of_probDag hwf htyp hstep hcLt
  intro M _ _
  rw [evalBoolNode_or_pooled_iff hwf htyp M _ hcn hcoO hcaP]
  obtain ⟨ps, p, q, r, himp⟩ := hev M (defaultVarEnv M)
  have hlt0 : l0Bv.toNat < 2 ^ 32 := by rw [hl0]; exact UInt32.toNat_lt_size _
  have hlt1 : l1Bv.toNat < 2 ^ 32 := by rw [hl1]; exact UInt32.toNat_lt_size _
  have hlt2 : l2Bv.toNat < 2 ^ 32 := by rw [hl2]; exact UInt32.toNat_lt_size _
  have hpk := bv64_pack32_toNat hlt1 hlt2
  have ha0 : UInt32.ofNat l0Bv.toNat = p0 := u32_eq_of_toNat (by rw [u32_ofNat_toNat hlt0, hl0])
  have ha1 : UInt32.ofNat ((l1Bv ||| (l2Bv <<< (32 : BitVec 64))).toNat % 2 ^ 32) = p1 :=
    u32_eq_of_toNat (by rw [hpk.1, u32_ofNat_toNat hlt1, hl1])
  have ha2 : UInt32.ofNat ((l1Bv ||| (l2Bv <<< (32 : BitVec 64))).toNat / 2 ^ 32) = p2 :=
    u32_eq_of_toNat (by rw [hpk.2, u32_ofNat_toNat hlt2, hl2])
  rcases himp (tseitin_rule_prop_valid op hts ps p q r) with hA | hB | hC
  · exact ⟨0, by omega, p0, by simpa using hp0, by rwa [ha0] at hA⟩
  · exact ⟨1, by omega, p1, hp1, by rwa [ha1] at hB⟩
  · exact ⟨2, by omega, p2, hp2, by rwa [ha2] at hC⟩

theorem concl_andPos_proj {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx fk : Nat} {step : DecodedStep} {an : NodeRec}
    {aTidBv : BitVec 64}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hfkLt : fk < stepIdx) (hfkNe : factTerms.getD fk 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hfkEq : (factTerms.getD fk 0xFFFFFFFF#32).toNat = aTidBv.toNat)
    (haLt : aTidBv.toNat < 2 ^ 32)
    (han : prob.nodes[aTidBv.toNat]? = some an) (hoA : an.op = NodeOp.and.toUInt16)
    (hch : (an.ar = .inline2 ∧ (an.a0 = step.hdr.concl ∨ an.a1 = step.hdr.concl)) ∨
      (an.ar = .pooled ∧ ∃ k < an.a1.toNat, prob.pool[an.a0.toNat + k]? = some step.hdr.concl)) :
    StepConclSound prob cert factTerms stepIdx := by
  have haLtSz : aTidBv.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge aTidBv.toNat prob.nodes.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at han; cases han
  have hcLt : step.hdr.concl.toNat < prob.nodes.size := by
    have hndWf := (hwf.1.2 aTidBv.toNat haLtSz an han).2.2
    rcases hch with ⟨ha2, hc0 | hc1⟩ | ⟨haP, k, hk, hpk⟩
    · have hm : an.a0.toNat ∈ dagNodeChildIds (probToDag prob) an := by
        simp [dagNodeChildIds, ha2]
      have := hndWf _ hm; rw [hc0] at this; omega
    · have hm : an.a1.toNat ∈ dagNodeChildIds (probToDag prob) an := by
        simp [dagNodeChildIds, ha2]
      have := hndWf _ hm; rw [hc1] at this; omega
    · have hm : step.hdr.concl.toNat ∈ dagNodeChildIds (probToDag prob) an := by
        have hpb := pool_bound_of_typed_pooled htyp haLtSz han haP
        unfold dagNodeChildIds; rw [haP]; simp only [probToDag, List.mem_map]
        refine ⟨step.hdr.concl, ?_, rfl⟩
        rw [Array.mem_toList_iff, Array.mem_iff_getElem]
        refine ⟨k, by simp only [Array.size_extract]; omega, ?_⟩
        rw [Array.getElem_extract]
        rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at hpk; exact hpk
      have := hndWf _ hm; omega
  apply stepConclSound_of_probDag hwf htyp hstep hcLt
  intro M _ hfs
  have hprov := hfs fk hfkLt hfkNe (by omega)
  have hAT : (UInt32.ofNat aTidBv.toNat).toNat = aTidBv.toNat := u32_ofNat_toNat haLt
  have hrawEq : UInt32.ofBitVec (factTerms.getD fk 0xFFFFFFFF#32) = UInt32.ofNat aTidBv.toNat :=
    u32_eq_of_toNat (by rw [hAT]; simpa using hfkEq)
  rw [hrawEq] at hprov
  exact tseitin_andPos_proj_sound hwf htyp M _ (by rwa [hAT]) hoA hprov hch

theorem concl_andPos_in2 {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx fk : Nat} {step : DecodedStep} {an : NodeRec}
    {aTidBv cIdxBv chBv conclBv : BitVec 64}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hfkLt : fk < stepIdx) (hfkNe : factTerms.getD fk 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hfkEq : (factTerms.getD fk 0xFFFFFFFF#32).toNat = aTidBv.toNat)
    (haLt : aTidBv.toNat < 2 ^ 32)
    (han : prob.nodes[aTidBv.toNat]? = some an) (hoA : an.op = NodeOp.and.toUInt16)
    (ha2 : an.ar = .inline2) (hconclEq : conclBv.toNat = step.hdr.concl.toNat)
    (hch : AndPosChF cIdxBv an (chBv, ())) (heq : chBv = conclBv) :
    StepConclSound prob cert factTerms stepIdx := by
  refine concl_andPos_proj hwf htyp hstep hfkLt hfkNe hfkEq haLt han hoA (Or.inl ⟨ha2, ?_⟩)
  rcases hch with ⟨_, hc0⟩ | ⟨_, hc1⟩
  · exact Or.inl (u32_eq_of_toNat (by rw [← hc0, heq, hconclEq]))
  · exact Or.inr (u32_eq_of_toNat (by rw [← hc1, heq, hconclEq]))

theorem concl_andPos_pool_bv {prob : SundanceProb} {cert : SundanceCert}
    {probBytes : List UInt8} {factTerms : List (BitVec 32)} {stepIdx fk : Nat}
    {step : DecodedStep} {an : NodeRec} {aTidBv cIdxBv chPBv conclBv : BitVec 64}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step)
    (hfkLt : fk < stepIdx) (hfkNe : factTerms.getD fk 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hfkEq : (factTerms.getD fk 0xFFFFFFFF#32).toNat = aTidBv.toNat)
    (haLt : aTidBv.toNat < 2 ^ 32)
    (han : prob.nodes[aTidBv.toNat]? = some an) (hoA : an.op = NodeOp.and.toUInt16)
    (haP : an.ar = .pooled) (hciLt : cIdxBv.toNat < an.a1.toNat)
    (hpci : prob.pool[an.a0.toNat + cIdxBv.toNat]? =
      some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (an.a0.toNat + cIdxBv.toNat))))
    (hconclEq : conclBv.toNat = step.hdr.concl.toNat)
    (hchEq : chPBv.toNat =
      (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (an.a0.toNat + cIdxBv.toNat))).toNat)
    (heq : chPBv = conclBv) :
    StepConclSound prob cert factTerms stepIdx := by
  have hval : rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * (an.a0.toNat + cIdxBv.toNat)) =
      step.hdr.concl := u32_eq_of_toNat (by rw [← hchEq, heq, hconclEq])
  rw [hval] at hpci
  exact concl_andPos_proj hwf htyp hstep hfkLt hfkNe hfkEq haLt han hoA
    (Or.inr ⟨haP, cIdxBv.toNat, hciLt, hpci⟩)

private theorem wp_tseitin_andpos_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hFact : Γ.Has "sc_is_fact_proven" scIsFactProvenSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms : List (BitVec 32)}
    {R' : Mem 64 → Prop} {mem : Mem 64}
    {stepIdx soffBv w0Bv conclBv npBv naBv nodeOff poolOff : BitVec 64}
    {step : DecodedStep} {stepOp : StepOp} {J : Cont []}
    (hpv : ProbWireView probBytes prob) (hcv : CertWireView certBytes cert)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hstepLt : stepIdx.toNat < cert.steps.size)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hstepOp : StepOp.ofUInt16? step.hdr.opc = some stepOp)
    (hstepTs : isTseitinStepOp stepOp = true)
    (hfast : step.hdr.opc.toNat = 0x0040 ∧ step.hdr.nArg.toNat = 2)
    (hwEnd : stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat +
      4 + step.hdr.nPrem.toNat + step.hdr.nArg.toNat ≤ cert.hdr.stepWords.toNat)
    (hsoffEq : soffBv.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat)
    (hconclEq : conclBv.toNat = step.hdr.concl.toNat)
    (hnpEq : npBv.toNat = step.hdr.nPrem.toNat)
    (hnaEq : naBv.toNat = step.hdr.nArg.toNat)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpoEq : poolOff.toNat = prob.hdr.layout.poolOff)
    (hmW : (cell64 st.workPtr st.probPtr ⋆ cell64 (st.workPtr + 16) st.certPtr ⋆
        cell64 (st.workPtr + 32) st.workPtr ⋆ cell64 (st.workPtr + 48) st.nProbNodes ⋆
        cell64 (st.workPtr + 80) st.factOff ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        R') mem)
    (hJ : J () mem)
    (hQ' : ∀ rc, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (∃ s op, cert.steps[stepIdx.toNat]? = some s ∧
        StepOp.ofUInt16? s.hdr.opc = some op ∧ isTseitinStepOp op = true) ∧
        StepConclSound prob cert factTerms stepIdx.toNat) → Q (rc, ()) mem) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var (w0Bv &&& 65535#64), Arg.imm 64, ()))
        fun ⟨c0, ⟨⟩⟩ =>
        .jnz (Arg.var c0)
      (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var naBv, Arg.imm 2, ())) fun ⟨c1, ⟨⟩⟩ =>
            .jnz (Arg.var c1)
              (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var npBv, ())) fun ⟨a0, ⟨⟩⟩ =>
                .let_ (Op.mk (.mul i64) (Arg.var a0, Arg.imm 4, ())) fun ⟨a1, ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.var soffBv, Arg.var a1, ())) fun ⟨a2, ⟨⟩⟩ =>
                    .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                      (Arg.var st.certPtr, Arg.var a2, ()) fun ⟨aTid, ⟨⟩⟩ =>
                      .let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var npBv, ())) fun ⟨b0, ⟨⟩⟩ =>
                        .let_ (Op.mk (.add i64) (Arg.var b0, Arg.imm 1, ())) fun ⟨b1, ⟨⟩⟩ =>
                          .let_ (Op.mk (.mul i64) (Arg.var b1, Arg.imm 4, ())) fun ⟨b2, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var soffBv, Arg.var b2, ())) fun ⟨b3, ⟨⟩⟩ =>
                              .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                (Arg.var st.certPtr, Arg.var b3, ()) fun ⟨cIdx, ⟨⟩⟩ =>
                                .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J ()) .nil)
                                  fun ⟨Js, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 48, ())) fun ⟨p48, ⟨⟩⟩ =>
                                    .load i64 (Arg.var p48) fun npn =>
                                      .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                                        (Arg.var aTid, Arg.var npn, ())) fun ⟨c2, ⟨⟩⟩ =>
                                        .jnz (Arg.var c2)
      (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 32, ())) fun ⟨p32, ⟨⟩⟩ =>
                                            .load i64 (Arg.var p32) fun wp0 =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 80, ())) fun ⟨p80, ⟨⟩⟩ =>
                                                .load i64 (Arg.var p80) fun foff =>
      .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.var foff, ())) fun ⟨fp, ⟨⟩⟩ =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "sc_is_fact_proven"
      (Arg.var fp, Arg.var stepIdx, Arg.var aTid, ()) fun ⟨rcF, ⟨⟩⟩ =>
                                                      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
      (Arg.var rcF, Arg.imm 1, ())) fun ⟨c3, ⟨⟩⟩ =>
                                                        .jnz (Arg.var c3)
      (.let_ (Op.mk (.mul i64) (Arg.var aTid, Arg.imm 16, ())) fun ⟨o1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var o1, ())) fun ⟨arec, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var arec, Arg.imm 8, ())) fun ⟨o8, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var o8, ()) fun ⟨aw2, ⟨⟩⟩ =>
                                                                  .group (sig := [[]])
      (fun _ => .cons (fun _ => .jump Js ()) .nil) fun ⟨Jop, ⟨⟩⟩ =>
      .let_ (Op.mk (.and i64) (Arg.var aw2, Arg.imm 65535, ())) fun ⟨aop, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
      (Arg.var aop, Arg.imm 9, ())) fun ⟨c4, ⟨⟩⟩ =>
                                                                        .jnz (Arg.var c4)
      (.let_ (Op.mk (.lshr i64) (Arg.var aw2, Arg.imm 16, ())) fun ⟨aar, ⟨⟩⟩ =>
                                                                            .group (sig := [[]])
      (fun _ => .cons (fun _ => .jump Jop ()) .nil) fun ⟨Jar, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
      (Arg.var aar, Arg.imm 2, ())) fun ⟨c5, ⟨⟩⟩ =>
                                                                                .jnz (Arg.var c5)
      (.group (sig := [[i64]])
      (fun _ => .cons (fun ⟨ch, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
      (Arg.var cIdx, Arg.imm 2, ())) fun ⟨c6, ⟨⟩⟩ =>
      .jnz (Arg.var c6)
      (.let_ (Op.mk (.cmp .eq i64 .bool (by decide))
      (Arg.var ch, Arg.var conclBv, ())) fun ⟨c7, ⟨⟩⟩ =>
      .jnz (Arg.var c7) (.ret (Arg.imm 1, ())) (.jump Jar ()))
      (.jump Jar ())) .nil)
                                                                                    fun ⟨Jch, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
      (Arg.var cIdx, Arg.imm 0, ())) fun ⟨c8, ⟨⟩⟩ =>
      .jnz (Arg.var c8)
      (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var arec, ()) fun ⟨v0, ⟨⟩⟩ =>
      .jump Jch (Arg.var v0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var arec, Arg.imm 4, ())) fun ⟨a4, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var a4, ()) fun ⟨v1, ⟨⟩⟩ =>
      .jump Jch (Arg.var v1, ())))
      (.group (sig := [[]])
      (fun _ => .cons (fun _ => .jump Jar ()) .nil) fun ⟨Jp, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
      (Arg.var aar, Arg.imm 3, ())) fun ⟨c9, ⟨⟩⟩ =>
      .jnz (Arg.var c9)
      (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var arec, ()) fun ⟨apo, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var arec, Arg.imm 4, ())) fun ⟨a4, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var a4, ()) fun ⟨alen, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
      (Arg.var cIdx, Arg.var alen, ())) fun ⟨c10, ⟨⟩⟩ =>
      .jnz (Arg.var c10)
      (.let_ (Op.mk (.add i64) (Arg.var apo, Arg.var cIdx, ())) fun ⟨p0, ⟨⟩⟩ =>
      .let_ (Op.mk (.mul i64) (Arg.var p0, Arg.imm 4, ())) fun ⟨p1, ⟨⟩⟩ =>
      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var p1, ())) fun ⟨p2, ⟨⟩⟩ =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var st.probPtr, Arg.var p2, ()) fun ⟨chP, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
      (Arg.var chP, Arg.var conclBv, ())) fun ⟨c11, ⟨⟩⟩ =>
      .jnz (Arg.var c11) (.ret (Arg.imm 1, ())) (.jump Jp ()))
      (.jump Jp ()))
      (.jump Jp ())))
                                                                          (.jump Jop ()))
                                                          (.jump Js ()))
                                          (.jump Js ()))
              (.jump J ()))
          (.jump J ())) mem := by
  have hplen60 := hpv.len_lt; have hclen60 := hcv.len_lt
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hstepB := hcv.step_bound
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
  have hna2 : step.hdr.nArg.toNat = 2 := hfast.2
  sym =>
    fsteps_nogrp
    · fcall hRd32; fsteps_nogrp; fcall hRd32
      ftactic =>
        generalize hgat : rd32Bv64 certBytes (soffBv + (4 + npBv) * 4).toNat = aTidBv
        generalize hgci : rd32Bv64 certBytes (soffBv + (4 + npBv + 1) * 4).toNat = cIdxBv
        clear hgat hgci
        refine wp_join_grp_mem (fun _ => True) ?_ ?_
      · ftactic => rintro _ _
        fsteps_nogrp
      · ftactic => rintro Js hJs; clear hJ
        fsteps_nogrp
        · ftactic =>
            have haTidLt : aTidBv.toNat < prob.nodes.size := by bv_omega
          fcall hFact; rename_i rcF _ hrcFOk; fsteps_nogrp
          · ftactic =>
              obtain ⟨_, fk, hfkLt, hfkNe, hfkEq⟩ := hrcFOk (by assumption)
              obtain ⟨an, han, hana0, hana1, hanop, hanar, _⟩ := hpv.node_get aTidBv.toNat haTidLt
            fcall hRd32
            ftactic =>
              have haop := rd32Bv64_u16_of_off (nodeOff + aTidBv * 16 + 8) (by bv_omega) hanop
              have haar := rd32Bv64_hi16_u16_of_off (nodeOff + aTidBv * 16 + 8) (by bv_omega) hanar
              generalize hgw : rd32Bv64 probBytes (nodeOff + aTidBv * 16 + 8).toNat = aw2Bv
              rw [hgw] at haop haar; clear hgw
              refine wp_join_grp_mem (fun _ => True) ?_ ?_
            · ftactic => rintro _ _
              fsteps_nogrp
              tactic => exact trivial
            · ftactic => rintro Jop hJop
              fsteps_nogrp
              · ftactic =>
                  have hoA : an.op = NodeOp.and.toUInt16 :=
                    u16_eq_of_toNat (by change an.op.toNat = 9; bv_omega)
                  refine wp_join_grp_mem (fun _ => True) ?_ ?_
                · ftactic => rintro _ _
                  fsteps_nogrp
                  tactic => exact trivial
                · ftactic => rintro Jar hJar
                  fsteps_nogrp
                  · ftactic =>
                      have ha2 : an.ar = .inline2 :=
                        arityCode_eq_inline2_of_shr16 haar (by assumption)
                      refine wp_join_grp_mem (AndPosChF cIdxBv an) ?_ ?_
                    · ftactic => rintro ⟨chBv, ⟨⟩⟩ hch
                      fsteps_nogrp
                      · tactic => exact Or.inr rfl
                      · tactic =>
                          exact fun _ =>
                            ⟨⟨step, stepOp, hstep0, hstepOp, hstepTs⟩,
                             concl_andPos_in2 hwf htyp hstep0 hfkLt hfkNe hfkEq
                               (by omega) han hoA ha2 hconclEq hch (by assumption)⟩
                      all_goals tactic => exact trivial
                    · ftactic => rintro _ _
                      fsteps_nogrp
                      · fcall hRd32; fsteps_nogrp
                        tactic =>
                          exact Or.inl ⟨by bv_omega,
                            rd32Bv64_u32_of_off (nodeOff + aTidBv * 16) (by bv_omega) hana0⟩
                      · fcall hRd32; fsteps_nogrp
                        tactic =>
                          exact Or.inr ⟨by bv_omega,
                            rd32Bv64_u32_of_off (nodeOff + aTidBv * 16 + 4) (by bv_omega) hana1⟩
                  · ftactic =>
                      refine wp_join_grp_mem (fun _ => True) ?_ ?_
                    · ftactic => rintro _ _
                      fsteps_nogrp
                      tactic => exact trivial
                    · ftactic => rintro Jp hJp
                      fsteps_nogrp
                      · ftactic =>
                          have haP : an.ar = .pooled :=
                            arityCode_eq_pooled_of_shr16 haar (by assumption)
                          have hapb := pool_bound_of_typed_pooled htyp haTidLt han haP
                        fcall hRd32; fsteps_nogrp; fcall hRd32
                        ftactic =>
                          have hapo :=
                            rd32Bv64_u32_of_off (nodeOff + aTidBv * 16) (by bv_omega) hana0
                          have halen :=
                            rd32Bv64_u32_of_off (nodeOff + aTidBv * 16 + 4) (by bv_omega) hana1
                          generalize hgp : rd32Bv64 probBytes (nodeOff + aTidBv * 16).toNat = apoBv
                          generalize hgl : rd32Bv64 probBytes (nodeOff + aTidBv * 16 + 4).toNat =
                            alenBv
                          rw [hgp] at hapo; rw [hgl] at halen; clear hgp hgl
                        fsteps_nogrp
                        · ftactic =>
                            have hciLt : cIdxBv.toNat < an.a1.toNat := by bv_omega
                            have hpci := hpv.pool_get (an.a0.toNat + cIdxBv.toNat) (by omega)
                          fcall hRd32
                          ftactic =>
                            have hchEq := rd32Bv64_eq_rd32Bs_of_off probBytes
                              (poolOff + (apoBv + cIdxBv) * 4)
                              (prob.hdr.layout.poolOff + 4 * (an.a0.toNat + cIdxBv.toNat))
                                (by bv_omega)
                            generalize hgc2 : rd32Bv64 probBytes (poolOff +
                              (apoBv + cIdxBv) * 4).toNat = chPBv
                            rw [hgc2] at hchEq; clear hgc2
                          fsteps_nogrp
                          · tactic => exact Or.inr rfl
                          · tactic =>
                              exact fun _ =>
                                ⟨⟨step, stepOp, hstep0, hstepOp, hstepTs⟩,
                                 concl_andPos_pool_bv hwf htyp hstep0 hfkLt hfkNe hfkEq
                                   (by omega) han hoA haP hciLt hpci hconclEq hchEq (by assumption)⟩
                          all_goals tactic => exact trivial
                        · tactic => exact trivial
                      · tactic => exact trivial
              · tactic => exact trivial
          · tactic => exact trivial
        · tactic => exact trivial
    all_goals tactic => exact hJ

theorem sc_check_tseitin_fast_in2_ain2 (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hFact : Γ.Has "sc_is_fact_proven" scIsFactProvenSpec)
    (h2Lit : Γ.Has "sc_check_tseitin_2lit" scCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "sc_check_tseitin_3lit" scCheckTseitin3LitSpec)
    {statePtr stepIdx : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {step : DecodedStep} {cn0 an0 : NodeRec}
    (hst : statePtr = st.workPtr) (hstepLt : stepIdx.toNat < cert.steps.size)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hfast : step.hdr.opc.toNat = 0x0040 ∧ step.hdr.nArg.toNat = 2)
    (hcn0 : prob.nodes[step.hdr.concl.toNat]? = some cn0) (hca0 : cn0.ar = .inline2)
    (_han0 : prob.nodes[(step.args.getD 0 0).toNat]? = some an0) (_haa0 : an0.ar = .inline2)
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
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  have hstepB := hcv.step_bound
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, _, hargsSz, _, hargsAt, _⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        rw [hstep0, Option.some.injEq] at hstep; subst step'
        have harg0 : step.args.getD 0 0 = rd32Bs certBytes (cert.hdr.layout.stepOff +
            (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat +
              4 + step.hdr.nPrem.toNat + 0) * 4) := by
          have h0 := hargsAt 0 (by omega)
          simp only [Array.getD_eq_getD_getElem?, h0, Option.getD_some]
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
              rintro J hJ
              exact wp_tseitin_andpos_tail hRd32 hFact hpv hcv hwf htyp hnpn hftLen hstepLt hstep0
                hstepOp hstepTs hfast hwEnd hsoffEq hconclEq hnpEq hnaEq hnoEq hpoEq hmW
                (hJ () trivial) hQ'

theorem sc_check_tseitin_fast_in2_anonin2 (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hFact : Γ.Has "sc_is_fact_proven" scIsFactProvenSpec)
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
    (hfast : step.hdr.opc.toNat = 0x0040 ∧ step.hdr.nArg.toNat = 2)
    (hcn0 : prob.nodes[step.hdr.concl.toNat]? = some cn0) (hca0 : cn0.ar = .inline2)
    (_hano : ∀ an, prob.nodes[(step.args.getD 0 0).toNat]? = some an → an.ar ≠ .inline2)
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
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  have hstepB := hcv.step_bound
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, _, _, _, hargsAt, _⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        rw [hstep0, Option.some.injEq] at hstep; subst step'
        have harg0 : step.args.getD 0 0 = rd32Bs certBytes (cert.hdr.layout.stepOff +
            (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat +
              4 + step.hdr.nPrem.toNat + 0) * 4) := by
          have h0 := hargsAt 0 (by omega)
          simp only [Array.getD_eq_getD_getElem?, h0, Option.getD_some]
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
              rintro J hJ
              exact wp_tseitin_andpos_tail hRd32 hFact hpv hcv hwf htyp hnpn hftLen hstepLt hstep0
                hstepOp hstepTs hfast hwEnd hsoffEq hconclEq hnpEq hnaEq hnoEq hpoEq hmW
                (hJ () trivial) hQ'

theorem sc_check_tseitin_fast_nonin2_ain2 (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hFact : Γ.Has "sc_is_fact_proven" scIsFactProvenSpec)
    (h2Lit : Γ.Has "sc_check_tseitin_2lit" scCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "sc_check_tseitin_3lit" scCheckTseitin3LitSpec)
    (hNary : Γ.Has "sc_check_tseitin_nary" scCheckTseitinNarySpec)
    {statePtr stepIdx : BitVec 64} {mem : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {step : DecodedStep} {an0 : NodeRec}
    (hst : statePtr = st.workPtr) (hstepLt : stepIdx.toNat < cert.steps.size)
    (hinv : CheckStateInv st prob cert probBytes certBytes factTerms scopeWs litMapWs)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hstep0 : cert.steps[stepIdx.toNat]? = some step)
    (hfast : step.hdr.opc.toNat = 0x0040 ∧ step.hdr.nArg.toNat = 2)
    (hnonin2 : ∀ cn, prob.nodes[step.hdr.concl.toNat]? = some cn → cn.ar ≠ .inline2)
    (_han0 : prob.nodes[(step.args.getD 0 0).toNat]? = some an0) (_haa0 : an0.ar = .inline2)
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
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  have hstepB := hcv.step_bound
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, _, _, _, hargsAt, _⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        rw [hstep0, Option.some.injEq] at hstep; subst step'
        have harg0 : step.args.getD 0 0 = rd32Bs certBytes (cert.hdr.layout.stepOff +
            (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat +
              4 + step.hdr.nPrem.toNat + 0) * 4) := by
          have h0 := hargsAt 0 (by omega)
          simp only [Array.getD_eq_getD_getElem?, h0, Option.getD_some]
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
              rintro J hJ
              exact wp_tseitin_andpos_tail hRd32 hFact hpv hcv hwf htyp hnpn hftLen hstepLt hstep0
                hstepOp hstepTs hfast hwEnd hsoffEq hconclEq hnpEq hnaEq hnoEq hpoEq hmW
                (hJ () trivial) hQ'

theorem sc_check_tseitin_fast_nonin2_anonin2 (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hFact : Γ.Has "sc_is_fact_proven" scIsFactProvenSpec)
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
    (hfast : step.hdr.opc.toNat = 0x0040 ∧ step.hdr.nArg.toNat = 2)
    (hnonin2 : ∀ cn, prob.nodes[step.hdr.concl.toNat]? = some cn → cn.ar ≠ .inline2)
    (_hano : ∀ an, prob.nodes[(step.args.getD 0 0).toNat]? = some an → an.ar ≠ .inline2)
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
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hnodeB := hpv.node_bound; have hpoolB := hpv.pool_bound; have hnnLt := hpv.nNodes_lt
  have hstepB := hcv.step_bound
  have hftLt30 : factTerms.length < 2 ^ 30 := by rw [hftLen]; exact hcv.steps_size_lt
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
        obtain ⟨step', hstep, hwEnd, hopcW, _, hconclW, hnpW, hnaW, _, _, _, hargsAt, _⟩ :=
          decodeCertBytes?_stepWordOff hcert hstepLt
        rw [hstep0, Option.some.injEq] at hstep; subst step'
        have harg0 : step.args.getD 0 0 = rd32Bs certBytes (cert.hdr.layout.stepOff +
            (stepWordOff certBytes cert.hdr.layout.stepOff stepIdx.toNat +
              4 + step.hdr.nPrem.toNat + 0) * 4) := by
          have h0 := hargsAt 0 (by omega)
          simp only [Array.getD_eq_getD_getElem?, h0, Option.getD_some]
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
              rintro J hJ
              exact wp_tseitin_andpos_tail hRd32 hFact hpv hcv hwf htyp hnpn hftLen hstepLt hstep0
                hstepOp hstepTs hfast hwEnd hsoffEq hconclEq hnpEq hnaEq hnoEq hpoEq hmW
                (hJ () trivial) hQ'

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
