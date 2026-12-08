/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireView
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: `sc_check_tseitin_3lit` (`HelpersRules2a`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_check_tseitin_3lit` (`scCheckTseitin3LitSpec`), case-split cleanly by opcode family.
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

private theorem tseitin_op_of_nat {opc : Nat} (hlo : 0x0040 ≤ opc) (hhi : opc ≤ 0x0054) :
    ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc) = some op ∧
      isTseitinStepOp op = true := by
  have h1 : (UInt16.ofNat opc).toNat = opc := by
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact isTseitinStepOp_of_range (by omega) (by omega)

private theorem bv64_shr32_eq_toNat {x y : BitVec 64} (h : x >>> (32 : BitVec 64) = y) :
    x.toNat / 2 ^ 32 = y.toNat := by
  rw [← bv64_shr32_toNat x, h]

private theorem bv64_and_u32_eq_toNat {x y : BitVec 64} (h : x &&& 0xFFFFFFFF#64 = y) :
    x.toNat % 2 ^ 32 = y.toNat := by
  rw [← bv64_and_u32_toNat x, h]

private theorem pool_bound_of_typed_pooled_r2 {prob : SundanceProb} (htyp : ProbTyped prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size)
    (hn : prob.nodes[id]? = some n) (har : n.ar = .pooled) :
    n.a0.toNat + n.a1.toNat ≤ prob.pool.size := by
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 id hid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  exact hbody.1

private theorem inline2_children_lt_r2 {prob : SundanceProb} (hwf : ProbDagWf prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size)
    (hn : prob.nodes[id]? = some n) (har : n.ar = .inline2) :
    n.a0.toNat < id ∧ n.a1.toNat < id :=
  ⟨(hwf.1.2 id hid n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har]),
   (hwf.1.2 id hid n hn).2.2 n.a1.toNat (by simp [dagNodeChildIds, har])⟩

private theorem finish_3lit {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {opc l0 l12 : BitVec 64} {mem : Mem 64} {Q : Post [i64]}
    (hlo : 0x0040 ≤ opc.toNat) (hhi : opc.toNat ≤ 0x0054)
    (hm : Tseitin3LitMatch prob opc.toNat (UInt32.ofNat l0.toNat)
      (UInt32.ofNat (l12.toNat % 2 ^ 32)) (UInt32.ofNat (l12.toNat / 2 ^ 32)))
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
        isTseitinStepOp op = true ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ (ps : List Prop) (p q r : Prop), TseitinRuleProp op ps p q r →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0.toNat) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat % 2 ^ 32)) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat / 2 ^ 32))) →
      Q (rc, ()) mem) : Q (1, ()) mem := by
  obtain ⟨op, hop, hts⟩ := tseitin_op_of_nat hlo hhi
  exact hQ 1#64 (Or.inr rfl) fun _ => ⟨op, hop, hts, fun M ρ =>
    ⟨[], True, True, True, fun _ => tseitin_3lit_sound hwf htyp M ρ hm⟩⟩

private def EqvJoinF (prob : SundanceProb) (opc l0 fBv : BitVec 64) : Prop :=
  fBv ≠ 0xFFFFFFFF#64 →
    ∃ f : TermId, f.toNat = fBv.toNat ∧ f.toNat < prob.nodes.size ∧
      (if opc.toNat ≤ StepOp.cnfEquivPos2.toUInt16.toNat then
        ∃ n0, prob.nodes[(UInt32.ofNat l0.toNat).toNat]? = some n0 ∧
          n0.op = NodeOp.not.toUInt16 ∧ n0.ar = .inline1 ∧ n0.a0 = f
      else f = UInt32.ofNat l0.toNat)

private def XorJoinF (prob : SundanceProb) (opc l0 fBv : BitVec 64) : Prop :=
  fBv ≠ 0xFFFFFFFF#64 →
    ∃ f : TermId, f.toNat = fBv.toNat ∧ f.toNat < prob.nodes.size ∧
      (if opc.toNat ≤ StepOp.cnfXorPos2.toUInt16.toNat then
        ∃ n0, prob.nodes[(UInt32.ofNat l0.toNat).toNat]? = some n0 ∧
          n0.op = NodeOp.not.toUInt16 ∧ n0.ar = .inline1 ∧ n0.a0 = f
      else f = UInt32.ofNat l0.toNat)

private def IteJoinF (prob : SundanceProb) (opc l0 fBv : BitVec 64) : Prop :=
  fBv ≠ 0xFFFFFFFF#64 →
    ∃ f : TermId, f.toNat = fBv.toNat ∧ f.toNat < prob.nodes.size ∧
      (∃ fn sr, prob.nodes[f.toNat]? = some fn ∧
        prob.sorts[fn.sortId.toNat]? = some sr ∧ sr.kind = .bool) ∧
      (if opc.toNat ≤ StepOp.cnfItePos3.toUInt16.toNat then
        ∃ n0, prob.nodes[(UInt32.ofNat l0.toNat).toNat]? = some n0 ∧
          n0.op = NodeOp.not.toUInt16 ∧ n0.ar = .inline1 ∧ n0.a0 = f
      else f = UInt32.ofNat l0.toNat)

private theorem finish_3lit_ite {prob : SundanceProb} (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) {opc l0 l12 : BitVec 64} {mem : Mem 64} {Q : Post [i64]}
    (hlo : 0x004F ≤ opc.toNat) (hhi : opc.toNat ≤ 0x0054)
    {f c t e : TermId} {fn : NodeRec} {sr : SortRec}
    (hfLink : if opc.toNat ≤ StepOp.cnfItePos3.toUInt16.toNat then
      ∃ n0, prob.nodes[(UInt32.ofNat l0.toNat).toNat]? = some n0 ∧
        n0.op = NodeOp.not.toUInt16 ∧ n0.ar = .inline1 ∧ n0.a0 = f
      else f = UInt32.ofNat l0.toNat)
    (hfn : prob.nodes[f.toNat]? = some fn) (hoIt : fn.op = NodeOp.ite.toUInt16)
    (haIt : fn.ar = .pooled) (ha3 : fn.a1.toNat = 3)
    (hsr : prob.sorts[fn.sortId.toNat]? = some sr) (hbool : sr.kind = .bool)
    (hpc : prob.pool[fn.a0.toNat]? = some c) (hpt : prob.pool[fn.a0.toNat + 1]? = some t)
    (hpe : prob.pool[fn.a0.toNat + 2]? = some e)
    (hcase :
      (opc.toNat = StepOp.cnfItePos1.toUInt16.toNat ∧
        ∃ n1, prob.nodes[(UInt32.ofNat (l12.toNat % 2 ^ 32)).toNat]? = some n1 ∧
          n1.op = NodeOp.not.toUInt16 ∧ n1.ar = .inline1 ∧ n1.a0 = c ∧
          UInt32.ofNat (l12.toNat / 2 ^ 32) = t) ∨
      (opc.toNat = StepOp.cnfItePos2.toUInt16.toNat ∧
        UInt32.ofNat (l12.toNat % 2 ^ 32) = c ∧ UInt32.ofNat (l12.toNat / 2 ^ 32) = e) ∨
      (opc.toNat = StepOp.cnfItePos3.toUInt16.toNat ∧
        UInt32.ofNat (l12.toNat % 2 ^ 32) = t ∧ UInt32.ofNat (l12.toNat / 2 ^ 32) = e) ∨
      (opc.toNat = StepOp.cnfIteNeg1.toUInt16.toNat ∧
        ∃ n1 n2, prob.nodes[(UInt32.ofNat (l12.toNat % 2 ^ 32)).toNat]? = some n1 ∧
          n1.op = NodeOp.not.toUInt16 ∧ n1.ar = .inline1 ∧ n1.a0 = c ∧
          prob.nodes[(UInt32.ofNat (l12.toNat / 2 ^ 32)).toNat]? = some n2 ∧
          n2.op = NodeOp.not.toUInt16 ∧ n2.ar = .inline1 ∧ n2.a0 = t) ∨
      (opc.toNat = StepOp.cnfIteNeg2.toUInt16.toNat ∧
        UInt32.ofNat (l12.toNat % 2 ^ 32) = c ∧
        ∃ n2, prob.nodes[(UInt32.ofNat (l12.toNat / 2 ^ 32)).toNat]? = some n2 ∧
          n2.op = NodeOp.not.toUInt16 ∧ n2.ar = .inline1 ∧ n2.a0 = e) ∨
      (opc.toNat = StepOp.cnfIteNeg3.toUInt16.toNat ∧
        ∃ n1 n2, prob.nodes[(UInt32.ofNat (l12.toNat % 2 ^ 32)).toNat]? = some n1 ∧
          n1.op = NodeOp.not.toUInt16 ∧ n1.ar = .inline1 ∧ n1.a0 = t ∧
          prob.nodes[(UInt32.ofNat (l12.toNat / 2 ^ 32)).toNat]? = some n2 ∧
          n2.op = NodeOp.not.toUInt16 ∧ n2.ar = .inline1 ∧ n2.a0 = e))
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
        isTseitinStepOp op = true ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ (ps : List Prop) (p q r : Prop), TseitinRuleProp op ps p q r →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0.toNat) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat % 2 ^ 32)) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat / 2 ^ 32))) →
      Q (rc, ()) mem) : Q (1, ()) mem :=
  finish_3lit hwf htyp (by omega) (by omega)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by simp [StepOp.toUInt16]; omega, by simp [StepOp.toUInt16]; omega,
       f, fn, sr, c, t, e, hfLink, hfn, hoIt, haIt, ha3, hsr, hbool, hpc, hpt, hpe, hcase⟩))))) hQ

private theorem sc_check_tseitin_3lit_basic (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hMatchNot : Γ.Has "sc_match_not" scMatchNotSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {probPtr nodeOff poolOff opc l0 l12 : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hl0 : l0.toNat < prob.nodes.size)
    (hl1 : l12.toNat % 2 ^ 32 < prob.nodes.size)
    (hl2 : l12.toNat / 2 ^ 32 < prob.nodes.size)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
        isTseitinStepOp op = true ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ (ps : List Prop) (p q r : Prop), TseitinRuleProp op ps p q r →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0.toNat) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat % 2 ^ 32)) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat / 2 ^ 32))) →
      Q (rc, ()) mem)
    (hRange : opc.toNat ≤ 0x0046) :
    Func.wp Γ sc_check_tseitin_3lit_body
      (probPtr, nodeOff, poolOff, opc, l0, l12, ()) mem Q X := by
  unfold Func.wp sc_check_tseitin_3lit_body
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  have hnnLt := hv.nNodes_lt
  have hL0Eq : (UInt32.ofNat l0.toNat).toNat = l0.toNat := u32_ofNat_toNat (by omega)
  have hL1Eq : (UInt32.ofNat (l12.toNat % 2 ^ 32)).toNat = l12.toNat % 2 ^ 32 :=
    u32_ofNat_toNat (by omega)
  have hL2Eq : (UInt32.ofNat (l12.toNat / 2 ^ 32)).toNat = l12.toNat / 2 ^ 32 :=
    u32_ofNat_toNat (by omega)
  have hl1v : (l12 &&& 0xFFFFFFFF#64).toNat = l12.toNat % 2 ^ 32 := bv64_and_u32_toNat l12
  have hl2v : (l12 >>> (32 : BitVec 64)).toNat = l12.toNat / 2 ^ 32 := bv64_shr32_toNat l12
  sym =>
    fsteps_nogrp
    · ftactic => -- `cnfAndNeg = 0x0041`
            have hopc : opc.toNat = 0x0041 := by bv_omega
            obtain ⟨n0, hn0, ha0, ha1, hop, har, _⟩ := hv.node_get l0.toNat hl0
            sym =>
              fcall hRd32
              ftactic =>
                have hopEq : (rd32Bv64 probBytes
                    (nodeOff + l0 * 16 + 8).toNat &&& 65535#64).toNat = n0.op.toNat := by
                  have ho : (nodeOff + l0 * 16 + 8).toNat =
                      prob.hdr.layout.nodeOff + 16 * l0.toNat + 8 := by bv_omega
                  rw [rd32Bv64_and_65535_toNat, ho, ← hop]
                have harEq : (rd32Bv64 probBytes
                    (nodeOff + l0 * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                    n0.ar.toUInt16.toNat := by
                  have ho : (nodeOff + l0 * 16 + 8).toNat =
                      prob.hdr.layout.nodeOff + 16 * l0.toNat + 8 := by bv_omega
                  rw [rd32Bv64_shr16_toNat, ho, ← har]
                generalize hgw : rd32Bv64 probBytes (nodeOff + l0 * 16 + 8).toNat = w2Bv
                rw [hgw] at hopEq harEq; clear hgw
                sym =>
                  fsteps_nogrp
                  · tactic => exact hret0
                  · tactic => exact hret0
                  · ftactic =>
                      have hoA : n0.op = NodeOp.and.toUInt16 :=
                        u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                      have ha2 : n0.ar = .inline2 :=
                        arityCode_eq_inline2_of_shr16 harEq (by assumption)
                      sym =>
                        fcall hRd32
                        fsteps_nogrp
                        fcall hRd32
                        ftactic =>
                          have hpEq : (rd32Bv64 probBytes (nodeOff + l0 * 16).toNat).toNat =
                              n0.a0.toNat := by
                            have ho : (nodeOff + l0 * 16).toNat =
                                prob.hdr.layout.nodeOff + 16 * l0.toNat := by bv_omega
                            rw [rd32Bv64_toNat, ho, ← ha0]
                          have hqEq : (rd32Bv64 probBytes (nodeOff + l0 * 16 + 4).toNat).toNat =
                              n0.a1.toNat := by
                            have ho : (nodeOff + l0 * 16 + 4).toNat =
                                prob.hdr.layout.nodeOff + 16 * l0.toNat + 4 := by bv_omega
                            rw [rd32Bv64_toNat, ho, ← ha1]
                          generalize hgp : rd32Bv64 probBytes (nodeOff + l0 * 16).toNat = pBv
                          generalize hgq : rd32Bv64 probBytes (nodeOff + l0 * 16 + 4).toNat = qBv
                          rw [hgp] at hpEq; rw [hgq] at hqEq; clear hgp hgq
                          refine wp_ret_val_grp fun _ _ => ?_
                          sym =>
                            fcall hMatchNot
                            rename_i rc1 hrc101 hrc1Ok
                            fsteps_nogrp
                            · ftactic =>
                                obtain ⟨n1, hn1, ho1, har1, he1⟩ := hrc1Ok (by assumption)
                                sym =>
                                  fcall hMatchNot
                                  rename_i rc2 hrc201 hrc2Ok
                                  fsteps_nogrp
                                  · tactic =>
                                      obtain ⟨n2, hn2, ho2, har2, he2⟩ := hrc2Ok (by assumption)
                                      refine finish_3lit hwf htyp (by omega) (by omega) ?_ hQ
                                      exact Or.inl ⟨by simp [StepOp.toUInt16, hopc], n0, n1, n2,
                                        by rwa [hL0Eq], hoA, ha2, by rwa [hL1Eq, ← hl1v], ho1,
                                        har1, u32_eq_of_toNat (by omega), by rwa [hL2Eq, ← hl2v],
                                        ho2, har2, u32_eq_of_toNat (by omega)⟩
                                  · tactic => exact hret0
                            · tactic => exact hret0
    · ftactic => -- `cnfOrPos = 0x0042`
            have hopc : opc.toNat = 0x0042 := by bv_omega
            sym =>
              fcall hUnwrap
              rename_i oBv hoOk
              fsteps_nogrp
              · tactic => exact hret0
              · ftactic =>
                  obtain ⟨n0, hn0, ho0, ha0, hoEq, hoLt⟩ := hoOk (by assumption)
                  obtain ⟨on_, hon, hon0, hon1, honop, honar, _⟩ := hv.node_get n0.a0.toNat hoLt
                  sym =>
                    fcall hRd32
                    ftactic =>
                      have hopEq : (rd32Bv64 probBytes
                          (nodeOff + oBv * 16 + 8).toNat &&& 65535#64).toNat = on_.op.toNat := by
                        have ho : (nodeOff + oBv * 16 + 8).toNat =
                            prob.hdr.layout.nodeOff + 16 * n0.a0.toNat + 8 := by bv_omega
                        rw [rd32Bv64_and_65535_toNat, ho, ← honop]
                      have harEq : (rd32Bv64 probBytes
                          (nodeOff + oBv * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                          on_.ar.toUInt16.toNat := by
                        have ho : (nodeOff + oBv * 16 + 8).toNat =
                            prob.hdr.layout.nodeOff + 16 * n0.a0.toNat + 8 := by bv_omega
                        rw [rd32Bv64_shr16_toNat, ho, ← honar]
                      generalize hgw : rd32Bv64 probBytes (nodeOff + oBv * 16 + 8).toNat = w2Bv
                      rw [hgw] at hopEq harEq; clear hgw
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · ftactic =>
                            have hoO : on_.op = NodeOp.or.toUInt16 :=
                              u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                            have haO : on_.ar = .inline2 :=
                              arityCode_eq_inline2_of_shr16 harEq (by assumption)
                            refine wp_ret_val_grp fun _ _ => ?_
                            sym =>
                              fcall hRd32
                              ftactic =>
                                have h0Eq : (rd32Bv64 probBytes (nodeOff + oBv * 16).toNat).toNat =
                                    on_.a0.toNat := by
                                  have ho : (nodeOff + oBv * 16).toNat =
                                      prob.hdr.layout.nodeOff + 16 * n0.a0.toNat := by bv_omega
                                  rw [rd32Bv64_toNat, ho, ← hon0]
                                generalize hg0 :
                                  rd32Bv64 probBytes (nodeOff + oBv * 16).toNat = c0Bv
                                rw [hg0] at h0Eq; clear hg0
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have he1 : on_.a0 = UInt32.ofNat (l12.toNat % 2 ^ 32) := by
                                        have hc0 : c0Bv = l12 &&& 0xFFFFFFFF#64 := by assumption
                                        have h1 := bv64_and_u32_eq_toNat hc0.symm
                                        exact u32_eq_of_toNat (by omega)
                                      sym =>
                                        fcall hRd32
                                        ftactic =>
                                          have h1Eq : (rd32Bv64 probBytes
                                              (nodeOff + oBv * 16 + 4).toNat).toNat =
                                              on_.a1.toNat := by
                                            have ho : (nodeOff + oBv * 16 + 4).toNat =
                                                prob.hdr.layout.nodeOff + 16 * n0.a0.toNat + 4 :=
                                              by bv_omega
                                            rw [rd32Bv64_toNat, ho, ← hon1]
                                          generalize hg1 :
                                            rd32Bv64 probBytes (nodeOff + oBv * 16 + 4).toNat = c1Bv
                                          rw [hg1] at h1Eq; clear hg1
                                          sym =>
                                            fsteps_nogrp
                                            · tactic =>
                                                refine finish_3lit hwf htyp (by omega) (by omega)
                                                  ?_ hQ
                                                have hc1 : c1Bv = l12 >>> (32 : BitVec 64) :=
                                                  by assumption
                                                have hq2 := bv64_shr32_eq_toNat hc1.symm
                                                exact Or.inr (Or.inl
                                                  ⟨by simp [StepOp.toUInt16, hopc], n0, on_,
                                                    by rwa [hL0Eq], ho0, ha0, hon, hoO, haO, he1,
                                                    u32_eq_of_toNat (by omega)⟩)
                                            · tactic => exact hret0
                                  · tactic => exact hret0
    · ftactic => -- `cnfImpliesPos = 0x0044`
            have hopc : opc.toNat = 0x0044 := by bv_omega
            sym =>
              fcall hUnwrap
              rename_i fBv hfOk
              fsteps_nogrp
              · tactic => exact hret0
              · ftactic =>
                  obtain ⟨n0, hn0, ho0, ha0, hfEq, hfLt⟩ := hfOk (by assumption)
                  obtain ⟨fn, hfn, hfn0, hfn1, hfnop, hfnar, _⟩ := hv.node_get n0.a0.toNat hfLt
                  sym =>
                    fcall hRd32
                    ftactic =>
                      have hopEq : (rd32Bv64 probBytes
                          (nodeOff + fBv * 16 + 8).toNat &&& 65535#64).toNat = fn.op.toNat := by
                        have ho : (nodeOff + fBv * 16 + 8).toNat =
                            prob.hdr.layout.nodeOff + 16 * n0.a0.toNat + 8 := by bv_omega
                        rw [rd32Bv64_and_65535_toNat, ho, ← hfnop]
                      have harEq : (rd32Bv64 probBytes
                          (nodeOff + fBv * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                          fn.ar.toUInt16.toNat := by
                        have ho : (nodeOff + fBv * 16 + 8).toNat =
                            prob.hdr.layout.nodeOff + 16 * n0.a0.toNat + 8 := by bv_omega
                        rw [rd32Bv64_shr16_toNat, ho, ← hfnar]
                      generalize hgw : rd32Bv64 probBytes (nodeOff + fBv * 16 + 8).toNat = w2Bv
                      rw [hgw] at hopEq harEq; clear hgw
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · ftactic =>
                            have hoI : fn.op = NodeOp.implies.toUInt16 :=
                              u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                            have haI : fn.ar = .inline2 :=
                              arityCode_eq_inline2_of_shr16 harEq (by assumption)
                            sym =>
                              fcall hRd32
                              fsteps_nogrp
                              fcall hRd32
                              ftactic =>
                                have hpEq : (rd32Bv64 probBytes (nodeOff + fBv * 16).toNat).toNat =
                                    fn.a0.toNat := by
                                  have ho : (nodeOff + fBv * 16).toNat =
                                      prob.hdr.layout.nodeOff + 16 * n0.a0.toNat := by bv_omega
                                  rw [rd32Bv64_toNat, ho, ← hfn0]
                                have hqEq : (rd32Bv64 probBytes
                                    (nodeOff + fBv * 16 + 4).toNat).toNat = fn.a1.toNat := by
                                  have ho : (nodeOff + fBv * 16 + 4).toNat =
                                      prob.hdr.layout.nodeOff + 16 * n0.a0.toNat + 4 := by bv_omega
                                  rw [rd32Bv64_toNat, ho, ← hfn1]
                                generalize hgp : rd32Bv64 probBytes (nodeOff + fBv * 16).toNat = pBv
                                generalize hgq :
                                  rd32Bv64 probBytes (nodeOff + fBv * 16 + 4).toNat = qBv
                                rw [hgp] at hpEq; rw [hgq] at hqEq; clear hgp hgq
                                refine wp_ret_val_grp fun _ _ => ?_
                                sym =>
                                  fcall hMatchNot
                                  rename_i rc1 hrc101 hrc1Ok
                                  fsteps_nogrp
                                  · tactic =>
                                      obtain ⟨n1, hn1, ho1, har1, he1⟩ := hrc1Ok (by assumption)
                                      have hq2 := bv64_shr32_eq_toNat (by assumption)
                                      refine finish_3lit hwf htyp (by omega) (by omega) ?_ hQ
                                      exact Or.inr (Or.inr (Or.inl
                                        ⟨by simp [StepOp.toUInt16, hopc], n0, fn, n1,
                                          by rwa [hL0Eq], ho0, ha0, hfn, hoI, haI,
                                          by rwa [hL1Eq, ← hl1v], ho1, har1,
                                          u32_eq_of_toNat (by omega),
                                          u32_eq_of_toNat (by omega)⟩))
                                  · tactic => exact hret0
                                  · tactic => exact hret0
    · ftactic => -- skip eqv, xor, ite since `opc ≤ 0x46`
            refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ _ => ?_)
            · refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ _ => ?_)
              · sym => fsteps_nogrp; tactic => exact hret0
              · sym => fsteps_nogrp; all_goals tactic => exact trivial
            · sym => fsteps_nogrp; all_goals tactic => exact trivial

private theorem sc_check_tseitin_3lit_eqv (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hMatchNot : Γ.Has "sc_match_not" scMatchNotSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {probPtr nodeOff poolOff opc l0 l12 : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hl0 : l0.toNat < prob.nodes.size)
    (hl1 : l12.toNat % 2 ^ 32 < prob.nodes.size)
    (hl2 : l12.toNat / 2 ^ 32 < prob.nodes.size)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
        isTseitinStepOp op = true ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ (ps : List Prop) (p q r : Prop), TseitinRuleProp op ps p q r →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0.toNat) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat % 2 ^ 32)) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat / 2 ^ 32))) →
      Q (rc, ()) mem)
    (hLo : 0x0047 ≤ opc.toNat) (hHi : opc.toNat ≤ 0x004A) :
    Func.wp Γ sc_check_tseitin_3lit_body
      (probPtr, nodeOff, poolOff, opc, l0, l12, ()) mem Q X := by
  unfold Func.wp sc_check_tseitin_3lit_body
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hnodeB := hv.node_bound; have hsortB := hv.sort_bound
  have hnnLt := hv.nNodes_lt
  have hL0Eq : (UInt32.ofNat l0.toNat).toNat = l0.toNat := u32_ofNat_toNat (by omega)
  have hL1Eq : (UInt32.ofNat (l12.toNat % 2 ^ 32)).toNat = l12.toNat % 2 ^ 32 :=
    u32_ofNat_toNat (by omega)
  have hL2Eq : (UInt32.ofNat (l12.toNat / 2 ^ 32)).toNat = l12.toNat / 2 ^ 32 :=
    u32_ofNat_toNat (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      have hl1v : (l12 &&& 0xFFFFFFFF#64).toNat = l12.toNat % 2 ^ 32 := bv64_and_u32_toNat l12
      have hl2v : (l12 >>> (32 : BitVec 64)).toNat = l12.toNat / 2 ^ 32 := bv64_shr32_toNat l12
      generalize hg1 : l12 &&& 0xFFFFFFFF#64 = l1Bv; rw [hg1] at hl1v; clear hg1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_grp_mem (fun _ => False) (fun _ h => h.elim) (fun _ _ => ?_)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_grp_mem
                (fun (ip, ()) => (ip = 1#64 ∧ opc.toNat ≤ 0x0048) ∨
                  (ip = 0#64 ∧ 0x0048 < opc.toNat))
                (fun (ip, ()) hip => ?_) (fun _ _ => ?_)
              · refine wp_join_grp_mem
                  (fun (fBv, ()) => EqvJoinF prob opc l0 fBv)
                  (fun (fBv, ()) hf => ?_) (fun _ _ => ?_)
                · sym =>
                    fsteps_nogrp
                    · tactic => exact hret0
                    · ftactic =>
                        obtain ⟨f, hfEq, hfLt, hfLink⟩ := hf (by assumption)
                        obtain ⟨fn, hfn, hfn0, hfn1, hfnop, hfnar, _⟩ := hv.node_get f.toNat hfLt
                        sym =>
                          fcall hRd32
                          ftactic =>
                            have hopEq : (rd32Bv64 probBytes
                                (nodeOff + fBv * 16 + 8).toNat &&& 65535#64).toNat =
                                fn.op.toNat := by
                              have ho : (nodeOff + fBv * 16 + 8).toNat =
                                  prob.hdr.layout.nodeOff + 16 * f.toNat + 8 := by bv_omega
                              rw [rd32Bv64_and_65535_toNat, ho, ← hfnop]
                            have harEq : (rd32Bv64 probBytes
                                (nodeOff + fBv * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                                fn.ar.toUInt16.toNat := by
                              have ho : (nodeOff + fBv * 16 + 8).toNat =
                                  prob.hdr.layout.nodeOff + 16 * f.toNat + 8 := by bv_omega
                              rw [rd32Bv64_shr16_toNat, ho, ← hfnar]
                            generalize hgw :
                              rd32Bv64 probBytes (nodeOff + fBv * 16 + 8).toNat = w2Bv
                            rw [hgw] at hopEq harEq; clear hgw
                            sym =>
                              fsteps_nogrp
                              · tactic => exact hret0
                              · tactic => exact hret0
                              · ftactic =>
                                  have hoE : fn.op = NodeOp.eq.toUInt16 :=
                                    u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                                  have haE : fn.ar = .inline2 :=
                                    arityCode_eq_inline2_of_shr16 harEq (by assumption)
                                  have hpLt := Nat.lt_trans
                                    (inline2_children_lt_r2 hwf hfLt hfn haE).1 hfLt
                                  obtain ⟨pn, hpn, hpnsid⟩ := hv.node_sortId fn.a0.toNat hpLt
                                  have hpsLt : pn.sortId.toNat < prob.sorts.size :=
                                    (hwf.1.2 fn.a0.toNat hpLt pn hpn).2.1
                                  obtain ⟨sr, hsr, hsrk, _⟩ := hv.sort_get pn.sortId.toNat hpsLt
                                  sym =>
                                    fcall hRd32
                                    fsteps_nogrp
                                    fcall hRd32
                                    fsteps_nogrp
                                    fcall hProbSec
                                    fsteps_nogrp
                                    ftactic =>
                                      have hpEq : (rd32Bv64 probBytes
                                          (nodeOff + fBv * 16).toNat).toNat = fn.a0.toNat := by
                                        have ho : (nodeOff + fBv * 16).toNat =
                                            prob.hdr.layout.nodeOff + 16 * f.toNat := by bv_omega
                                        rw [rd32Bv64_toNat, ho, ← hfn0]
                                      have hqEq : (rd32Bv64 probBytes
                                          (nodeOff + fBv * 16 + 4).toNat).toNat = fn.a1.toNat := by
                                        have ho : (nodeOff + fBv * 16 + 4).toNat =
                                            prob.hdr.layout.nodeOff + 16 * f.toNat + 4 := by
                                          bv_omega
                                        rw [rd32Bv64_toNat, ho, ← hfn1]
                                      have hsoEq : (BitVec.ofNat 64 (probSecOff
                                          (probHdrFromBs probBytes).layout
                                            (0 : BitVec 64).toNat)).toNat =
                                          prob.hdr.layout.sortOff := by
                                        rw [hph]
                                        change (BitVec.ofNat 64 prob.hdr.layout.sortOff).toNat = _
                                        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                                      generalize hgp :
                                        rd32Bv64 probBytes (nodeOff + fBv * 16).toNat = pBv
                                      generalize hgq :
                                        rd32Bv64 probBytes (nodeOff + fBv * 16 + 4).toNat = qBv
                                      generalize hgs : BitVec.ofNat 64 (probSecOff
                                        (probHdrFromBs probBytes).layout (0 : BitVec 64).toNat) =
                                        sortOff
                                      rw [hgp] at hpEq; rw [hgq] at hqEq; rw [hgs] at hsoEq
                                      clear hgp hgq hgs
                                      sym =>
                                        fcall hRd32
                                        fsteps_nogrp
                                        ftactic =>
                                          have hpsidEq : (rd32Bv64 probBytes
                                              (nodeOff + pBv * 16 + 12).toNat).toNat =
                                              pn.sortId.toNat := by
                                            have ho : (nodeOff + pBv * 16 + 12).toNat =
                                                prob.hdr.layout.nodeOff + 16 * fn.a0.toNat + 12 :=
                                              by bv_omega
                                            rw [rd32Bv64_toNat, ho, ← hpnsid]
                                          generalize hg : rd32Bv64 probBytes
                                            (nodeOff + pBv * 16 + 12).toNat = psidBv
                                          rw [hg] at hpsidEq; clear hg
                                          sym =>
                                            fcall hRd32
                                            ftactic =>
                                              have hrkEq : (rd32Bv64 probBytes
                                                  (sortOff + psidBv * 16 + 4).toNat).toNat =
                                                  sr.kind.toUInt32.toNat := by
                                                have ho : (sortOff + psidBv * 16 + 4).toNat =
                                                    prob.hdr.layout.sortOff +
                                                      16 * pn.sortId.toNat + 4 := by bv_omega
                                                rw [rd32Bv64_toNat, ho, ← hsrk]
                                              generalize hg : rd32Bv64 probBytes
                                                (sortOff + psidBv * 16 + 4).toNat = pkBv
                                              rw [hg] at hrkEq; clear hg
                                              sym =>
                                                fsteps_nogrp
                                                · tactic => exact hret0
                                                · ftactic => -- `0x47` (`cnfEquivPos1`)
                                                    have hbool : sr.kind = .bool :=
                                                      sortKind_eq_bool (by bv_omega)
                                                    have hopc : opc.toNat = 0x0047 := by bv_omega
                                                    refine wp_ret_val_grp fun _ _ => ?_
                                                    sym =>
                                                      fcall hMatchNot
                                                      rename_i rc1 _ hrc1Ok
                                                      fsteps_nogrp
                                                      · tactic =>
                                                          obtain ⟨n1, hn1, ho1, ha1, he1⟩ :=
                                                            hrc1Ok (by assumption)
                                                          have hq2 :=
                                                            bv64_shr32_eq_toNat (by assumption)
                                                          refine finish_3lit hwf htyp (by omega)
                                                            (by omega) ?_ hQ
                                                          exact Or.inr (Or.inr (Or.inr (Or.inl
                                                            ⟨by simp [StepOp.toUInt16]; omega,
                                                             by simp [StepOp.toUInt16]; omega,
                                                             f, fn, pn, sr, hfLink, hfn, hoE, haE,
                                                             hpn, hsr, hbool, Or.inl
                                                               ⟨by simp [StepOp.toUInt16, hopc],
                                                                n1, by rwa [hL1Eq, ← hl1v], ho1,
                                                                ha1, u32_eq_of_toNat (by omega),
                                                                u32_eq_of_toNat (by omega)⟩⟩)))
                                                      · tactic => exact hret0
                                                      · tactic => exact hret0
                                                · ftactic => -- `0x48` (`cnfEquivPos2`)
                                                    have hbool : sr.kind = .bool :=
                                                      sortKind_eq_bool (by bv_omega)
                                                    have hopc : opc.toNat = 0x0048 := by bv_omega
                                                    refine wp_ret_val_grp fun _ _ => ?_
                                                    sym =>
                                                      fsteps_nogrp
                                                      · fcall hMatchNot
                                                        rename_i rc2 _ hrc2Ok
                                                        fsteps_nogrp
                                                        · tactic =>
                                                            obtain ⟨n2, hn2, ho2, ha2, he2⟩ :=
                                                              hrc2Ok (by assumption)
                                                            refine finish_3lit hwf htyp (by omega)
                                                              (by omega) ?_ hQ
                                                            exact Or.inr (Or.inr (Or.inr (Or.inl
                                                              ⟨by simp [StepOp.toUInt16]; omega,
                                                               by simp [StepOp.toUInt16]; omega,
                                                               f, fn, pn, sr, hfLink, hfn, hoE, haE,
                                                               hpn, hsr, hbool, Or.inr (Or.inl
                                                                 ⟨by simp [StepOp.toUInt16, hopc],
                                                                  u32_eq_of_toNat (by bv_omega),
                                                                  n2, by rwa [hL2Eq, ← hl2v], ho2,
                                                                  ha2,
                                                                  u32_eq_of_toNat (by omega)⟩)⟩)))
                                                        · tactic => exact hret0
                                                      · tactic => exact hret0
                                                · ftactic => -- `0x49` (`cnfEquivNeg1`)
                                                    have hbool : sr.kind = .bool :=
                                                      sortKind_eq_bool (by bv_omega)
                                                    have hopc : opc.toNat = 0x0049 := by bv_omega
                                                    refine wp_ret_val_grp fun _ _ => ?_
                                                    sym =>
                                                      fsteps_nogrp
                                                      · tactic =>
                                                          have hq2 :=
                                                            bv64_shr32_eq_toNat (by assumption)
                                                          refine finish_3lit hwf htyp (by omega)
                                                            (by omega) ?_ hQ
                                                          exact Or.inr (Or.inr (Or.inr (Or.inl
                                                            ⟨by simp [StepOp.toUInt16]; omega,
                                                             by simp [StepOp.toUInt16]; omega,
                                                             f, fn, pn, sr, hfLink, hfn, hoE, haE,
                                                             hpn, hsr, hbool, Or.inr (Or.inr (Or.inl
                                                               ⟨by simp [StepOp.toUInt16, hopc],
                                                                u32_eq_of_toNat (by bv_omega),
                                                                u32_eq_of_toNat (by omega)⟩))⟩)))
                                                      · tactic => exact hret0
                                                      · tactic => exact hret0
                                                · ftactic => -- `0x4A` (`cnfEquivNeg2`)
                                                    have hbool : sr.kind = .bool :=
                                                      sortKind_eq_bool (by bv_omega)
                                                    have hopc : opc.toNat = 0x004A := by bv_omega
                                                    refine wp_ret_val_grp fun _ _ => ?_
                                                    sym =>
                                                      fcall hMatchNot
                                                      rename_i rc1 _ hrc1Ok
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          obtain ⟨n1, hn1, ho1, ha1, he1⟩ :=
                                                            hrc1Ok (by assumption)
                                                          sym =>
                                                            fcall hMatchNot
                                                            rename_i rc2 _ hrc2Ok
                                                            fsteps_nogrp
                                                            · tactic =>
                                                                obtain ⟨n2, hn2, ho2, ha2, he2⟩ :=
                                                                  hrc2Ok (by assumption)
                                                                refine finish_3lit hwf htyp
                                                                  (by omega) (by omega) ?_ hQ
                                                                exact Or.inr (Or.inr (Or.inr (Or.inl
                                                                  ⟨by simp [StepOp.toUInt16]; omega,
                                                                   by simp [StepOp.toUInt16]; omega,
                                                                   f, fn, pn, sr, hfLink, hfn, hoE,
                                                                   haE, hpn, hsr, hbool,
                                                                   Or.inr (Or.inr (Or.inr
                                                                     ⟨by simp [StepOp.toUInt16,
                                                                       hopc],
                                                                      n1, n2,
                                                                      by rwa [hL1Eq, ← hl1v],
                                                                      ho1, ha1,
                                                                      u32_eq_of_toNat (by omega),
                                                                      by rwa [hL2Eq, ← hl2v], ho2,
                                                                      ha2, u32_eq_of_toNat
                                                                        (by omega)⟩))⟩)))
                                                            · tactic => exact hret0
                                                      · tactic => exact hret0
                · sym =>
                    fsteps_nogrp
                    · fcall hUnwrap
                      rename_i r hrOk
                      fsteps_nogrp
                      tactic =>
                        unfold EqvJoinF
                        intro hne
                        obtain ⟨n0, hn0, ho0, ha0, hrEq, hrLt⟩ := hrOk hne
                        have hle : opc.toNat ≤ 0x0048 := by
                          rcases hip with ⟨_, h⟩ | ⟨h0, _⟩
                          · exact h
                          · exfalso; bv_omega
                        refine ⟨n0.a0, hrEq.symm, hrLt, ?_⟩
                        have hcond : opc.toNat ≤ StepOp.cnfEquivPos2.toUInt16.toNat := by
                          simp [StepOp.toUInt16]; omega
                        simp only [hcond, ↓reduceIte]
                        exact ⟨n0, by rwa [hL0Eq], ho0, ha0, rfl⟩
                    · tactic =>
                        unfold EqvJoinF
                        intro _
                        have hgt : 0x0048 < opc.toNat := by
                          rcases hip with ⟨h1, _⟩ | ⟨_, h⟩
                          · exfalso; bv_omega
                          · exact h
                        refine ⟨UInt32.ofNat l0.toNat, hL0Eq, by omega, ?_⟩
                        simp [StepOp.toUInt16, show ¬ opc.toNat ≤ 0x0048 by omega]
              · sym =>
                  fsteps_nogrp
                  · tactic => exact Or.inl ⟨rfl, by bv_omega⟩
                  · tactic => exact Or.inr ⟨rfl, by bv_omega⟩

private theorem sc_check_tseitin_3lit_xor (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hMatchNot : Γ.Has "sc_match_not" scMatchNotSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {probPtr nodeOff poolOff opc l0 l12 : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hl0 : l0.toNat < prob.nodes.size)
    (hl1 : l12.toNat % 2 ^ 32 < prob.nodes.size)
    (hl2 : l12.toNat / 2 ^ 32 < prob.nodes.size)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
        isTseitinStepOp op = true ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ (ps : List Prop) (p q r : Prop), TseitinRuleProp op ps p q r →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0.toNat) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat % 2 ^ 32)) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat / 2 ^ 32))) →
      Q (rc, ()) mem)
    (hLo : 0x004B ≤ opc.toNat) (hHi : opc.toNat ≤ 0x004E) :
    Func.wp Γ sc_check_tseitin_3lit_body
      (probPtr, nodeOff, poolOff, opc, l0, l12, ()) mem Q X := by
  unfold Func.wp sc_check_tseitin_3lit_body
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  have hnnLt := hv.nNodes_lt
  have hL0Eq : (UInt32.ofNat l0.toNat).toNat = l0.toNat := u32_ofNat_toNat (by omega)
  have hL1Eq : (UInt32.ofNat (l12.toNat % 2 ^ 32)).toNat = l12.toNat % 2 ^ 32 :=
    u32_ofNat_toNat (by omega)
  have hL2Eq : (UInt32.ofNat (l12.toNat / 2 ^ 32)).toNat = l12.toNat / 2 ^ 32 :=
    u32_ofNat_toNat (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      have hl1v : (l12 &&& 0xFFFFFFFF#64).toNat = l12.toNat % 2 ^ 32 := bv64_and_u32_toNat l12
      have hl2v : (l12 >>> (32 : BitVec 64)).toNat = l12.toNat / 2 ^ 32 := bv64_shr32_toNat l12
      generalize hg1 : l12 &&& 0xFFFFFFFF#64 = l1Bv; rw [hg1] at hl1v; clear hg1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ _ => ?_)
          · refine wp_join_grp_mem (fun _ => False) (fun _ h => h.elim) (fun _ _ => ?_)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_grp_mem
                  (fun (ip, ()) => (ip = 1#64 ∧ opc.toNat ≤ 0x004C) ∨
                    (ip = 0#64 ∧ 0x004C < opc.toNat))
                  (fun (ip, ()) hip => ?_) (fun _ _ => ?_)
                · refine wp_join_grp_mem
                    (fun (fBv, ()) => XorJoinF prob opc l0 fBv)
                    (fun (fBv, ()) hf => ?_) (fun _ _ => ?_)
                  · sym =>
                      fsteps_nogrp
                      · tactic => exact hret0
                      · ftactic =>
                          obtain ⟨f, hfEq, hfLt, hfLink⟩ := hf (by assumption)
                          obtain ⟨fn, hfn, hfn0, hfn1, hfnop, hfnar, _⟩ := hv.node_get f.toNat hfLt
                          sym =>
                            fcall hRd32
                            ftactic =>
                              have hopEq : (rd32Bv64 probBytes
                                  (nodeOff + fBv * 16 + 8).toNat &&& 65535#64).toNat =
                                  fn.op.toNat := by
                                have ho : (nodeOff + fBv * 16 + 8).toNat =
                                    prob.hdr.layout.nodeOff + 16 * f.toNat + 8 := by bv_omega
                                rw [rd32Bv64_and_65535_toNat, ho, ← hfnop]
                              have harEq : (rd32Bv64 probBytes
                                  (nodeOff + fBv * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                                  fn.ar.toUInt16.toNat := by
                                have ho : (nodeOff + fBv * 16 + 8).toNat =
                                    prob.hdr.layout.nodeOff + 16 * f.toNat + 8 := by bv_omega
                                rw [rd32Bv64_shr16_toNat, ho, ← hfnar]
                              generalize hgw :
                                rd32Bv64 probBytes (nodeOff + fBv * 16 + 8).toNat = w2Bv
                              rw [hgw] at hopEq harEq; clear hgw
                              sym =>
                                fsteps_nogrp
                                · tactic => exact hret0
                                · tactic => exact hret0
                                · ftactic =>
                                    have hoX : fn.op = NodeOp.xor.toUInt16 :=
                                      u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                                    have haX : fn.ar = .inline2 :=
                                      arityCode_eq_inline2_of_shr16 harEq (by assumption)
                                    sym =>
                                      fcall hRd32
                                      fsteps_nogrp
                                      fcall hRd32
                                      ftactic =>
                                        have hpEq : (rd32Bv64 probBytes
                                            (nodeOff + fBv * 16).toNat).toNat = fn.a0.toNat := by
                                          have ho : (nodeOff + fBv * 16).toNat =
                                              prob.hdr.layout.nodeOff + 16 * f.toNat := by bv_omega
                                          rw [rd32Bv64_toNat, ho, ← hfn0]
                                        have hqEq : (rd32Bv64 probBytes
                                            (nodeOff + fBv * 16 + 4).toNat).toNat =
                                            fn.a1.toNat := by
                                          have ho : (nodeOff + fBv * 16 + 4).toNat =
                                              prob.hdr.layout.nodeOff + 16 * f.toNat + 4 := by
                                            bv_omega
                                          rw [rd32Bv64_toNat, ho, ← hfn1]
                                        generalize hgp :
                                          rd32Bv64 probBytes (nodeOff + fBv * 16).toNat = pBv
                                        generalize hgq :
                                          rd32Bv64 probBytes (nodeOff + fBv * 16 + 4).toNat = qBv
                                        rw [hgp] at hpEq; rw [hgq] at hqEq; clear hgp hgq
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => -- `0x4B` (`cnfXorPos1`)
                                              have hopc : opc.toNat = 0x004B := by bv_omega
                                              refine wp_ret_val_grp fun _ _ => ?_
                                              sym =>
                                                fsteps_nogrp
                                                · tactic =>
                                                    have hq2 :=
                                                      bv64_shr32_eq_toNat (by assumption)
                                                    refine finish_3lit hwf htyp (by omega)
                                                      (by omega) ?_ hQ
                                                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                                      ⟨by simp [StepOp.toUInt16]; omega,
                                                       by simp [StepOp.toUInt16]; omega,
                                                       f, fn, hfLink, hfn, hoX, haX, Or.inl
                                                         ⟨by simp [StepOp.toUInt16, hopc],
                                                          u32_eq_of_toNat (by bv_omega),
                                                          u32_eq_of_toNat (by omega)⟩⟩))))
                                                · tactic => exact hret0
                                                · tactic => exact hret0
                                          · ftactic => -- `0x4C` (`cnfXorPos2`)
                                              have hopc : opc.toNat = 0x004C := by bv_omega
                                              refine wp_ret_val_grp fun _ _ => ?_
                                              sym =>
                                                fcall hMatchNot
                                                rename_i rc1 _ hrc1Ok
                                                fsteps_nogrp
                                                · ftactic =>
                                                    obtain ⟨n1, hn1, ho1, ha1, he1⟩ :=
                                                      hrc1Ok (by assumption)
                                                    sym =>
                                                      fcall hMatchNot
                                                      rename_i rc2 _ hrc2Ok
                                                      fsteps_nogrp
                                                      · tactic =>
                                                          obtain ⟨n2, hn2, ho2, ha2, he2⟩ :=
                                                            hrc2Ok (by assumption)
                                                          refine finish_3lit hwf htyp (by omega)
                                                            (by omega) ?_ hQ
                                                          have hxLo :
                                                              StepOp.cnfXorPos1.toUInt16.toNat ≤
                                                                opc.toNat := by
                                                            simp [StepOp.toUInt16]; omega
                                                          exact Or.inr (Or.inr (Or.inr (Or.inr
                                                            (Or.inl ⟨hxLo,
                                                             by simp [StepOp.toUInt16]; omega,
                                                             f, fn, hfLink, hfn, hoX, haX,
                                                             Or.inr (Or.inl
                                                               ⟨by simp [StepOp.toUInt16, hopc],
                                                                n1, n2, by rwa [hL1Eq, ← hl1v],
                                                                ho1, ha1,
                                                                u32_eq_of_toNat (by omega),
                                                                by rwa [hL2Eq, ← hl2v], ho2, ha2,
                                                                u32_eq_of_toNat (by omega)⟩)⟩))))
                                                      · tactic => exact hret0
                                                · tactic => exact hret0
                                          · ftactic => -- `0x4D` (`cnfXorNeg1`)
                                              have hopc : opc.toNat = 0x004D := by bv_omega
                                              refine wp_ret_val_grp fun _ _ => ?_
                                              sym =>
                                                fcall hMatchNot
                                                rename_i rc1 _ hrc1Ok
                                                fsteps_nogrp
                                                · tactic =>
                                                    obtain ⟨n1, hn1, ho1, ha1, he1⟩ :=
                                                      hrc1Ok (by assumption)
                                                    have hq2 :=
                                                      bv64_shr32_eq_toNat (by assumption)
                                                    refine finish_3lit hwf htyp (by omega)
                                                      (by omega) ?_ hQ
                                                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                                      ⟨by simp [StepOp.toUInt16]; omega,
                                                       by simp [StepOp.toUInt16]; omega,
                                                       f, fn, hfLink, hfn, hoX, haX,
                                                       Or.inr (Or.inr (Or.inl
                                                         ⟨by simp [StepOp.toUInt16, hopc],
                                                          n1, by rwa [hL1Eq, ← hl1v], ho1, ha1,
                                                          u32_eq_of_toNat (by omega),
                                                          u32_eq_of_toNat (by omega)⟩))⟩))))
                                                · tactic => exact hret0
                                                · tactic => exact hret0
                                          · ftactic => -- `0x4E` (`cnfXorNeg2`)
                                              have hopc : opc.toNat = 0x004E := by bv_omega
                                              refine wp_ret_val_grp fun _ _ => ?_
                                              sym =>
                                                fsteps_nogrp
                                                · fcall hMatchNot
                                                  rename_i rc2 _ hrc2Ok
                                                  fsteps_nogrp
                                                  · tactic =>
                                                      obtain ⟨n2, hn2, ho2, ha2, he2⟩ :=
                                                        hrc2Ok (by assumption)
                                                      refine finish_3lit hwf htyp (by omega)
                                                        (by omega) ?_ hQ
                                                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                                        ⟨by simp [StepOp.toUInt16]; omega,
                                                         by simp [StepOp.toUInt16]; omega,
                                                         f, fn, hfLink, hfn, hoX, haX,
                                                         Or.inr (Or.inr (Or.inr
                                                           ⟨by simp [StepOp.toUInt16, hopc],
                                                            u32_eq_of_toNat (by bv_omega), n2,
                                                            by rwa [hL2Eq, ← hl2v], ho2, ha2,
                                                            u32_eq_of_toNat (by omega)⟩))⟩))))
                                                  · tactic => exact hret0
                                                · tactic => exact hret0
                  · sym =>
                      fsteps_nogrp
                      · fcall hUnwrap
                        rename_i r hrOk
                        fsteps_nogrp
                        tactic =>
                          unfold XorJoinF
                          intro hne
                          obtain ⟨n0, hn0, ho0, ha0, hrEq, hrLt⟩ := hrOk hne
                          have hle : opc.toNat ≤ 0x004C := by
                            rcases hip with ⟨_, h⟩ | ⟨h0, _⟩
                            · exact h
                            · exfalso; bv_omega
                          refine ⟨n0.a0, hrEq.symm, hrLt, ?_⟩
                          have hcond : opc.toNat ≤ StepOp.cnfXorPos2.toUInt16.toNat := by
                            simp [StepOp.toUInt16]; omega
                          simp only [hcond, ↓reduceIte]
                          exact ⟨n0, by rwa [hL0Eq], ho0, ha0, rfl⟩
                      · tactic =>
                          unfold XorJoinF
                          intro _
                          have hgt : 0x004C < opc.toNat := by
                            rcases hip with ⟨h1, _⟩ | ⟨_, h⟩
                            · exfalso; bv_omega
                            · exact h
                          refine ⟨UInt32.ofNat l0.toNat, hL0Eq, by omega, ?_⟩
                          simp [StepOp.toUInt16, show ¬ opc.toNat ≤ 0x004C by omega]
                · sym =>
                    fsteps_nogrp
                    · tactic => exact Or.inl ⟨rfl, by bv_omega⟩
                    · tactic => exact Or.inr ⟨rfl, by bv_omega⟩
          · sym => fsteps_nogrp; all_goals tactic => exact trivial

private theorem sc_check_tseitin_3lit_ite (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hMatchNot : Γ.Has "sc_match_not" scMatchNotSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {probPtr nodeOff poolOff opc l0 l12 : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hl0 : l0.toNat < prob.nodes.size)
    (hl1 : l12.toNat % 2 ^ 32 < prob.nodes.size)
    (hl2 : l12.toNat / 2 ^ 32 < prob.nodes.size)
    (hl0Bool : ∃ sn : NodeRec, prob.nodes[l0.toNat]? = some sn ∧
      ∃ ssr : SortRec, prob.sorts[sn.sortId.toNat]? = some ssr ∧ ssr.kind = .bool)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
        isTseitinStepOp op = true ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ (ps : List Prop) (p q r : Prop), TseitinRuleProp op ps p q r →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat l0.toNat) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat % 2 ^ 32)) ∨
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat (l12.toNat / 2 ^ 32))) →
      Q (rc, ()) mem)
    (hLo : 0x004F ≤ opc.toNat) (hHi : opc.toNat ≤ 0x0054) :
    Func.wp Γ sc_check_tseitin_3lit_body
      (probPtr, nodeOff, poolOff, opc, l0, l12, ()) mem Q X := by
  unfold Func.wp sc_check_tseitin_3lit_body
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  have hnnLt := hv.nNodes_lt
  have hL0Eq : (UInt32.ofNat l0.toNat).toNat = l0.toNat := u32_ofNat_toNat (by omega)
  have hL1Eq : (UInt32.ofNat (l12.toNat % 2 ^ 32)).toNat = l12.toNat % 2 ^ 32 :=
    u32_ofNat_toNat (by omega)
  have hL2Eq : (UInt32.ofNat (l12.toNat / 2 ^ 32)).toNat = l12.toNat / 2 ^ 32 :=
    u32_ofNat_toNat (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      have hl1v : (l12 &&& 0xFFFFFFFF#64).toNat = l12.toNat % 2 ^ 32 := bv64_and_u32_toNat l12
      have hl2v : (l12 >>> (32 : BitVec 64)).toNat = l12.toNat / 2 ^ 32 := bv64_shr32_toNat l12
      generalize hg1 : l12 &&& 0xFFFFFFFF#64 = l1Bv; rw [hg1] at hl1v; clear hg1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ _ => ?_)
          · refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ _ => ?_)
            · sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_grp_mem
                    (fun (ip, ()) => (ip = 1#64 ∧ opc.toNat ≤ 0x0051) ∨
                      (ip = 0#64 ∧ 0x0051 < opc.toNat))
                    (fun (ip, ()) hip => ?_) (fun _ _ => ?_)
                  · refine wp_join_grp_mem
                      (fun (fBv, ()) => IteJoinF prob opc l0 fBv)
                      (fun (fBv, ()) hf => ?_) (fun _ _ => ?_)
                    · sym =>
                        fsteps_nogrp
                        · tactic => exact hret0
                        · ftactic =>
                            obtain ⟨f, hfEq, hfLt, ⟨fn', sr, hfn', hsr, hbool⟩, hfLink⟩ :=
                              hf (by assumption)
                            obtain ⟨fn, hfn, hfn0, hfn1, hfnop, hfnar, _⟩ :=
                              hv.node_get f.toNat hfLt
                            have heqFn : fn' = fn := Option.some.inj (hfn'.symm.trans hfn)
                            subst fn'
                            sym =>
                              fcall hRd32
                              ftactic =>
                                have hopEq : (rd32Bv64 probBytes
                                    (nodeOff + fBv * 16 + 8).toNat &&& 65535#64).toNat =
                                    fn.op.toNat := by
                                  have ho : (nodeOff + fBv * 16 + 8).toNat =
                                      prob.hdr.layout.nodeOff + 16 * f.toNat + 8 := by bv_omega
                                  rw [rd32Bv64_and_65535_toNat, ho, ← hfnop]
                                have harEq : (rd32Bv64 probBytes
                                    (nodeOff + fBv * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                                    fn.ar.toUInt16.toNat := by
                                  have ho : (nodeOff + fBv * 16 + 8).toNat =
                                      prob.hdr.layout.nodeOff + 16 * f.toNat + 8 := by bv_omega
                                  rw [rd32Bv64_shr16_toNat, ho, ← hfnar]
                                generalize hgw :
                                  rd32Bv64 probBytes (nodeOff + fBv * 16 + 8).toNat = w2Bv
                                rw [hgw] at hopEq harEq; clear hgw
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact hret0
                                  · tactic => exact hret0
                                  · ftactic =>
                                      have hoIt : fn.op = NodeOp.ite.toUInt16 :=
                                        u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                                      have haIt : fn.ar = .pooled :=
                                        arityCode_eq_pooled_of_shr16 harEq (by assumption)
                                      have hpb := pool_bound_of_typed_pooled_r2 htyp hfLt hfn haIt
                                      sym =>
                                        fcall hRd32
                                        ftactic =>
                                          have ha1Eq : (rd32Bv64 probBytes
                                              (nodeOff + fBv * 16 + 4).toNat).toNat =
                                              fn.a1.toNat := by
                                            have ho : (nodeOff + fBv * 16 + 4).toNat =
                                                prob.hdr.layout.nodeOff + 16 * f.toNat + 4 := by
                                              bv_omega
                                            rw [rd32Bv64_toNat, ho, ← hfn1]
                                          generalize hg :
                                            rd32Bv64 probBytes (nodeOff + fBv * 16 + 4).toNat = a1Bv
                                          rw [hg] at ha1Eq; clear hg
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => exact hret0
                                            · ftactic =>
                                                have ha3 : fn.a1.toNat = 3 := by bv_omega
                                                have hpc := hv.pool_get fn.a0.toNat (by omega)
                                                have hpt := hv.pool_get (fn.a0.toNat + 1) (by omega)
                                                have hpe := hv.pool_get (fn.a0.toNat + 2) (by omega)
                                                sym =>
                                                  fcall hRd32
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    have hpoEq : (rd32Bv64 probBytes
                                                        (nodeOff + fBv * 16).toNat).toNat =
                                                        fn.a0.toNat := by
                                                      have ho : (nodeOff + fBv * 16).toNat =
                                                          prob.hdr.layout.nodeOff + 16 * f.toNat :=
                                                        by bv_omega
                                                      rw [rd32Bv64_toNat, ho, ← hfn0]
                                                    generalize hgp : rd32Bv64 probBytes
                                                      (nodeOff + fBv * 16).toNat = poBv
                                                    rw [hgp] at hpoEq; clear hgp
                                                    sym =>
                                                      fcall hRd32
                                                      fsteps_nogrp
                                                      fcall hRd32
                                                      fsteps_nogrp
                                                      fcall hRd32
                                                      ftactic =>
                                                        have hcEq : (rd32Bv64 probBytes
                                                            (poolOff + poBv * 4).toNat).toNat =
                                                            (rd32Bs probBytes
                                                              (prob.hdr.layout.poolOff +
                                                                4 * fn.a0.toNat)).toNat := by
                                                          have ho : (poolOff + poBv * 4).toNat =
                                                              prob.hdr.layout.poolOff +
                                                                4 * fn.a0.toNat := by bv_omega
                                                          rw [rd32Bv64_toNat, ho]
                                                        have htEq : (rd32Bv64 probBytes
                                                            (poolOff + (poBv + 1) *
                                                              4).toNat).toNat =
                                                            (rd32Bs probBytes
                                                              (prob.hdr.layout.poolOff +
                                                                4 * (fn.a0.toNat + 1))).toNat := by
                                                          have ho : (poolOff +
                                                              (poBv + 1) * 4).toNat =
                                                              prob.hdr.layout.poolOff +
                                                                4 * (fn.a0.toNat + 1) := by bv_omega
                                                          rw [rd32Bv64_toNat, ho]
                                                        have heEq : (rd32Bv64 probBytes
                                                            (poolOff + (poBv + 2) *
                                                              4).toNat).toNat =
                                                            (rd32Bs probBytes
                                                              (prob.hdr.layout.poolOff +
                                                                4 * (fn.a0.toNat + 2))).toNat := by
                                                          have ho : (poolOff +
                                                              (poBv + 2) * 4).toNat =
                                                              prob.hdr.layout.poolOff +
                                                                4 * (fn.a0.toNat + 2) := by bv_omega
                                                          rw [rd32Bv64_toNat, ho]
                                                        generalize hgc :
                                                          rd32Bv64 probBytes
                                                            (poolOff + poBv * 4).toNat = cBv
                                                        generalize hgt :
                                                          rd32Bv64 probBytes
                                                            (poolOff + (poBv + 1) * 4).toNat = tBv
                                                        generalize hge :
                                                          rd32Bv64 probBytes
                                                            (poolOff + (poBv + 2) * 4).toNat = eBv
                                                        rw [hgc] at hcEq; rw [hgt] at htEq
                                                        rw [hge] at heEq; clear hgc hgt hge
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic => -- `0x4F` (`cnfItePos1`)
                                                              have hopc : opc.toNat = 0x004F := by
                                                                bv_omega
                                                              refine wp_ret_val_grp fun _ _ => ?_
                                                              sym =>
                                                                fcall hMatchNot
                                                                rename_i rc1 _ hrc1Ok
                                                                fsteps_nogrp
                                                                · tactic =>
                                                                    obtain ⟨n1, hn1, ho1, ha1,
                                                                      he1⟩ := hrc1Ok (by assumption)
                                                                    have ht2 := bv64_shr32_eq_toNat
                                                                      (by assumption)
                                                                    exact finish_3lit_ite hwf htyp
                                                                      hLo hHi hfLink hfn hoIt haIt
                                                                      ha3 hsr hbool hpc hpt hpe
                                                                      (Or.inl ⟨by simp
                                                                        [StepOp.toUInt16, hopc],
                                                                        n1, by rwa [hL1Eq, ← hl1v],
                                                                        ho1, ha1,
                                                                        u32_eq_of_toNat (by omega),
                                                                        u32_eq_of_toNat
                                                                          (by omega)⟩) hQ
                                                                · tactic => exact hret0
                                                                · tactic => exact hret0
                                                          · ftactic => -- `0x50` (`cnfItePos2`)
                                                              have hopc : opc.toNat = 0x0050 := by
                                                                bv_omega
                                                              refine wp_ret_val_grp fun _ _ => ?_
                                                              sym =>
                                                                fsteps_nogrp
                                                                · tactic =>
                                                                    have he2 := bv64_shr32_eq_toNat
                                                                      (by assumption)
                                                                    exact finish_3lit_ite hwf htyp
                                                                      hLo hHi hfLink hfn hoIt haIt
                                                                      ha3 hsr hbool hpc hpt hpe
                                                                      (Or.inr (Or.inl ⟨by simp
                                                                        [StepOp.toUInt16, hopc],
                                                                        u32_eq_of_toNat
                                                                          (by bv_omega),
                                                                        u32_eq_of_toNat
                                                                          (by omega)⟩)) hQ
                                                                · tactic => exact hret0
                                                                · tactic => exact hret0
                                                          · ftactic => -- `0x51` (`cnfItePos3`)
                                                              have hopc : opc.toNat = 0x0051 := by
                                                                bv_omega
                                                              refine wp_ret_val_grp fun _ _ => ?_
                                                              sym =>
                                                                fsteps_nogrp
                                                                · tactic =>
                                                                    have he2 := bv64_shr32_eq_toNat
                                                                      (by assumption)
                                                                    exact finish_3lit_ite hwf htyp
                                                                      hLo hHi hfLink hfn hoIt haIt
                                                                      ha3 hsr hbool hpc hpt hpe
                                                                      (Or.inr (Or.inr (Or.inl
                                                                        ⟨by simp [StepOp.toUInt16,
                                                                          hopc],
                                                                         u32_eq_of_toNat
                                                                          (by bv_omega),
                                                                         u32_eq_of_toNat
                                                                          (by omega)⟩))) hQ
                                                                · tactic => exact hret0
                                                                · tactic => exact hret0
                                                          · ftactic => -- `0x52` (`cnfIteNeg1`)
                                                              have hopc : opc.toNat = 0x0052 := by
                                                                bv_omega
                                                              refine wp_ret_val_grp fun _ _ => ?_
                                                              sym =>
                                                                fcall hMatchNot
                                                                rename_i rc1 _ hrc1Ok
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    obtain ⟨n1, hn1, ho1, ha1,
                                                                      he1⟩ := hrc1Ok (by assumption)
                                                                    sym =>
                                                                      fcall hMatchNot
                                                                      rename_i rc2 _ hrc2Ok
                                                                      fsteps_nogrp
                                                                      · tactic =>
                                                                          obtain ⟨n2, hn2, ho2, ha2,
                                                                            he2⟩ :=
                                                                            hrc2Ok (by assumption)
                                                                          exact finish_3lit_ite hwf
                                                                            htyp hLo hHi hfLink hfn
                                                                            hoIt haIt ha3 hsr hbool
                                                                            hpc hpt hpe
                                                                            (Or.inr (Or.inr (Or.inr
                                                                              (Or.inl ⟨by simp
                                                                                [StepOp.toUInt16,
                                                                                 hopc],
                                                                                n1, n2,
                                                                                by rwa [hL1Eq,
                                                                                  ← hl1v],
                                                                                ho1, ha1,
                                                                                u32_eq_of_toNat
                                                                                  (by omega),
                                                                                by rwa [hL2Eq,
                                                                                  ← hl2v],
                                                                                ho2, ha2,
                                                                                u32_eq_of_toNat
                                                                                  (by omega)⟩)))) hQ
                                                                      · tactic => exact hret0
                                                                · tactic => exact hret0
                                                          · ftactic => -- `0x53` (`cnfIteNeg2`)
                                                              have hopc : opc.toNat = 0x0053 := by
                                                                bv_omega
                                                              refine wp_ret_val_grp fun _ _ => ?_
                                                              sym =>
                                                                fsteps_nogrp
                                                                · fcall hMatchNot
                                                                  rename_i rc2 _ hrc2Ok
                                                                  fsteps_nogrp
                                                                  · tactic =>
                                                                      obtain ⟨n2, hn2, ho2, ha2,
                                                                        he2⟩ :=
                                                                        hrc2Ok (by assumption)
                                                                      exact finish_3lit_ite hwf htyp
                                                                        hLo hHi hfLink hfn hoIt haIt
                                                                        ha3 hsr hbool hpc hpt hpe
                                                                        (Or.inr (Or.inr (Or.inr
                                                                          (Or.inr (Or.inl ⟨by simp
                                                                            [StepOp.toUInt16, hopc],
                                                                            u32_eq_of_toNat
                                                                              (by bv_omega),
                                                                            n2, by rwa [hL2Eq,
                                                                              ← hl2v],
                                                                            ho2, ha2,
                                                                            u32_eq_of_toNat
                                                                              (by omega)⟩))))) hQ
                                                                  · tactic => exact hret0
                                                                · tactic => exact hret0
                                                          · ftactic => -- `0x54` (`cnfIteNeg3`)
                                                              have hopc : opc.toNat = 0x0054 := by
                                                                bv_omega
                                                              refine wp_ret_val_grp fun _ _ => ?_
                                                              sym =>
                                                                fcall hMatchNot
                                                                rename_i rc1 _ hrc1Ok
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    obtain ⟨n1, hn1, ho1, ha1,
                                                                      he1⟩ := hrc1Ok (by assumption)
                                                                    sym =>
                                                                      fcall hMatchNot
                                                                      rename_i rc2 _ hrc2Ok
                                                                      fsteps_nogrp
                                                                      · tactic =>
                                                                          obtain ⟨n2, hn2, ho2, ha2,
                                                                            he2⟩ :=
                                                                            hrc2Ok (by assumption)
                                                                          exact finish_3lit_ite hwf
                                                                            htyp hLo hHi hfLink hfn
                                                                            hoIt haIt ha3 hsr hbool
                                                                            hpc hpt hpe
                                                                            (Or.inr (Or.inr (Or.inr
                                                                              (Or.inr (Or.inr
                                                                                ⟨by simp
                                                                                  [StepOp.toUInt16,
                                                                                   hopc],
                                                                                 n1, n2,
                                                                                 by rwa [hL1Eq,
                                                                                   ← hl1v],
                                                                                 ho1, ha1,
                                                                                 u32_eq_of_toNat
                                                                                   (by omega),
                                                                                 by rwa [hL2Eq,
                                                                                   ← hl2v],
                                                                                 ho2, ha2,
                                                                                 u32_eq_of_toNat
                                                                                   (by omega)⟩)))))
                                                                            hQ
                                                                      · tactic => exact hret0
                                                                · tactic => exact hret0
                    · sym =>
                        fsteps_nogrp
                        · fcall hUnwrap
                          rename_i r hrOk
                          fsteps_nogrp
                          tactic =>
                            unfold IteJoinF
                            intro hne
                            obtain ⟨n0, hn0, ho0, ha0, hrEq, hrLt⟩ := hrOk hne
                            have hle : opc.toNat ≤ 0x0051 := by
                              rcases hip with ⟨_, h⟩ | ⟨h0, _⟩
                              · exact h
                              · exfalso; bv_omega
                            have hfb := prob_child_bool_of_not htyp
                              (by rwa [← hL0Eq] at hn0) ho0 ha0 rfl
                            refine ⟨n0.a0, hrEq.symm, hrLt, hfb, ?_⟩
                            have hcond : opc.toNat ≤ StepOp.cnfItePos3.toUInt16.toNat := by
                              simp [StepOp.toUInt16]; omega
                            simp only [hcond, ↓reduceIte]
                            exact ⟨n0, by rwa [hL0Eq], ho0, ha0, rfl⟩
                        · tactic =>
                            unfold IteJoinF
                            intro _
                            have hgt : 0x0051 < opc.toNat := by
                              rcases hip with ⟨h1, _⟩ | ⟨_, h⟩
                              · exfalso; bv_omega
                              · exact h
                            obtain ⟨sn, hsn, ssr, hssr, hsb⟩ := hl0Bool
                            refine ⟨UInt32.ofNat l0.toNat, hL0Eq, by omega,
                              ⟨sn, ssr, by rwa [hL0Eq], hssr, hsb⟩, ?_⟩
                            simp [StepOp.toUInt16, show ¬ opc.toNat ≤ 0x0051 by omega]
                  · sym =>
                      fsteps_nogrp
                      · tactic => exact Or.inl ⟨rfl, by bv_omega⟩
                      · tactic => exact Or.inr ⟨rfl, by bv_omega⟩
            · sym => fsteps_nogrp; all_goals tactic => exact trivial
          · sym => fsteps_nogrp; all_goals tactic => exact trivial

private theorem sc_check_tseitin_3lit_other (Γ : Env)
    {probPtr nodeOff poolOff opc l0 l12 : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hret0 : Q (0, ()) mem) (hGt : 0x0054 < opc.toNat) :
    Func.wp Γ sc_check_tseitin_3lit_body
      (probPtr, nodeOff, poolOff, opc, l0, l12, ()) mem Q X := by
  unfold Func.wp sc_check_tseitin_3lit_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ _ => ?_)
      · refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ _ => ?_)
        · sym => fsteps_nogrp
        · sym => fsteps_nogrp; all_goals tactic => exact trivial
      · sym => fsteps_nogrp; all_goals tactic => exact trivial

/-- `sc_check_tseitin_3lit` satisfies `scCheckTseitin3LitSpec`. -/
theorem sc_check_tseitin_3lit_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hMatchNot : Γ.Has "sc_match_not" scMatchNotSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec) :
    ∀ xs m Q X, scCheckTseitin3LitSpec xs m Q X →
      Func.wp Γ sc_check_tseitin_3lit_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, opc, l0, l12, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnode, hpool, hl0, hl1, hl2, hl0Bool, hQ⟩
  by_cases h1 : opc.toNat ≤ 0x0046
  · exact sc_check_tseitin_3lit_basic Γ hRd32 hMatchNot hUnwrap hm hprob hwf htyp hnode
      hl0 hl1 hl2 hQ h1
  · by_cases h2 : opc.toNat ≤ 0x004A
    · exact sc_check_tseitin_3lit_eqv Γ hRd32 hProbSec hMatchNot hUnwrap hm hprob hwf htyp
        hnode hl0 hl1 hl2 hQ (by omega) h2
    · by_cases h3 : opc.toNat ≤ 0x004E
      · exact sc_check_tseitin_3lit_xor Γ hRd32 hMatchNot hUnwrap hm hprob hwf htyp hnode
          hl0 hl1 hl2 hQ (by omega) h3
      · by_cases h4 : opc.toNat ≤ 0x0054
        · exact sc_check_tseitin_3lit_ite Γ hRd32 hMatchNot hUnwrap hm hprob hwf htyp hnode
            hpool hl0 hl1 hl2 hl0Bool hQ (by omega) h4
        · exact sc_check_tseitin_3lit_other Γ
            (hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))) (by omega)

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
