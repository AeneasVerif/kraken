/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireView
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: Tseitin Core Helpers (`HelpersRules1`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the 6 core
propositional/Tseitin helpers in `Sundance/Check/Rules.lean`:
- `sc_match_not` (`scMatchNotSpec`)
- `sc_unwrap_not` (`scUnwrapNotSpec`)
- `sc_is_fact_proven` (`scIsFactProvenSpec`)
- `sc_child_in_op` (`scChildInOpSpec`)
- `sc_check_tseitin_2lit` (`scCheckTseitin2LitSpec`)
- `sc_check_tseitin_nary` (`scCheckTseitinNarySpec`)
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

private theorem pool_bound_of_typed_pooled {prob : SundanceProb} (htyp : ProbTyped prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size)
    (hn : prob.nodes[id]? = some n) (har : n.ar = .pooled) :
    n.a0.toNat + n.a1.toNat ≤ prob.pool.size := by
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 id hid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  exact hbody.1

private theorem pooled_child_lt_of_or {prob : SundanceProb} (hwf : ProbDagWf prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size) (hn : prob.nodes[id]? = some n)
    (hop : n.op = NodeOp.or.toUInt16) (har : n.ar = .pooled)
    (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size) {k : Nat} (hk : k < n.a1.toNat)
    {pk : UInt32} (hpk : prob.pool[n.a0.toNat + k]? = some pk) : pk.toNat < id := by
  apply (hwf.1.2 id hid n hn).2.2 pk.toNat
  unfold dagNodeChildIds; rw [har, hop, NodeOp.ofUInt16?_toUInt16]
  simp only [probToDag, List.mem_map]; refine ⟨pk, ?_, rfl⟩
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  refine ⟨k, by simp only [Array.size_extract]; omega, ?_⟩
  rw [Array.getElem_extract]
  have hlt : n.a0.toNat + k < prob.pool.size := by omega
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hpk; exact hpk

/-- `sc_match_not` satisfies `scMatchNotSpec`. -/
theorem sc_match_not_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scMatchNotSpec xs m Q X → Func.wp Γ sc_match_not_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, tid, inner, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hnode, htid, hQ⟩
  unfold Func.wp sc_match_not_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, _, hnop, hnar, _⟩ := hv.node_get tid.toNat htid
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have ha0Eq : (rd32Bv64 probBytes (nodeOff + tid * 16).toNat).toNat = n.a0.toNat := by
        have ho : (nodeOff + tid * 16).toNat = prob.hdr.layout.nodeOff + 16 * tid.toNat := by
          bv_omega
        rw [rd32Bv64_toNat, ho, ← hna0]
      have hopEq : (rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat &&& 65535#64).toNat =
          n.op.toNat := by
        have ho : (nodeOff + tid * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * tid.toNat + 8 := by bv_omega
        rw [rd32Bv64_and_65535_toNat, ho, ← hnop]
      have harEq : (rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat >>>
          (16 : BitVec 64)).toNat = n.ar.toUInt16.toNat := by
        have ho : (nodeOff + tid * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * tid.toNat + 8 := by bv_omega
        rw [rd32Bv64_shr16_toNat, ho, ← hnar]
      generalize hg0 : rd32Bv64 probBytes (nodeOff + tid * 16).toNat = a0Bv
      generalize hg2 : rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat = w2Bv
      rw [hg0] at ha0Eq; rw [hg2] at hopEq harEq; clear hg0 hg2
      sym =>
        fsteps_nogrp
        · tactic =>
            refine hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, ?_, ?_, by bv_omega⟩
            · exact u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
            · exact arityCode_eq_inline1_of_shr16 harEq (by assumption)
        · tactic => exact hret0
        · tactic => exact hret0
        · tactic => exact hret0

/-- `sc_unwrap_not` satisfies `scUnwrapNotSpec`. -/
theorem sc_unwrap_not_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scUnwrapNotSpec xs m Q X → Func.wp Γ sc_unwrap_not_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, tid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, hnode, htid, hQ⟩
  unfold Func.wp sc_unwrap_not_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, _, hnop, hnar, _⟩ := hv.node_get tid.toNat htid
  have hretN : Q (0xFFFFFFFF#64, ()) mem := hQ 0xFFFFFFFF#64 (fun h => absurd rfl h)
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have hopEq : (rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat &&& 65535#64).toNat =
          n.op.toNat := by
        have ho : (nodeOff + tid * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * tid.toNat + 8 := by bv_omega
        rw [rd32Bv64_and_65535_toNat, ho, ← hnop]
      have harEq : (rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat >>>
          (16 : BitVec 64)).toNat = n.ar.toUInt16.toNat := by
        have ho : (nodeOff + tid * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * tid.toNat + 8 := by bv_omega
        rw [rd32Bv64_shr16_toNat, ho, ← hnar]
      generalize hg2 : rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat = w2Bv
      rw [hg2] at hopEq harEq; clear hg2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hopN : n.op = NodeOp.not.toUInt16 :=
              u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
            have har1 : n.ar = .inline1 := arityCode_eq_inline1_of_shr16 harEq (by assumption)
            have ha0lt : n.a0.toNat < tid.toNat :=
              (hwf.1.2 tid.toNat htid n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har1])
            sym =>
              fcall hRd32
              fsteps_nogrp
              tactic =>
                refine hQ _ fun _ => ⟨n, hn, hopN, har1, ?_, by omega⟩
                have ho : (nodeOff + tid * 16).toNat =
                    prob.hdr.layout.nodeOff + 16 * tid.toNat := by bv_omega
                rw [rd32Bv64_toNat, ho, ← hna0]
        · tactic => exact hretN
        · tactic => exact hretN

/-- `sc_is_fact_proven` satisfies `scIsFactProvenSpec`. -/
theorem sc_is_fact_proven_wp (Γ : Env) :
    ∀ xs m Q X, scIsFactProvenSpec xs m Q X → Func.wp Γ sc_is_fact_proven_body xs m Q X := by
  rintro ⟨factsPtr, stepIdx, tid, ⟨⟩⟩ mem Q X ⟨factTerms, R, hm, hstepLe, hlenLt, hQ⟩
  unfold Func.wp sc_is_fact_proven_body
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    · tactic => exact hret0
    · ftactic =>
        have htidNe : tid ≠ 0xFFFFFFFF#64 := by assumption
        refine wp_loop_inv (ts := [i64])
          (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ stepIdx.toNat)
          (fun (k, ()) _ => stepIdx.toNat - k.toNat)
          (fun Jl hJl => ?_) (fun Jl (k, ()) ml hinv ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨rfl, Nat.zero_le _⟩
        · rcases hinv with ⟨rfl, hkLe⟩
          dsimp only [Blocks.get]
          sym =>
            fsteps_nogrp
            · tactic =>
                have hkLt : k.toNat < stepIdx.toNat := by bv_omega
                have hidx : k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = k.toNat := by omega
                have hraw : (factTerms.getD k.toNat 0xFFFFFFFF#32).toNat = tid.toNat := by
                  have h1 : BitVec.setWidth 64
                      factTerms[k.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] = tid := by assumption
                  have h2 := congrArg BitVec.toNat h1
                  simp only [BitVec.toNat_setWidth, hidx] at h2
                  rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at h2
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                  simpa only [Option.getD_some] using h2
                refine hQ 1#64 (Or.inr rfl) fun _ => ⟨htidNe, k.toNat, hkLt, ?_, hraw⟩
                intro hFF
                exact htidNe (BitVec.eq_of_toNat_eq (by rw [← hraw, hFF]; rfl))
            · tactic => bv_omega
            · tactic => exact ⟨rfl, by bv_omega⟩
            · tactic => exact hret0

/-- `sc_child_in_op` satisfies `scChildInOpSpec`. -/
theorem sc_child_in_op_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scChildInOpSpec xs m Q X → Func.wp Γ sc_child_in_op_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, parentTid, wantOp, childTid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, _hwf, htyp, hnode, hpool, hpar, hQ⟩
  unfold Func.wp sc_child_in_op_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, hna1, hnop, hnar, _⟩ := hv.node_get parentTid.toNat hpar
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have ha0Eq : (rd32Bv64 probBytes (nodeOff + parentTid * 16).toNat).toNat = n.a0.toNat := by
        have ho : (nodeOff + parentTid * 16).toNat =
            prob.hdr.layout.nodeOff + 16 * parentTid.toNat := by bv_omega
        rw [rd32Bv64_toNat, ho, ← hna0]
      have ha1Eq : (rd32Bv64 probBytes (nodeOff + parentTid * 16 + 4).toNat).toNat =
          n.a1.toNat := by
        have ho : (nodeOff + parentTid * 16 + 4).toNat =
            prob.hdr.layout.nodeOff + 16 * parentTid.toNat + 4 := by bv_omega
        rw [rd32Bv64_toNat, ho, ← hna1]
      have hopEq : (rd32Bv64 probBytes (nodeOff + parentTid * 16 + 8).toNat &&& 65535#64).toNat =
          n.op.toNat := by
        have ho : (nodeOff + parentTid * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * parentTid.toNat + 8 := by bv_omega
        rw [rd32Bv64_and_65535_toNat, ho, ← hnop]
      have harEq : (rd32Bv64 probBytes
          (nodeOff + parentTid * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
          n.ar.toUInt16.toNat := by
        have ho : (nodeOff + parentTid * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * parentTid.toNat + 8 := by bv_omega
        rw [rd32Bv64_shr16_toNat, ho, ← hnar]
      generalize hg0 : rd32Bv64 probBytes (nodeOff + parentTid * 16).toNat = a0Bv
      generalize hg1 : rd32Bv64 probBytes (nodeOff + parentTid * 16 + 4).toNat = a1Bv
      generalize hg2 : rd32Bv64 probBytes (nodeOff + parentTid * 16 + 8).toNat = w2Bv
      rw [hg0] at ha0Eq; rw [hg1] at ha1Eq; rw [hg2] at hopEq harEq; clear hg0 hg1 hg2
      sym =>
        fsteps_nogrp
        · tactic => exact hret0
        · ftactic =>
            have hopW : n.op.toNat = wantOp.toNat := by bv_omega
            have har2 : n.ar = .inline2 := arityCode_eq_inline2_of_shr16 harEq (by assumption)
            refine wp_ret_val_grp fun _ _ => ?_
            sym =>
              fsteps_nogrp
              · tactic =>
                  exact hQ 1#64 (Or.inr rfl) fun _ =>
                    ⟨n, hn, hopW, Or.inl ⟨har2, Or.inl (by bv_omega)⟩⟩
              · tactic =>
                  exact hQ 1#64 (Or.inr rfl) fun _ =>
                    ⟨n, hn, hopW, Or.inl ⟨har2, Or.inr (by bv_omega)⟩⟩
              · tactic => exact hret0
        · ftactic =>
            have hopW : n.op.toNat = wantOp.toNat := by bv_omega
            refine wp_join_grp_mem (fun _ => True)
              (fun _ _ => by sym => fsteps_nogrp; tactic => exact hret0)
              (fun _ _ => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have har3 : n.ar = .pooled := arityCode_eq_pooled_of_shr16 harEq (by assumption)
                  have hpb := pool_bound_of_typed_pooled htyp hpar hn har3
                  refine wp_loop_inv (ts := [i64])
                    (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ n.a1.toNat)
                    (fun (k, ()) _ => n.a1.toNat - k.toNat)
                    (fun Jl hJl => ?_) (fun Jl (k, ()) ml hinv ih => ?_)
                  · sym =>
                      fsteps
                      tactic => exact ⟨rfl, Nat.zero_le _⟩
                  · rcases hinv with ⟨rfl, hkLe⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt : k.toNat < n.a1.toNat := by bv_omega
                          have hpk := hv.pool_get (n.a0.toNat + k.toNat) (by omega)
                          sym =>
                            fcall hRd32
                            ftactic =>
                              have hvEq : (rd32Bv64 probBytes
                                  (poolOff + (a0Bv + k) * 4).toNat).toNat =
                                  (rd32Bs probBytes (prob.hdr.layout.poolOff +
                                    4 * (n.a0.toNat + k.toNat))).toNat := by
                                have ho : (poolOff + (a0Bv + k) * 4).toNat =
                                    prob.hdr.layout.poolOff +
                                      4 * (n.a0.toNat + k.toNat) := by bv_omega
                                rw [rd32Bv64_toNat, ho]
                              generalize hg :
                                rd32Bv64 probBytes (poolOff + (a0Bv + k) * 4).toNat = pkBv
                              rw [hg] at hvEq; clear hg
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    exact hQ 1#64 (Or.inr rfl) fun _ =>
                                      ⟨n, hn, hopW,
                                       Or.inr ⟨har3, k.toNat, hkLt, _, hpk, by bv_omega⟩⟩
                                · tactic => bv_omega
                                · tactic => exact ⟨rfl, by bv_omega⟩
                      · tactic => exact trivial
              · tactic => exact trivial

/-- `sc_check_tseitin_2lit` satisfies `scCheckTseitin2LitSpec`. -/
theorem sc_check_tseitin_2lit_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hMatchNot : Γ.Has "sc_match_not" scMatchNotSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hChild : Γ.Has "sc_child_in_op" scChildInOpSpec) :
    ∀ xs m Q X, scCheckTseitin2LitSpec xs m Q X →
      Func.wp Γ sc_check_tseitin_2lit_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, opc, l0, l1, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnode, hpool, hl0, hl1, hQ⟩
  unfold Func.wp sc_check_tseitin_2lit_body
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound; have hnnLt := hv.nNodes_lt
  have hL0Eq : (UInt32.ofNat l0.toNat).toNat = l0.toNat := u32_ofNat_toNat (by omega)
  have hL1Eq : (UInt32.ofNat l1.toNat).toNat = l1.toNat := u32_ofNat_toNat (by omega)
  sym =>
    fsteps_nogrp
    · ftactic => -- `SC_STEP_CNF_AND_POS = 0x0040`
        have hopc64 : opc.toNat = 0x0040 := by bv_omega
        sym =>
          fcall hUnwrap
          rename_i a haOk
          fsteps_nogrp
          · tactic => exact hret0
          · ftactic =>
              obtain ⟨n0, hn0, ho0, ha0, haEq, haLt⟩ := haOk (by assumption)
              sym =>
                fcall hChild
                rename_i rc hrc01 hrcOk
                fsteps_nogrp
                tactic =>
                  refine hQ rc hrc01 fun h1 => ?_
                  obtain ⟨an, han, hoA, hch⟩ := hrcOk h1
                  refine ⟨.cnfAndPos, by rw [hopc64]; decide, rfl, fun M ρ =>
                    ⟨[], True, True, True, fun _ => tseitin_2lit_sound hwf htyp M ρ ?_⟩⟩
                  refine Or.inl ⟨n0.a0, n0, an, by rwa [hL0Eq], ho0, ha0, rfl,
                    by rwa [← haEq], u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using hoA), ?_⟩
                  rcases hch with ⟨har, h0 | h1'⟩ | ⟨har, k, hk, pk, hpk, hpkEq⟩
                  · exact Or.inl ⟨har, Or.inl (u32_eq_of_toNat (by omega))⟩
                  · exact Or.inl ⟨har, Or.inr (u32_eq_of_toNat (by omega))⟩
                  · exact Or.inr ⟨har, k, hk, by
                      rwa [u32_eq_of_toNat (by omega : pk.toNat = (UInt32.ofNat l1.toNat).toNat)]
                        at hpk⟩
    · ftactic => -- `SC_STEP_CNF_OR_NEG = 0x0043`
        have hopc67 : opc.toNat = 0x0043 := by bv_omega
        sym =>
          fcall hUnwrap
          rename_i p hpOk
          fsteps_nogrp
          · tactic => exact hret0
          · ftactic =>
              obtain ⟨n1, hn1, ho1, ha1, hpEq, _⟩ := hpOk (by assumption)
              sym =>
                fcall hChild
                rename_i rc hrc01 hrcOk
                fsteps_nogrp
                tactic =>
                  refine hQ rc hrc01 fun h1 => ?_
                  obtain ⟨on_, hon, hoO, hch⟩ := hrcOk h1
                  refine ⟨.cnfOrNeg, by rw [hopc67]; decide, rfl, fun M ρ =>
                    ⟨[], True, True, True, fun _ => tseitin_2lit_sound hwf htyp M ρ ?_⟩⟩
                  refine Or.inr (Or.inl ⟨n1.a0, n1, on_, by rwa [hL1Eq], ho1, ha1, rfl,
                    by rwa [hL0Eq], u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using hoO), ?_⟩)
                  rcases hch with ⟨har, h0 | h1'⟩ | ⟨har, k, hk, pk, hpk, hpkEq⟩
                  · exact Or.inl ⟨har, Or.inl (u32_eq_of_toNat (by omega))⟩
                  · exact Or.inl ⟨har, Or.inr (u32_eq_of_toNat (by omega))⟩
                  · exact Or.inr ⟨har, k, hk, by
                      rwa [u32_eq_of_toNat (by omega : pk.toNat = n1.a0.toNat)] at hpk⟩
    · ftactic => -- `SC_STEP_CNF_IMP_NEG1 = 0x0045`
        have hopc69 : opc.toNat = 0x0045 := by bv_omega
        obtain ⟨n0, hn0, hna0, _, hnop, hnar, _⟩ := hv.node_get l0.toNat hl0
        sym =>
          fcall hRd32
          ftactic =>
            have hopEq : (rd32Bv64 probBytes (nodeOff + l0 * 16 + 8).toNat &&& 65535#64).toNat =
                n0.op.toNat := by
              have ho : (nodeOff + l0 * 16 + 8).toNat =
                  prob.hdr.layout.nodeOff + 16 * l0.toNat + 8 := by bv_omega
              rw [rd32Bv64_and_65535_toNat, ho, ← hnop]
            have harEq : (rd32Bv64 probBytes
                (nodeOff + l0 * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                n0.ar.toUInt16.toNat := by
              have ho : (nodeOff + l0 * 16 + 8).toNat =
                  prob.hdr.layout.nodeOff + 16 * l0.toNat + 8 := by bv_omega
              rw [rd32Bv64_shr16_toNat, ho, ← hnar]
            generalize hg2 : rd32Bv64 probBytes (nodeOff + l0 * 16 + 8).toNat = w2Bv
            rw [hg2] at hopEq harEq; clear hg2
            sym =>
              fsteps_nogrp
              · tactic => exact hret0
              · tactic => exact hret0
              · ftactic =>
                  have hoI : n0.op = NodeOp.implies.toUInt16 :=
                    u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                  have haI : n0.ar = .inline2 := arityCode_eq_inline2_of_shr16 harEq (by assumption)
                  refine wp_ret_val_grp fun _ _ => ?_
                  sym =>
                    fsteps_nogrp
                    fcall hRd32
                    ftactic =>
                      have ha0Eq : (rd32Bv64 probBytes (nodeOff + l0 * 16).toNat).toNat =
                          n0.a0.toNat := by
                        have ho : (nodeOff + l0 * 16).toNat =
                            prob.hdr.layout.nodeOff + 16 * l0.toNat := by bv_omega
                        rw [rd32Bv64_toNat, ho, ← hna0]
                      generalize hg0 : rd32Bv64 probBytes (nodeOff + l0 * 16).toNat = a0Bv
                      rw [hg0] at ha0Eq; clear hg0
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            refine hQ 1#64 (Or.inr rfl) fun _ =>
                              ⟨.cnfImpliesNeg1, by rw [hopc69]; decide, rfl, fun M ρ =>
                                ⟨[], True, True, True, fun _ => tseitin_2lit_sound hwf htyp M ρ ?_⟩⟩
                            exact Or.inr (Or.inr (Or.inl ⟨n0, by rwa [hL0Eq], hoI, haI,
                              u32_eq_of_toNat (by bv_omega)⟩))
                        · tactic => exact hret0
    · ftactic => -- `SC_STEP_CNF_IMP_NEG2 = 0x0046`
        have hopc70 : opc.toNat = 0x0046 := by bv_omega
        obtain ⟨n0, hn0, _, hna1, hnop, hnar, _⟩ := hv.node_get l0.toNat hl0
        sym =>
          fcall hRd32
          ftactic =>
            have hopEq : (rd32Bv64 probBytes (nodeOff + l0 * 16 + 8).toNat &&& 65535#64).toNat =
                n0.op.toNat := by
              have ho : (nodeOff + l0 * 16 + 8).toNat =
                  prob.hdr.layout.nodeOff + 16 * l0.toNat + 8 := by bv_omega
              rw [rd32Bv64_and_65535_toNat, ho, ← hnop]
            have harEq : (rd32Bv64 probBytes
                (nodeOff + l0 * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                n0.ar.toUInt16.toNat := by
              have ho : (nodeOff + l0 * 16 + 8).toNat =
                  prob.hdr.layout.nodeOff + 16 * l0.toNat + 8 := by bv_omega
              rw [rd32Bv64_shr16_toNat, ho, ← hnar]
            generalize hg2 : rd32Bv64 probBytes (nodeOff + l0 * 16 + 8).toNat = w2Bv
            rw [hg2] at hopEq harEq; clear hg2
            sym =>
              fsteps_nogrp
              · tactic => exact hret0
              · tactic => exact hret0
              · ftactic =>
                  have hoI : n0.op = NodeOp.implies.toUInt16 :=
                    u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                  have haI : n0.ar = .inline2 := arityCode_eq_inline2_of_shr16 harEq (by assumption)
                  sym =>
                    fsteps_nogrp
                    fcall hRd32
                    ftactic =>
                      have ha1Eq : (rd32Bv64 probBytes (nodeOff + l0 * 16 + 4).toNat).toNat =
                          n0.a1.toNat := by
                        have ho : (nodeOff + l0 * 16 + 4).toNat =
                            prob.hdr.layout.nodeOff + 16 * l0.toNat + 4 := by bv_omega
                        rw [rd32Bv64_toNat, ho, ← hna1]
                      generalize hg1 : rd32Bv64 probBytes (nodeOff + l0 * 16 + 4).toNat = a1Bv
                      rw [hg1] at ha1Eq; clear hg1
                      sym =>
                        fcall hMatchNot
                        rename_i rc hrc01 hrcOk
                        fsteps_nogrp
                        tactic =>
                          refine hQ rc hrc01 fun h1 => ?_
                          obtain ⟨n1, hn1, ho1, ha1, he1⟩ := hrcOk h1
                          refine ⟨.cnfImpliesNeg2, by rw [hopc70]; decide, rfl, fun M ρ =>
                            ⟨[], True, True, True, fun _ => tseitin_2lit_sound hwf htyp M ρ ?_⟩⟩
                          exact Or.inr (Or.inr (Or.inr ⟨n0, n1, by rwa [hL0Eq], hoI, haI,
                            by rwa [hL1Eq], ho1, ha1, u32_eq_of_toNat (by omega)⟩))
    · tactic => exact hret0

private theorem sc_check_tseitin_nary_andNeg (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hMatchNot : Γ.Has "sc_match_not" scMatchNotSpec)
    {probPtr nodeOff poolOff opc concl : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hconcl : concl.toNat < prob.nodes.size)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
        isTseitinStepOp op = true ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ (ps : List Prop) (p q r : Prop), TseitinRuleProp op ps p q r →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) →
      Q (rc, ()) mem)
    (hopc65 : opc.toNat = 0x0041) :
    Func.wp Γ sc_check_tseitin_nary_body
      (probPtr, nodeOff, poolOff, opc, concl, ()) mem Q X := by
  unfold Func.wp sc_check_tseitin_nary_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨cn, hcn, hcna0, hcna1, hcnop, hcnar, _⟩ := hv.node_get concl.toNat hconcl
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  have hnnLt := hv.nNodes_lt
  have hCEq : (UInt32.ofNat concl.toNat).toNat = concl.toNat := u32_ofNat_toNat (by omega)
  sym =>
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have hopEq : (rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat &&& 65535#64).toNat =
          cn.op.toNat := by
        have ho : (nodeOff + concl * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * concl.toNat + 8 := by bv_omega
        rw [rd32Bv64_and_65535_toNat, ho, ← hcnop]
      have harEq : (rd32Bv64 probBytes
          (nodeOff + concl * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
          cn.ar.toUInt16.toNat := by
        have ho : (nodeOff + concl * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * concl.toNat + 8 := by bv_omega
        rw [rd32Bv64_shr16_toNat, ho, ← hcnar]
      generalize hg2 : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = cw2Bv
      rw [hg2] at hopEq harEq; clear hg2
      sym =>
        fsteps_nogrp
        · tactic => exact hret0
        · tactic => exact hret0
        · ftactic =>
            have hcoO : cn.op = NodeOp.or.toUInt16 :=
              u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
            have hcaP : cn.ar = .pooled := arityCode_eq_pooled_of_shr16 harEq (by assumption)
            have hcpb := pool_bound_of_typed_pooled htyp hconcl hcn hcaP
            sym =>
              fcall hRd32
              fsteps_nogrp
              fcall hRd32
              ftactic =>
                have hcpoEq : (rd32Bv64 probBytes (nodeOff + concl * 16).toNat).toNat =
                    cn.a0.toNat := by
                  have ho : (nodeOff + concl * 16).toNat =
                      prob.hdr.layout.nodeOff + 16 * concl.toNat := by bv_omega
                  rw [rd32Bv64_toNat, ho, ← hcna0]
                have hclenEq : (rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat).toNat =
                    cn.a1.toNat := by
                  have ho : (nodeOff + concl * 16 + 4).toNat =
                      prob.hdr.layout.nodeOff + 16 * concl.toNat + 4 := by bv_omega
                  rw [rd32Bv64_toNat, ho, ← hcna1]
                generalize hgp : rd32Bv64 probBytes (nodeOff + concl * 16).toNat = cpoBv
                generalize hgl : rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat = clenBv
                rw [hgp] at hcpoEq; rw [hgl] at hclenEq; clear hgp hgl
                sym =>
                  fsteps_nogrp
                  · tactic => exact hret0
                  · ftactic =>
                      have hclenGe2 : 2 ≤ cn.a1.toNat := by bv_omega
                      have hl0P := hv.pool_get cn.a0.toNat (by omega)
                      have hl0Lt := Nat.lt_trans
                        (pooled_child_lt_of_or hwf hconcl hcn hcoO hcaP hcpb (k := 0) (by omega)
                          (by simpa using hl0P)) hconcl
                      sym =>
                        fcall hRd32
                        ftactic =>
                          have hl0Eq : (rd32Bv64 probBytes (poolOff + cpoBv * 4).toNat).toNat =
                              (rd32Bs probBytes (prob.hdr.layout.poolOff +
                                4 * cn.a0.toNat)).toNat := by
                            have ho : (poolOff + cpoBv * 4).toNat =
                                prob.hdr.layout.poolOff + 4 * cn.a0.toNat := by bv_omega
                            rw [rd32Bv64_toNat, ho]
                          generalize hgl0 : rd32Bv64 probBytes (poolOff + cpoBv * 4).toNat = l0Bv
                          rw [hgl0] at hl0Eq; clear hgl0
                          obtain ⟨an, han, hana0, hana1, hanop, hanar, _⟩ := hv.node_get _ hl0Lt
                          sym =>
                            fsteps_nogrp
                            fcall hRd32
                            ftactic =>
                              have haop : (rd32Bv64 probBytes
                                  (nodeOff + l0Bv * 16 + 8).toNat &&& 65535#64).toNat =
                                  an.op.toNat := by
                                have ho : (nodeOff + l0Bv * 16 + 8).toNat =
                                    prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                                      (prob.hdr.layout.poolOff + 4 * cn.a0.toNat)).toNat + 8 := by
                                  bv_omega
                                rw [rd32Bv64_and_65535_toNat, ho, ← hanop]
                              have haar : (rd32Bv64 probBytes
                                  (nodeOff + l0Bv * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                                  an.ar.toUInt16.toNat := by
                                have ho : (nodeOff + l0Bv * 16 + 8).toNat =
                                    prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                                      (prob.hdr.layout.poolOff + 4 * cn.a0.toNat)).toNat + 8 := by
                                  bv_omega
                                rw [rd32Bv64_shr16_toNat, ho, ← hanar]
                              generalize hgw :
                                rd32Bv64 probBytes (nodeOff + l0Bv * 16 + 8).toNat = aw2Bv
                              rw [hgw] at haop haar; clear hgw
                              sym =>
                                fsteps_nogrp
                                · tactic => exact hret0
                                · tactic => exact hret0
                                · ftactic =>
                                    have haA : an.op = NodeOp.and.toUInt16 :=
                                      u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                                    have haP : an.ar = .pooled :=
                                      arityCode_eq_pooled_of_shr16 haar (by assumption)
                                    have hapb := pool_bound_of_typed_pooled htyp hl0Lt han haP
                                    sym =>
                                      fcall hRd32
                                      fsteps_nogrp
                                      fcall hRd32
                                      ftactic =>
                                        have hapoEq : (rd32Bv64 probBytes
                                            (nodeOff + l0Bv * 16).toNat).toNat = an.a0.toNat := by
                                          have ho : (nodeOff + l0Bv * 16).toNat =
                                              prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                                                (prob.hdr.layout.poolOff +
                                                  4 * cn.a0.toNat)).toNat := by bv_omega
                                          rw [rd32Bv64_toNat, ho, ← hana0]
                                        have halenEq : (rd32Bv64 probBytes
                                            (nodeOff + l0Bv * 16 + 4).toNat).toNat =
                                            an.a1.toNat := by
                                          have ho : (nodeOff + l0Bv * 16 + 4).toNat =
                                              prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                                                (prob.hdr.layout.poolOff +
                                                  4 * cn.a0.toNat)).toNat + 4 := by bv_omega
                                          rw [rd32Bv64_toNat, ho, ← hana1]
                                        generalize hgp :
                                          rd32Bv64 probBytes (nodeOff + l0Bv * 16).toNat = apoBv
                                        generalize hgl :
                                          rd32Bv64 probBytes (nodeOff + l0Bv * 16 + 4).toNat =
                                            alenBv
                                        rw [hgp] at hapoEq; rw [hgl] at halenEq; clear hgp hgl
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => exact hret0
                                          · ftactic =>
                                              have hlenEq : cn.a1.toNat = an.a1.toNat + 1 := by
                                                bv_omega
                                              refine wp_loop_inv (ts := [i64])
                                                (fun (k, ()) ml => ml = mem ∧
                                                  k.toNat ≤ an.a1.toNat ∧
                                                  ∀ j < k.toNat, ∃ pk lk ln,
                                                    prob.pool[an.a0.toNat + j]? = some pk ∧
                                                    prob.pool[cn.a0.toNat + 1 + j]? = some lk ∧
                                                    prob.nodes[lk.toNat]? = some ln ∧
                                                    ln.op = NodeOp.not.toUInt16 ∧
                                                    ln.ar = .inline1 ∧ ln.a0 = pk)
                                                (fun (k, ()) _ => an.a1.toNat - k.toNat)
                                                (fun Jl hJl => ?_)
                                                (fun Jl (k, ()) ml hinv ih => ?_)
                                              · sym =>
                                                  fsteps
                                                  tactic =>
                                                    exact ⟨rfl, Nat.zero_le _,
                                                      fun _ h => by bv_omega⟩
                                              · rcases hinv with ⟨rfl, hkLe, hall⟩
                                                dsimp only [Blocks.get]
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hkLt : k.toNat < an.a1.toNat := by
                                                        bv_omega
                                                      have hpk := hv.pool_get
                                                        (an.a0.toNat + k.toNat) (by omega)
                                                      have hlk := hv.pool_get
                                                        (cn.a0.toNat + 1 + k.toNat) (by omega)
                                                      have hlkLt := Nat.lt_trans
                                                        (pooled_child_lt_of_or hwf hconcl hcn hcoO
                                                          hcaP hcpb (k := 1 + k.toNat) (by omega)
                                                          (by rwa [← Nat.add_assoc])) hconcl
                                                      sym =>
                                                        fcall hRd32
                                                        fsteps_nogrp
                                                        fcall hRd32
                                                        ftactic =>
                                                          have hvpk : (rd32Bv64 probBytes
                                                              (poolOff +
                                                                (apoBv + k) * 4).toNat).toNat =
                                                              (rd32Bs probBytes
                                                                (prob.hdr.layout.poolOff +
                                                                  4 * (an.a0.toNat +
                                                                    k.toNat))).toNat := by
                                                            have ho : (poolOff +
                                                                (apoBv + k) * 4).toNat =
                                                                prob.hdr.layout.poolOff +
                                                                  4 * (an.a0.toNat + k.toNat) := by
                                                              bv_omega
                                                            rw [rd32Bv64_toNat, ho]
                                                          have hvlk : (rd32Bv64 probBytes
                                                              (poolOff +
                                                                (cpoBv + 1 + k) * 4).toNat).toNat =
                                                              (rd32Bs probBytes
                                                                (prob.hdr.layout.poolOff +
                                                                  4 * (cn.a0.toNat + 1 +
                                                                    k.toNat))).toNat := by
                                                            have ho : (poolOff +
                                                                (cpoBv + 1 + k) * 4).toNat =
                                                                prob.hdr.layout.poolOff +
                                                                  4 * (cn.a0.toNat + 1 +
                                                                    k.toNat) := by bv_omega
                                                            rw [rd32Bv64_toNat, ho]
                                                          generalize h1 : rd32Bv64 probBytes
                                                            (poolOff + (apoBv + k) * 4).toNat = pkBv
                                                          generalize h2 : rd32Bv64 probBytes
                                                            (poolOff + (cpoBv + 1 + k) * 4).toNat =
                                                            lkBv
                                                          rw [h1] at hvpk; rw [h2] at hvlk
                                                          clear h1 h2
                                                          sym =>
                                                            fcall hMatchNot
                                                            rename_i rc hrc01 hrcOk
                                                            fsteps_nogrp
                                                            · tactic => exact hret0
                                                            · tactic => bv_omega
                                                            · tactic =>
                                                                have hrc1 : rc = 1#64 := by
                                                                  rcases hrc01 with rfl | rfl
                                                                  · exact absurd rfl (by assumption)
                                                                  · rfl
                                                                obtain ⟨ln, hln, hoN, haN, hea⟩ :=
                                                                  hrcOk hrc1
                                                                have hk1 : (k + 1).toNat =
                                                                    k.toNat + 1 := by bv_omega
                                                                refine ⟨rfl, by omega,
                                                                  fun j hj => ?_⟩
                                                                rw [hk1] at hj
                                                                by_cases hje : j < k.toNat
                                                                · exact hall j hje
                                                                · have hjEq : j = k.toNat := by
                                                                    omega
                                                                  subst hjEq
                                                                  exact ⟨_, _, ln, hpk, hlk,
                                                                    by rwa [← hvlk], hoN, haN,
                                                                    u32_eq_of_toNat (by omega)⟩
                                                  · tactic =>
                                                      have hkEq : k.toNat = an.a1.toNat := by
                                                        bv_omega
                                                      rw [hkEq] at hall
                                                      refine hQ 1#64 (Or.inr rfl) fun _ =>
                                                        ⟨.cnfAndNeg, by rw [hopc65]; decide, rfl,
                                                          fun M ρ => ⟨[], True, True, True,
                                                            fun _ => tseitin_nary_sound hwf htyp M
                                                              ρ (by rwa [hCEq]) hcoO hcaP ?_⟩⟩
                                                      exact Or.inl ⟨_, an, hl0P, han, haA, haP,
                                                        hlenEq, hall⟩

private theorem sc_check_tseitin_nary_orPos (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    {probPtr nodeOff poolOff opc concl : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hconcl : concl.toNat < prob.nodes.size)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ op : StepOp, StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op ∧
        isTseitinStepOp op = true ∧ ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          ∃ (ps : List Prop) (p q r : Prop), TseitinRuleProp op ps p q r →
            evalBoolNode (probToDag prob) M ρ (UInt32.ofNat concl.toNat)) →
      Q (rc, ()) mem)
    (hopc66 : opc.toNat = 0x0042) :
    Func.wp Γ sc_check_tseitin_nary_body
      (probPtr, nodeOff, poolOff, opc, concl, ()) mem Q X := by
  unfold Func.wp sc_check_tseitin_nary_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨cn, hcn, hcna0, hcna1, hcnop, hcnar, _⟩ := hv.node_get concl.toNat hconcl
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  have hnnLt := hv.nNodes_lt
  have hCEq : (UInt32.ofNat concl.toNat).toNat = concl.toNat := u32_ofNat_toNat (by omega)
  sym =>
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have hopEq : (rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat &&& 65535#64).toNat =
          cn.op.toNat := by
        have ho : (nodeOff + concl * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * concl.toNat + 8 := by bv_omega
        rw [rd32Bv64_and_65535_toNat, ho, ← hcnop]
      have harEq : (rd32Bv64 probBytes
          (nodeOff + concl * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
          cn.ar.toUInt16.toNat := by
        have ho : (nodeOff + concl * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * concl.toNat + 8 := by bv_omega
        rw [rd32Bv64_shr16_toNat, ho, ← hcnar]
      generalize hg2 : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = cw2Bv
      rw [hg2] at hopEq harEq; clear hg2
      sym =>
        fsteps_nogrp
        · tactic => exact hret0
        · tactic => exact hret0
        · ftactic =>
            have hcoO : cn.op = NodeOp.or.toUInt16 :=
              u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
            have hcaP : cn.ar = .pooled := arityCode_eq_pooled_of_shr16 harEq (by assumption)
            have hcpb := pool_bound_of_typed_pooled htyp hconcl hcn hcaP
            sym =>
              fcall hRd32
              fsteps_nogrp
              fcall hRd32
              ftactic =>
                have hcpoEq : (rd32Bv64 probBytes (nodeOff + concl * 16).toNat).toNat =
                    cn.a0.toNat := by
                  have ho : (nodeOff + concl * 16).toNat =
                      prob.hdr.layout.nodeOff + 16 * concl.toNat := by bv_omega
                  rw [rd32Bv64_toNat, ho, ← hcna0]
                have hclenEq : (rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat).toNat =
                    cn.a1.toNat := by
                  have ho : (nodeOff + concl * 16 + 4).toNat =
                      prob.hdr.layout.nodeOff + 16 * concl.toNat + 4 := by bv_omega
                  rw [rd32Bv64_toNat, ho, ← hcna1]
                generalize hgp : rd32Bv64 probBytes (nodeOff + concl * 16).toNat = cpoBv
                generalize hgl : rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat = clenBv
                rw [hgp] at hcpoEq; rw [hgl] at hclenEq; clear hgp hgl
                sym =>
                  fsteps_nogrp
                  · tactic => exact hret0
                  · ftactic =>
                      have hclenGe2 : 2 ≤ cn.a1.toNat := by bv_omega
                      have hl0P := hv.pool_get cn.a0.toNat (by omega)
                      have hl0Lt := Nat.lt_trans
                        (pooled_child_lt_of_or hwf hconcl hcn hcoO hcaP hcpb (k := 0) (by omega)
                          (by simpa using hl0P)) hconcl
                      sym =>
                        fcall hRd32
                        ftactic =>
                          have hl0Eq : (rd32Bv64 probBytes (poolOff + cpoBv * 4).toNat).toNat =
                              (rd32Bs probBytes (prob.hdr.layout.poolOff +
                                4 * cn.a0.toNat)).toNat := by
                            have ho : (poolOff + cpoBv * 4).toNat =
                                prob.hdr.layout.poolOff + 4 * cn.a0.toNat := by bv_omega
                            rw [rd32Bv64_toNat, ho]
                          generalize hgl0 : rd32Bv64 probBytes (poolOff + cpoBv * 4).toNat = l0Bv
                          rw [hgl0] at hl0Eq; clear hgl0
                          sym =>
                            fsteps_nogrp
                            fcall hUnwrap
                            rename_i o hoOk
                            fsteps_nogrp
                            · tactic => exact hret0
                            · ftactic =>
                                obtain ⟨ln0, hln0, hoN0, haN0, hoEq, hoLt⟩ := hoOk (by assumption)
                                obtain ⟨on_, hon, hon0, hon1, honop, honar, _⟩ :=
                                  hv.node_get ln0.a0.toNat hoLt
                                sym =>
                                  fcall hRd32
                                  ftactic =>
                                    have hoop : (rd32Bv64 probBytes
                                        (nodeOff + o * 16 + 8).toNat &&& 65535#64).toNat =
                                        on_.op.toNat := by
                                      have ho : (nodeOff + o * 16 + 8).toNat =
                                          prob.hdr.layout.nodeOff + 16 * ln0.a0.toNat + 8 := by
                                        bv_omega
                                      rw [rd32Bv64_and_65535_toNat, ho, ← honop]
                                    have hoar : (rd32Bv64 probBytes
                                        (nodeOff + o * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
                                        on_.ar.toUInt16.toNat := by
                                      have ho : (nodeOff + o * 16 + 8).toNat =
                                          prob.hdr.layout.nodeOff + 16 * ln0.a0.toNat + 8 := by
                                        bv_omega
                                      rw [rd32Bv64_shr16_toNat, ho, ← honar]
                                    generalize hgw :
                                      rd32Bv64 probBytes (nodeOff + o * 16 + 8).toNat = ow2Bv
                                    rw [hgw] at hoop hoar; clear hgw
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => exact hret0
                                      · tactic => exact hret0
                                      · ftactic =>
                                          have hoO : on_.op = NodeOp.or.toUInt16 :=
                                            u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                                          have hoP : on_.ar = .pooled :=
                                            arityCode_eq_pooled_of_shr16 hoar (by assumption)
                                          have hopb :=
                                            pool_bound_of_typed_pooled htyp hoLt hon hoP
                                          sym =>
                                            fcall hRd32
                                            fsteps_nogrp
                                            fcall hRd32
                                            ftactic =>
                                              have hopoEq : (rd32Bv64 probBytes
                                                  (nodeOff + o * 16).toNat).toNat =
                                                  on_.a0.toNat := by
                                                have ho : (nodeOff + o * 16).toNat =
                                                    prob.hdr.layout.nodeOff + 16 * ln0.a0.toNat :=
                                                  by bv_omega
                                                rw [rd32Bv64_toNat, ho, ← hon0]
                                              have holenEq : (rd32Bv64 probBytes
                                                  (nodeOff + o * 16 + 4).toNat).toNat =
                                                  on_.a1.toNat := by
                                                have ho : (nodeOff + o * 16 + 4).toNat =
                                                    prob.hdr.layout.nodeOff + 16 * ln0.a0.toNat +
                                                      4 := by bv_omega
                                                rw [rd32Bv64_toNat, ho, ← hon1]
                                              generalize hgp :
                                                rd32Bv64 probBytes (nodeOff + o * 16).toNat = opoBv
                                              generalize hgl :
                                                rd32Bv64 probBytes (nodeOff + o * 16 + 4).toNat =
                                                  olenBv
                                              rw [hgp] at hopoEq; rw [hgl] at holenEq; clear hgp hgl
                                              sym =>
                                                fsteps_nogrp
                                                · tactic => exact hret0
                                                · ftactic =>
                                                    have hlenEq :
                                                        cn.a1.toNat = on_.a1.toNat + 1 := by
                                                      bv_omega
                                                    refine wp_loop_inv (ts := [i64])
                                                      (fun (k, ()) ml => ml = mem ∧
                                                        k.toNat ≤ on_.a1.toNat ∧
                                                        ∀ j < k.toNat, ∃ pk,
                                                          prob.pool[on_.a0.toNat + j]? = some pk ∧
                                                          prob.pool[cn.a0.toNat + 1 + j]? =
                                                            some pk)
                                                      (fun (k, ()) _ => on_.a1.toNat - k.toNat)
                                                      (fun Jl hJl => ?_)
                                                      (fun Jl (k, ()) ml hinv ih => ?_)
                                                    · sym =>
                                                        fsteps
                                                        tactic =>
                                                          exact ⟨rfl, Nat.zero_le _,
                                                            fun _ h => by bv_omega⟩
                                                    · rcases hinv with ⟨rfl, hkLe, hall⟩
                                                      dsimp only [Blocks.get]
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have hkLt : k.toNat < on_.a1.toNat := by
                                                              bv_omega
                                                            have hpk := hv.pool_get
                                                              (on_.a0.toNat + k.toNat) (by omega)
                                                            have hlk := hv.pool_get
                                                              (cn.a0.toNat + 1 + k.toNat) (by omega)
                                                            sym =>
                                                              fcall hRd32
                                                              fsteps_nogrp
                                                              fcall hRd32
                                                              ftactic =>
                                                                have hvpk : (rd32Bv64 probBytes
                                                                    (poolOff + (opoBv + k) *
                                                                      4).toNat).toNat =
                                                                    (rd32Bs probBytes
                                                                      (prob.hdr.layout.poolOff +
                                                                        4 * (on_.a0.toNat +
                                                                          k.toNat))).toNat := by
                                                                  have ho : (poolOff +
                                                                      (opoBv + k) * 4).toNat =
                                                                      prob.hdr.layout.poolOff +
                                                                        4 * (on_.a0.toNat +
                                                                          k.toNat) := by bv_omega
                                                                  rw [rd32Bv64_toNat, ho]
                                                                have hvlk : (rd32Bv64 probBytes
                                                                    (poolOff + (cpoBv + 1 + k) *
                                                                      4).toNat).toNat =
                                                                    (rd32Bs probBytes
                                                                      (prob.hdr.layout.poolOff +
                                                                        4 * (cn.a0.toNat + 1 +
                                                                          k.toNat))).toNat := by
                                                                  have ho : (poolOff +
                                                                      (cpoBv + 1 + k) * 4).toNat =
                                                                      prob.hdr.layout.poolOff +
                                                                        4 * (cn.a0.toNat + 1 +
                                                                          k.toNat) := by bv_omega
                                                                  rw [rd32Bv64_toNat, ho]
                                                                generalize h1 : rd32Bv64 probBytes
                                                                  (poolOff +
                                                                    (opoBv + k) * 4).toNat = pkBv
                                                                generalize h2 : rd32Bv64 probBytes
                                                                  (poolOff +
                                                                    (cpoBv + 1 + k) * 4).toNat =
                                                                  lkBv
                                                                rw [h1] at hvpk; rw [h2] at hvlk
                                                                clear h1 h2
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · tactic => exact hret0
                                                                  · tactic => bv_omega
                                                                  · tactic =>
                                                                      have hsame : lkBv = pkBv := by
                                                                        assumption
                                                                      have hEq :
                                                                          rd32Bs probBytes
                                                                            (prob.hdr.layout.poolOff
                                                                              + 4 * (cn.a0.toNat +
                                                                                1 + k.toNat)) =
                                                                          rd32Bs probBytes
                                                                            (prob.hdr.layout.poolOff
                                                                              + 4 * (on_.a0.toNat +
                                                                                k.toNat)) :=
                                                                        u32_eq_of_toNat
                                                                          (by rw [← hvlk, hsame,
                                                                            hvpk])
                                                                      have hk1 : (k + 1).toNat =
                                                                          k.toNat + 1 := by bv_omega
                                                                      refine ⟨rfl, by omega,
                                                                        fun j hj => ?_⟩
                                                                      rw [hk1] at hj
                                                                      by_cases hje : j < k.toNat
                                                                      · exact hall j hje
                                                                      · have hjEq :
                                                                            j = k.toNat := by omega
                                                                        subst hjEq
                                                                        rw [hEq] at hlk
                                                                        exact ⟨_, hpk, hlk⟩
                                                        · tactic =>
                                                            have hkEq : k.toNat = on_.a1.toNat := by
                                                              bv_omega
                                                            rw [hkEq] at hall
                                                            refine hQ 1#64 (Or.inr rfl) fun _ =>
                                                              ⟨.cnfOrPos, by rw [hopc66]; decide,
                                                                rfl, fun M ρ => ⟨[], True, True,
                                                                  True, fun _ => tseitin_nary_sound
                                                                    hwf htyp M ρ (by rwa [hCEq])
                                                                    hcoO hcaP ?_⟩⟩
                                                            exact Or.inr ⟨_, ln0, ln0.a0, on_, hl0P,
                                                              by rwa [← hl0Eq], hoN0, haN0, rfl,
                                                              hon, hoO, hoP, hlenEq, hall⟩

private theorem sc_check_tseitin_nary_other (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {probPtr nodeOff poolOff opc concl : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (htyp : ProbTyped prob)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hconcl : concl.toNat < prob.nodes.size)
    (hret0 : Q (0, ()) mem)
    (hne41 : opc.toNat ≠ 0x0041) (hne42 : opc.toNat ≠ 0x0042) :
    Func.wp Γ sc_check_tseitin_nary_body
      (probPtr, nodeOff, poolOff, opc, concl, ()) mem Q X := by
  unfold Func.wp sc_check_tseitin_nary_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨cn, hcn, hcna0, hcna1, hcnop, hcnar, _⟩ := hv.node_get concl.toNat hconcl
  have hlen60 := hv.len_lt; have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have hopEq : (rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat &&& 65535#64).toNat =
          cn.op.toNat := by
        have ho : (nodeOff + concl * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * concl.toNat + 8 := by bv_omega
        rw [rd32Bv64_and_65535_toNat, ho, ← hcnop]
      have harEq : (rd32Bv64 probBytes
          (nodeOff + concl * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
          cn.ar.toUInt16.toNat := by
        have ho : (nodeOff + concl * 16 + 8).toNat =
            prob.hdr.layout.nodeOff + 16 * concl.toNat + 8 := by bv_omega
        rw [rd32Bv64_shr16_toNat, ho, ← hcnar]
      generalize hg2 : rd32Bv64 probBytes (nodeOff + concl * 16 + 8).toNat = cw2Bv
      rw [hg2] at hopEq harEq; clear hg2
      sym =>
        fsteps_nogrp
        ftactic =>
            have hcaP : cn.ar = .pooled := arityCode_eq_pooled_of_shr16 harEq (by assumption)
            have hcpb := pool_bound_of_typed_pooled htyp hconcl hcn hcaP
            sym =>
              fcall hRd32
              fsteps_nogrp
              fcall hRd32
              ftactic =>
                have hcpoEq : (rd32Bv64 probBytes (nodeOff + concl * 16).toNat).toNat =
                    cn.a0.toNat := by
                  have ho : (nodeOff + concl * 16).toNat =
                      prob.hdr.layout.nodeOff + 16 * concl.toNat := by bv_omega
                  rw [rd32Bv64_toNat, ho, ← hcna0]
                have hclenEq : (rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat).toNat =
                    cn.a1.toNat := by
                  have ho : (nodeOff + concl * 16 + 4).toNat =
                      prob.hdr.layout.nodeOff + 16 * concl.toNat + 4 := by bv_omega
                  rw [rd32Bv64_toNat, ho, ← hcna1]
                generalize hgp : rd32Bv64 probBytes (nodeOff + concl * 16).toNat = cpoBv
                generalize hgl : rd32Bv64 probBytes (nodeOff + concl * 16 + 4).toNat = clenBv
                rw [hgp] at hcpoEq; rw [hgl] at hclenEq; clear hgp hgl
                sym =>
                  fsteps_nogrp
                  fcall hRd32
                  fsteps_nogrp

/-- `sc_check_tseitin_nary` satisfies `scCheckTseitinNarySpec`. -/
theorem sc_check_tseitin_nary_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hMatchNot : Γ.Has "sc_match_not" scMatchNotSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec) :
    ∀ xs m Q X, scCheckTseitinNarySpec xs m Q X →
      Func.wp Γ sc_check_tseitin_nary_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, opc, concl, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnode, hpool, hconcl, hQ⟩
  by_cases h41 : opc.toNat = 0x0041
  · exact sc_check_tseitin_nary_andNeg Γ hRd32 hMatchNot hm hprob hwf htyp hnode hpool hconcl hQ
      h41
  · by_cases h42 : opc.toNat = 0x0042
    · exact sc_check_tseitin_nary_orPos Γ hRd32 hUnwrap hm hprob hwf htyp hnode hpool hconcl hQ h42
    · exact sc_check_tseitin_nary_other Γ hRd32 hm hprob htyp hnode hpool hconcl
        (hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))) h41 h42

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
