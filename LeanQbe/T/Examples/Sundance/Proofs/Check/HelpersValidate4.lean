/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireView
import LeanQbe.T.Examples.Sundance.Proofs.Check.FastWp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: DAG Node Type Checkers Part 1 (`HelpersValidate4`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the first six
DAG typing helpers of `Sundance/Check/Validate.lean`:
- `sc_read_nat_lit`
- `sc_check_pool_kinds_eq`
- `sc_check_pool_sorts_eq`
- `sc_check_pool_bv_concat`
- `sc_check_inline1_typed`
- `sc_check_inline2_typed`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

theorem sortKind_eq_real {k : SortKind} (h : k.toUInt32.toNat = 2) : k = .real :=
  (sortKind_of_toNat h).2.2.1 rfl

theorem sortKind_eq_array {k : SortKind} (h : k.toUInt32.toNat = 4) : k = .array := by
  cases k <;> simp [SortKind.toUInt32] at h ⊢

theorem prob_sort_b_eq {probBytes : List UInt8} {prob : SundanceProb}
    (hprob : decodeProbBytes? probBytes = some prob) {s : Nat} (hs : s < prob.sorts.size)
    {sr : SortRec} (hsr : prob.sorts[s]? = some sr) :
    sr.b = rd32Bs probBytes (prob.hdr.layout.sortOff + 16 * s + 12) := by
  have he := decodeProbBytes?_elim hprob
  have hso := decodeSortRecs?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hns : prob.sorts.size = prob.hdr.nSorts.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨r, hr, _, _, _, hb⟩ := hso.2.2 s (by omega)
  rw [hr, Option.some.injEq] at hsr; subst hsr; exact hb

theorem probDagWf_inline1_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {i : Nat} {n : NodeRec} (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .inline1) : n.a0.toNat < i :=
  (hwf.1.2 i hi n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har])

theorem probDagWf_inline2_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {i : Nat} {n : NodeRec} (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .inline2) : n.a0.toNat < i ∧ n.a1.toNat < i := by
  have hch := (hwf.1.2 i hi n hn).2.2
  exact ⟨hch n.a0.toNat (by simp [dagNodeChildIds, har]),
         hch n.a1.toNat (by simp [dagNodeChildIds, har])⟩

theorem probDagWf_pooled_child_lt' {prob : SundanceProb} (hwf : ProbDagWf prob)
    {i : Nat} {n : NodeRec} (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .pooled) (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    {k : Nat} (hk : k < n.a1.toNat) {pk : UInt32} (hpk : prob.pool[n.a0.toNat + k]? = some pk) :
    pk.toNat < i := by
  apply (hwf.1.2 i hi n hn).2.2 pk.toNat
  unfold dagNodeChildIds; rw [har]; dsimp only [probToDag]
  rw [List.mem_map]; refine ⟨pk, ?_, rfl⟩
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  have hsz : k < (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).size := by
    simp only [Array.size_extract]; omega
  refine ⟨k, hsz, ?_⟩
  rw [Array.getElem_extract]
  have hlt : n.a0.toNat + k < prob.pool.size := by omega
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hpk; exact hpk

theorem probDagWf_symApp_child_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {i : Nat} {n : NodeRec} (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .symApp) (hge : 1 ≤ n.a1.toNat) (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    {k : Nat} (hk : k < n.a1.toNat - 1) {cid : UInt32}
    (hcid : prob.pool[n.a0.toNat + 1 + k]? = some cid) : cid.toNat < i := by
  apply (hwf.1.2 i hi n hn).2.2 cid.toNat
  unfold dagNodeChildIds; rw [har]; dsimp only [probToDag]
  simp only [hge, ↓reduceIte, List.mem_map]; refine ⟨cid, ?_, rfl⟩
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  have hsz : k < (prob.pool.extract (n.a0.toNat + 1) (n.a0.toNat + n.a1.toNat)).size := by
    simp only [Array.size_extract]; omega
  refine ⟨k, hsz, ?_⟩
  rw [Array.getElem_extract]
  have hlt : n.a0.toNat + 1 + k < prob.pool.size := by omega
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hcid; exact hcid

theorem pool_sum_le_v4 {a0 a1 nPool : BitVec 64} {nP : Nat}
    (hnP : nPool.toNat = nP) (hnPLt : nP < 2 ^ 60)
    (h0 : ¬ nPool.toNat < a0.toNat)
    (h1 : ¬ (2 ^ 64 - a0.toNat + nPool.toNat) % 2 ^ 64 < a1.toNat) :
    a0.toNat + a1.toNat ≤ nP := by
  rw [hnP] at h0 h1
  have hsub : (2 ^ 64 - a0.toNat + nP) % 2 ^ 64 = nP - a0.toNat := by omega
  rw [hsub] at h1; omega

private theorem bv64_pack1_spec {v : BitVec 64} (hv : v.toNat < 2 ^ 32) :
    ((1#64 ||| (v <<< 1#64)) &&& 1#64) = 1#64 ∧
    ((1#64 ||| (v <<< 1#64)) >>> 1#64) = v := by
  have hsh : (v <<< 1#64).toNat = v.toNat * 2 := by
    change (v <<< (1 : Nat)).toNat = v.toNat * 2
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hor : (1#64 ||| (v <<< 1#64)).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, hsh, show (1#64 : BitVec 64).toNat = 1 by decide]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or]
    cases j with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : (1 : Nat).testBit (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.false_or, Nat.testBit_succ, Nat.testBit_succ]
      congr 1; omega
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hor, show (1#64 : BitVec 64).toNat = 1 by decide,
      show 1 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
  · apply BitVec.eq_of_toNat_eq
    change ((1#64 ||| (v <<< 1#64)) >>> (1 : Nat)).toNat = v.toNat
    rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow]; omega

/-- `sc_read_nat_lit` satisfies `scReadNatLitSpec`. -/
theorem sc_read_nat_lit_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec) :
    ∀ xs m Q X, scReadNatLitSpec xs m Q X →
      Func.wp Γ sc_read_nat_lit_body xs m Q X := by
  rintro ⟨probPtr, sortOff, nodeOff, litOff, nLit, tid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, hso, hno, hlo, hnl, htidLt, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt
  have hsortB := hv.sort_bound
  have hnodeB := hv.node_bound
  have hlitB := hv.lit_bound
  obtain ⟨nd, hnd, ha0Eq, ha1Eq, hopEq, harEq, hsidEq⟩ := hv.node_get tid.toNat htidLt
  have hsidLt : nd.sortId.toNat < prob.sorts.size := (hwf.1.2 tid.toNat htidLt nd hnd).2.1
  obtain ⟨sr, hsr, hsrK, _⟩ := hv.sort_get nd.sortId.toNat hsidLt
  unfold Func.wp sc_read_nat_lit_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have ha0Bv : (rd32Bv64 probBytes (nodeOff + tid * 16).toNat).toNat = nd.a0.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + tid * 16).toNat =
          prob.hdr.layout.nodeOff + 16 * tid.toNat by bv_omega, ← ha0Eq]
      have ha1Bv : (rd32Bv64 probBytes (nodeOff + tid * 16 + 4).toNat).toNat = nd.a1.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + tid * 16 + 4).toNat =
          prob.hdr.layout.nodeOff + 16 * tid.toNat + 4 by bv_omega, ← ha1Eq]
      have hw2Off : (nodeOff + tid * 16 + 8).toNat =
          prob.hdr.layout.nodeOff + 16 * tid.toNat + 8 := by bv_omega
      have hopBv : (rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat &&& 65535#64).toNat =
          nd.op.toNat := by
        rw [rd32Bv64_and_65535_toNat, hw2Off, ← hopEq]
      have harBv : (rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
          nd.ar.toUInt16.toNat := by
        rw [rd32Bv64_shr16_toNat, hw2Off, ← harEq]
      have hsidBv : (rd32Bv64 probBytes (nodeOff + tid * 16 + 12).toNat).toNat =
          nd.sortId.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + tid * 16 + 12).toNat =
          prob.hdr.layout.nodeOff + 16 * tid.toNat + 12 by bv_omega, ← hsidEq]
      generalize ga0 : rd32Bv64 probBytes (nodeOff + tid * 16).toNat = a0Bv
      generalize ga1 : rd32Bv64 probBytes (nodeOff + tid * 16 + 4).toNat = a1Bv
      generalize gw2 : rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat = w2Bv
      generalize gsid : rd32Bv64 probBytes (nodeOff + tid * 16 + 12).toNat = sidBv
      rw [ga0] at ha0Bv; rw [ga1] at ha1Bv; rw [gw2] at hopBv harBv; rw [gsid] at hsidBv
      clear ga0 ga1 gw2 gsid
      sym =>
        fsteps_nogrp
        · tactic => exact hret0
        · tactic => exact hret0
        · fcall hRd32
          ftactic =>
            have hskBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
                sr.kind.toUInt32.toNat := by
              rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 4).toNat =
                prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 4 by bv_omega, ← hsrK]
            generalize gsk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = skBv
            rw [gsk] at hskBv; clear gsk
            have hopIntPos : nd.op = NodeOp.intPos.toUInt16 := by
              apply u16_eq_of_toNat
              have h1 : w2Bv &&& 65535#64 = 4#64 := by assumption
              rw [← hopBv, h1]; rfl
            have harLit : nd.ar = .literal := (arityCode_of_toNat harBv.symm).2.2.2.2.1 (by
              have h1 : w2Bv >>> (16 : BitVec 64) = 4#64 := by assumption
              rw [h1]; rfl)
            sym =>
              fsteps_nogrp
              · tactic => exact hret0
              · tactic => exact hret0
              · tactic => exact hret0
              · tactic =>
                  have hkInt : sr.kind = .int := sortKind_eq_int (by
                    have h1 : skBv = 1#64 := by assumption
                    rw [← hskBv, h1]; rfl)
                  have ha10 : nd.a1.toNat = 0 := by
                    have h1 : a1Bv = 0#64 := by assumption
                    rw [← ha1Bv, h1]; rfl
                  have hle : nd.a0.toNat + nd.a1.toNat ≤ prob.lits.size := by bv_omega
                  apply hQ 1#64; intro _
                  refine ⟨by decide, ?_⟩
                  unfold dagNatLitAt?
                  dsimp only [probToDag]
                  rw [hnd]
                  simp only [Option.bind_eq_bind, Option.bind_some, harLit, hopIntPos,
                    NodeOp.ofUInt16?_toUInt16, resolveSort_kind_int hsr hkInt]
                  have hng : ¬ nd.a0.toNat + nd.a1.toNat > prob.lits.size := by omega
                  have hex : (prob.lits.extract nd.a0.toNat
                      (nd.a0.toNat + nd.a1.toNat)).toList = [] := by
                    rw [ha10, Nat.add_zero]; exact List.eq_nil_of_length_eq_zero (by simp)
                  rw [hex]; simp [hng, nonZeroTopLimbB, limbsToNat, bne, BEq.beq]
                  exact ⟨⟨by decide, by decide⟩, beq_self_eq_true _⟩
              · fcall hRd64
                ftactic =>
                  have hkInt : sr.kind = .int := sortKind_eq_int (by
                    have h1 : skBv = 1#64 := by assumption
                    rw [← hskBv, h1]; rfl)
                  have ha11 : nd.a1.toNat = 1 := by
                    have h1 : a1Bv = 1#64 := by assumption
                    rw [← ha1Bv, h1]; rfl
                  have hle : nd.a0.toNat + nd.a1.toNat ≤ prob.lits.size := by bv_omega
                  have hoff : (litOff + a0Bv * 8).toNat =
                      prob.hdr.layout.litOff + 8 * nd.a0.toNat := by bv_omega
                  let v64 := rd64Bs probBytes (prob.hdr.layout.litOff + 8 * nd.a0.toNat)
                  have hvEq : rd64Bv64 probBytes (litOff + a0Bv * 8).toNat = v64.toBitVec := by
                    rw [hoff]; rfl
                  have hlit0 := hv.lit_get nd.a0.toNat (by omega)
                  generalize gv : rd64Bv64 probBytes (litOff + a0Bv * 8).toNat = vBv
                  rw [gv] at hvEq; clear gv
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hret0
                    · tactic => exact hret0
                    · tactic =>
                        have hvNe : v64 ≠ 0 := by
                          intro hz; apply (by assumption : ¬ vBv = 0#64)
                          rw [hvEq, hz]; rfl
                        have hvLt : vBv.toNat < 2 ^ 32 := by bv_omega
                        have hpk := bv64_pack1_spec hvLt
                        apply hQ (1#64 ||| (vBv <<< 1#64)); intro _
                        have hshEq : ((1#64 ||| (vBv <<< 1#64)) >>> (1 : BitVec 64)) = vBv := hpk.2
                        rw [hshEq]
                        refine ⟨hvLt, ?_⟩
                        unfold dagNatLitAt?
                        dsimp only [probToDag]
                        rw [hnd]
                        simp only [Option.bind_eq_bind, Option.bind_some, harLit, hopIntPos,
                          NodeOp.ofUInt16?_toUInt16, resolveSort_kind_int hsr hkInt]
                        have hng : ¬ nd.a0.toNat + nd.a1.toNat > prob.lits.size := by omega
                        have hex : (prob.lits.extract nd.a0.toNat
                            (nd.a0.toNat + nd.a1.toNat)).toList = [v64] := by
                          rw [ha11]
                          apply List.ext_getElem (by simp; omega)
                          intro k hk1 hk2
                          have hk0 : k = 0 := by simp at hk2; exact hk2
                          subst hk0
                          simp only [Array.getElem_toList, Array.getElem_extract,
                            Nat.add_zero, List.getElem_cons_zero]
                          rw [Array.getElem?_eq_getElem
                              (by omega : nd.a0.toNat < prob.lits.size),
                            Option.some.injEq] at hlit0; exact hlit0
                        have hvNat : v64.toNat = vBv.toNat := by rw [hvEq]; rfl
                        rw [hex]; simp [hng, nonZeroTopLimbB, limbsToNat, hvNe, hvNat, bne, BEq.beq]
                        exact ⟨⟨by decide, by decide⟩, beq_self_eq_true _⟩
              · tactic => exact hret0

/-- `sc_check_pool_kinds_eq` satisfies `scCheckPoolKindsEqSpec`. -/
theorem sc_check_pool_kinds_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec) :
    ∀ xs m Q X, scCheckPoolKindsEqSpec xs m Q X →
      Func.wp Γ sc_check_pool_kinds_eq_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, a0, a1, wantKind, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, hno, hpo, hpb, hallN, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt
  have hlen64 := hv.len_64
  have hsortB := hv.sort_bound
  have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound
  unfold Func.wp sc_check_pool_kinds_eq_body
  sym =>
    fcall hProbSec
    ftactic =>
      have hso : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (0 : BitVec 64).toNat)).toNat = prob.hdr.layout.sortOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.sortOff).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      generalize gso : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (0 : BitVec 64).toNat) = sortOff
      rw [gso] at hso; clear gso
      refine wp_loop_inv (ts := [i64])
        (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ a1.toNat ∧
          ∀ j < k.toNat, ∃ pk, prob.pool[a0.toNat + j]? = some pk ∧
            ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
            ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧
              sk.kind.toUInt32.toNat = wantKind.toNat)
        (fun (k, ()) _ => a1.toNat - k.toNat)
        (fun Jl hJl => ?_) (fun Jl (k, ()) ml hinv ih => ?_)
      · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by bv_omega⟩
      · rcases hinv with ⟨rfl, hkLe, hall⟩
        dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < a1.toNat := by bv_omega
              obtain ⟨pk, hpk, hpkLt⟩ := hallN k.toNat hkLt
              have hpkW := hv.pool_get (a0.toNat + k.toNat) (by omega)
              rw [hpkW, Option.some.injEq] at hpk; subst hpk
              obtain ⟨ck, hck, _, _, _, _, hckSid⟩ := hv.node_get _ hpkLt
              have hcksLt : ck.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hpkLt ck hck).2.1
              obtain ⟨sk, hsk, hskK, _⟩ := hv.sort_get ck.sortId.toNat hcksLt
              sym =>
                fcall hRd32
                fsteps_nogrp
                ftactic =>
                  have hcidEq : (rd32Bv64 probBytes (poolOff + (a0 + k) * 4).toNat).toNat =
                      (rd32Bs probBytes (prob.hdr.layout.poolOff +
                        4 * (a0.toNat + k.toNat))).toNat := by
                    rw [rd32Bv64_toNat, show (poolOff + (a0 + k) * 4).toNat =
                      prob.hdr.layout.poolOff + 4 * (a0.toNat + k.toNat) by bv_omega]
                  generalize gc : rd32Bv64 probBytes (poolOff + (a0 + k) * 4).toNat = cidBv
                  rw [gc] at hcidEq; clear gc
                  sym =>
                    fcall hRd32
                    fsteps_nogrp
                    ftactic =>
                      have hcsEq : (rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat).toNat =
                          ck.sortId.toNat := by
                        rw [rd32Bv64_toNat, show (nodeOff + cidBv * 16 + 12).toNat =
                          prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                            (prob.hdr.layout.poolOff + 4 * (a0.toNat + k.toNat))).toNat + 12 by
                          bv_omega, ← hckSid]
                      generalize gcs : rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat = csidBv
                      rw [gcs] at hcsEq; clear gcs
                      sym =>
                        fcall hRd32
                        ftactic =>
                          have hckEq : (rd32Bv64 probBytes (sortOff + csidBv * 16 +
                            4).toNat).toNat =
                              sk.kind.toUInt32.toNat := by
                            rw [rd32Bv64_toNat, show (sortOff + csidBv * 16 + 4).toNat =
                              prob.hdr.layout.sortOff + 16 * ck.sortId.toNat + 4 by bv_omega,
                              ← hskK]
                          generalize gck : rd32Bv64 probBytes (sortOff + csidBv * 16 + 4).toNat =
                            ckBv
                          rw [gck] at hckEq; clear gck
                          sym =>
                            fsteps_nogrp
                            · tactic => exact hret0
                            · tactic => bv_omega
                            · tactic =>
                                have hckW : ckBv = wantKind := by assumption
                                have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                refine ⟨rfl, by omega, fun j hj => ?_⟩
                                rw [hk1] at hj
                                by_cases hje : j < k.toNat
                                · exact hall j hje
                                · have hjEq : j = k.toNat := by omega
                                  subst hjEq
                                  exact ⟨_, hpkW, ck, hck, sk, hsk, by rw [← hckEq, hckW]⟩
          · tactic =>
              have hkEq : k.toNat = a1.toNat := by bv_omega
              rw [hkEq] at hall
              exact hQ 1#64 (Or.inr rfl) fun _ => hall

/-- `sc_check_pool_sorts_eq` satisfies `scCheckPoolSortsEqSpec`. -/
theorem sc_check_pool_sorts_eq_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scCheckPoolSortsEqSpec xs m Q X →
      Func.wp Γ sc_check_pool_sorts_eq_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, a0, a1, wantSid, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hno, hpo, hpb, hallN, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt
  have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound
  unfold Func.wp sc_check_pool_sorts_eq_body
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ a1.toNat ∧
      ∀ j < k.toNat, ∃ pk, prob.pool[a0.toNat + j]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧ ck.sortId.toNat = wantSid.toNat)
    (fun (k, ()) _ => a1.toNat - k.toNat)
    (fun Jl hJl => ?_) (fun Jl (k, ()) ml hinv ih => ?_)
  · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by bv_omega⟩
  · rcases hinv with ⟨rfl, hkLe, hall⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < a1.toNat := by bv_omega
          obtain ⟨pk, hpk, hpkLt⟩ := hallN k.toNat hkLt
          have hpkW := hv.pool_get (a0.toNat + k.toNat) (by omega)
          rw [hpkW, Option.some.injEq] at hpk; subst hpk
          obtain ⟨ck, hck, _, _, _, _, hckSid⟩ := hv.node_get _ hpkLt
          sym =>
            fcall hRd32
            fsteps_nogrp
            ftactic =>
              have hcidEq : (rd32Bv64 probBytes (poolOff + (a0 + k) * 4).toNat).toNat =
                  (rd32Bs probBytes (prob.hdr.layout.poolOff +
                    4 * (a0.toNat + k.toNat))).toNat := by
                rw [rd32Bv64_toNat, show (poolOff + (a0 + k) * 4).toNat =
                  prob.hdr.layout.poolOff + 4 * (a0.toNat + k.toNat) by bv_omega]
              generalize gc : rd32Bv64 probBytes (poolOff + (a0 + k) * 4).toNat = cidBv
              rw [gc] at hcidEq; clear gc
              sym =>
                fcall hRd32
                ftactic =>
                  have hcsEq : (rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat).toNat =
                      ck.sortId.toNat := by
                    rw [rd32Bv64_toNat, show (nodeOff + cidBv * 16 + 12).toNat =
                      prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                        (prob.hdr.layout.poolOff + 4 * (a0.toNat + k.toNat))).toNat + 12 by
                      bv_omega, ← hckSid]
                  generalize gcs : rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat = csidBv
                  rw [gcs] at hcsEq; clear gcs
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hret0
                    · tactic => bv_omega
                    · tactic =>
                        have hcsW : csidBv = wantSid := by assumption
                        have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                        refine ⟨rfl, by omega, fun j hj => ?_⟩
                        rw [hk1] at hj
                        by_cases hje : j < k.toNat
                        · exact hall j hje
                        · have hjEq : j = k.toNat := by omega
                          subst hjEq
                          exact ⟨_, hpkW, ck, hck, by rw [← hcsEq, hcsW]⟩
      · tactic =>
          have hkEq : k.toNat = a1.toNat := by bv_omega
          rw [hkEq] at hall
          exact hQ 1#64 (Or.inr rfl) fun _ => hall

/-- `sc_check_pool_bv_concat` satisfies `scCheckPoolBvConcatSpec`. -/
theorem sc_check_pool_bv_concat_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec) :
    ∀ xs m Q X, scCheckPoolBvConcatSpec xs m Q X →
      Func.wp Γ sc_check_pool_bv_concat_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, poolOff, a0, a1, rwBv, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, hno, hpo, hpb, hrw32, hallN, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt
  have hlen64 := hv.len_64
  have hsortB := hv.sort_bound
  have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound
  unfold Func.wp sc_check_pool_bv_concat_body
  sym =>
    fcall hProbSec
    ftactic =>
      have hso : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
          (0 : BitVec 64).toNat)).toNat = prob.hdr.layout.sortOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.sortOff).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      generalize gso : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (0 : BitVec 64).toNat) = sortOff
      rw [gso] at hso; clear gso
      refine wp_loop_inv (ts := [i64, i64])
        (fun (sumW, k, ()) ml => ml = mem ∧ k.toNat ≤ a1.toNat ∧ sumW.toNat ≤ rwBv.toNat ∧
          sumW.toNat = poolBvWidthSum prob a0.toNat k.toNat ∧
          ∀ j < k.toNat, ∃ pk, prob.pool[a0.toNat + j]? = some pk ∧
            ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
            ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = .bv)
        (fun (_, k, ()) _ => a1.toNat - k.toNat)
        (fun Jl hJl => ?_) (fun Jl (sumW, k, ()) ml hinv ih => ?_)
      · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl, fun _ h =>
          by bv_omega⟩
      · rcases hinv with ⟨rfl, hkLe, hsumLe, hsumEq, hall⟩
        dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < a1.toNat := by bv_omega
              obtain ⟨pk, hpk, hpkLt⟩ := hallN k.toNat hkLt
              have hpkW := hv.pool_get (a0.toNat + k.toNat) (by omega)
              rw [hpkW, Option.some.injEq] at hpk; subst hpk
              obtain ⟨ck, hck, _, _, _, _, hckSid⟩ := hv.node_get _ hpkLt
              have hcksLt : ck.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hpkLt ck hck).2.1
              obtain ⟨sk, hsk, hskK, hskA⟩ := hv.sort_get ck.sortId.toNat hcksLt
              sym =>
                fcall hRd32
                fsteps_nogrp
                ftactic =>
                  have hcidEq : (rd32Bv64 probBytes (poolOff + (a0 + k) * 4).toNat).toNat =
                      (rd32Bs probBytes (prob.hdr.layout.poolOff +
                        4 * (a0.toNat + k.toNat))).toNat := by
                    rw [rd32Bv64_toNat, show (poolOff + (a0 + k) * 4).toNat =
                      prob.hdr.layout.poolOff + 4 * (a0.toNat + k.toNat) by bv_omega]
                  generalize gc : rd32Bv64 probBytes (poolOff + (a0 + k) * 4).toNat = cidBv
                  rw [gc] at hcidEq; clear gc
                  sym =>
                    fcall hRd32
                    fsteps_nogrp
                    ftactic =>
                      have hcsEq : (rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat).toNat =
                          ck.sortId.toNat := by
                        rw [rd32Bv64_toNat, show (nodeOff + cidBv * 16 + 12).toNat =
                          prob.hdr.layout.nodeOff + 16 * (rd32Bs probBytes
                            (prob.hdr.layout.poolOff + 4 * (a0.toNat + k.toNat))).toNat + 12 by
                          bv_omega, ← hckSid]
                      generalize gcs : rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat = csidBv
                      rw [gcs] at hcsEq; clear gcs
                      sym =>
                        fcall hRd32
                        ftactic =>
                          have hckEq : (rd32Bv64 probBytes (sortOff + csidBv * 16 +
                            4).toNat).toNat =
                              sk.kind.toUInt32.toNat := by
                            rw [rd32Bv64_toNat, show (sortOff + csidBv * 16 + 4).toNat =
                              prob.hdr.layout.sortOff + 16 * ck.sortId.toNat + 4 by bv_omega,
                              ← hskK]
                          generalize gck : rd32Bv64 probBytes (sortOff + csidBv * 16 + 4).toNat =
                            ckBv
                          rw [gck] at hckEq; clear gck
                          sym =>
                            fsteps_nogrp
                            · tactic => exact hret0
                            · fcall hRd32
                              ftactic =>
                                have hcwEq : (rd32Bv64 probBytes (sortOff + csidBv * 16 +
                                  8).toNat).toNat =
                                    sk.a.toNat := by
                                  rw [rd32Bv64_toNat, show (sortOff + csidBv * 16 + 8).toNat =
                                    prob.hdr.layout.sortOff + 16 * ck.sortId.toNat + 8 by bv_omega,
                                    ← hskA]
                                generalize gcw : rd32Bv64 probBytes (sortOff + csidBv * 16 +
                                  8).toNat = cwBv
                                rw [gcw] at hcwEq; clear gcw
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact hret0
                                  · tactic => bv_omega
                                  · tactic =>
                                      have hskBv : sk.kind = .bv := sortKind_eq_bv (by
                                        have h1 : ckBv = 3#64 := by assumption
                                        rw [← hckEq, h1]; rfl)
                                      have hcwLe : cwBv.toNat ≤ rwBv.toNat - sumW.toNat := by
                                        bv_omega
                                      have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                      have hsum1 : (sumW + cwBv).toNat = sumW.toNat + sk.a.toNat :=
                                        by
                                        bv_omega
                                      have hstep : poolBvWidthSum prob a0.toNat (k.toNat + 1) =
                                          poolBvWidthSum prob a0.toNat k.toNat + sk.a.toNat := by
                                        rw [poolBvWidthSum_append_one]
                                        simp [poolBvWidthSum, hpkW, hck, hsk]
                                      refine ⟨rfl, by omega, by omega, ?_, fun j hj => ?_⟩
                                      · rw [hk1, hstep, hsum1, hsumEq]
                                      · rw [hk1] at hj
                                        by_cases hje : j < k.toNat
                                        · exact hall j hje
                                        · have hjEq : j = k.toNat := by omega
                                          subst hjEq
                                          exact ⟨_, hpkW, ck, hck, sk, hsk, hskBv⟩
          · ftactic =>
              refine wp_ret_val_grp fun J hJ => ?_
              sym =>
                fsteps
                · tactic =>
                    have hkEq : k.toNat = a1.toNat := by bv_omega
                    have hswEq : sumW = rwBv := by assumption
                    apply hQ 1#64 (Or.inr rfl); intro _
                    rw [hkEq] at hall hsumEq
                    exact ⟨hall, by rw [← hsumEq, hswEq]⟩
                · tactic => exact hret0

theorem nodeOp_ofUInt16?_of_toNat {op : UInt16} (o : NodeOp)
    (h : op.toNat = o.toUInt16.toNat) : NodeOp.ofUInt16? op = some o := by
  rw [u16_eq_of_toNat h, NodeOp.ofUInt16?_toUInt16]

/-! ## Zero-`framecalc` Branch & Return Combinators -/

theorem wp_ret_cmp1_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a x : BitVec 64} (h0 : Q (0#64, ()) m) (h1 : a = x → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm x, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption)
    · tactic => exact h0

theorem wp_ret_cmp1_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} (h0 : Q (0#64, ()) m) (h1 : a = b → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption)
    · tactic => exact h0

theorem wp_ret_cmp2_ii {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a x b y : BitVec 64} (h0 : Q (0#64, ()) m) (h1 : a = x → b = y → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm x, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b, Arg.imm y, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
            (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption) (by assumption)
    · tactic => exact h0
    · tactic => exact h0

theorem wp_ret_cmp2_iv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a x b c : BitVec 64} (h0 : Q (0#64, ()) m) (h1 : a = x → b = c → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm x, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b, Arg.var c, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
            (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption) (by assumption)
    · tactic => exact h0
    · tactic => exact h0

theorem wp_ret_cmp2_vi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c y : BitVec 64} (h0 : Q (0#64, ()) m) (h1 : a = b → c = y → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var c, Arg.imm y, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
            (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption) (by assumption)
    · tactic => exact h0
    · tactic => exact h0

theorem wp_ret_cmp2_vv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c d : BitVec 64} (h0 : Q (0#64, ()) m) (h1 : a = b → c = d → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var c, Arg.var d, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
            (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption) (by assumption)
    · tactic => exact h0
    · tactic => exact h0

theorem wp_ret_cmp3_iii {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a x b y c z : BitVec 64} (h0 : Q (0#64, ()) m)
    (h1 : a = x → b = y → c = z → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm x, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b, Arg.imm y, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2)
                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var c, Arg.imm z, ())) fun ⟨c3,
                  ⟨⟩⟩ =>
                  .jnz (Arg.var c3) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
                (.jump J (Arg.imm 0, ())))
            (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption) (by assumption) (by assumption)
    · tactic => exact h0
    · tactic => exact h0
    · tactic => exact h0

theorem wp_ret_cmp3_ivv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a x b c d e : BitVec 64} (h0 : Q (0#64, ()) m)
    (h1 : a = x → b = c → d = e → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm x, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b, Arg.var c, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2)
                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var d, Arg.var e, ())) fun ⟨c3,
                  ⟨⟩⟩ =>
                  .jnz (Arg.var c3) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
                (.jump J (Arg.imm 0, ())))
            (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption) (by assumption) (by assumption)
    · tactic => exact h0
    · tactic => exact h0
    · tactic => exact h0

theorem wp_ret_cmp3_ivi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a x b c d z : BitVec 64} (h0 : Q (0#64, ()) m)
    (h1 : a = x → b = c → d = z → Q (1#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm x, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var b, Arg.var c, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2)
                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var d, Arg.imm z, ())) fun ⟨c3,
                  ⟨⟩⟩ =>
                  .jnz (Arg.var c3) (.jump J (Arg.imm 1, ())) (.jump J (Arg.imm 0, ())))
                (.jump J (Arg.imm 0, ())))
            (.jump J (Arg.imm 0, ())))) m := by
  refine wp_ret_val_grp fun J hJ => ?_
  sym =>
    fsteps
    · tactic => exact h1 (by assumption) (by assumption) (by assumption)
    · tactic => exact h0
    · tactic => exact h0
    · tactic => exact h0

theorem wp_if_op_range {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op lo hi : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : lo.toNat ≤ op.toNat → op.toNat ≤ hi.toNat → wp Γ Q X eT m)
    (hF : wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eF) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var op, Arg.imm lo, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1)
            (.let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var op, Arg.imm hi, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) eT (.jump J ()))
            (.jump J ()))) m := by
  refine wp_join_grp_mem (fun _ => True) (fun _ _ => hF) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega) (by bv_omega)
    · tactic => exact trivial
    · tactic => exact trivial

theorem wp_if_op_or2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op x1 x2 : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op = x1 ∨ op = x2 → wp Γ Q X eT m)
    (hF : op ≠ x1 → op ≠ x2 → wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eT) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x1, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1) (.jump J ())
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x2, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J ()) eF))) m := by
  refine wp_join_grp_mem (fun _ => op = x1 ∨ op = x2) (fun _ h => hT h) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (by assumption)
    · tactic => exact hF (by assumption) (by assumption)

theorem wp_if_op_or3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op x1 x2 x3 : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op = x1 ∨ op = x2 ∨ op = x3 → wp Γ Q X eT m)
    (hF : op ≠ x1 → op ≠ x2 → op ≠ x3 → wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eT) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x1, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1) (.jump J ())
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x2, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J ())
                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x3,
                  ())) fun ⟨c3, ⟨⟩⟩ =>
                  .jnz (Arg.var c3) (.jump J ()) eF)))) m := by
  refine wp_join_grp_mem (fun _ => op = x1 ∨ op = x2 ∨ op = x3) (fun _ h => hT h) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (by assumption))
    · tactic => exact hF (by assumption) (by assumption) (by assumption)

theorem wp_if_op_or6 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {op x1 x2 x3 x4 x5 x6 : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : op = x1 ∨ op = x2 ∨ op = x3 ∨ op = x4 ∨ op = x5 ∨ op = x6 → wp Γ Q X eT m)
    (hF : wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eT) .nil)
      (fun ⟨J, ⟨⟩⟩ =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x1, ())) fun ⟨c1, ⟨⟩⟩ =>
          .jnz (Arg.var c1) (.jump J ())
            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x2, ())) fun ⟨c2,
              ⟨⟩⟩ =>
              .jnz (Arg.var c2) (.jump J ())
                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x3,
                  ())) fun ⟨c3, ⟨⟩⟩ =>
                  .jnz (Arg.var c3) (.jump J ())
                    (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x4,
                      ())) fun ⟨c4, ⟨⟩⟩ =>
                      .jnz (Arg.var c4) (.jump J ())
                        (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x5,
                          ())) fun ⟨c5, ⟨⟩⟩ =>
                          .jnz (Arg.var c5) (.jump J ())
                            (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var op, Arg.imm x6,
                              ())) fun ⟨c6, ⟨⟩⟩ =>
                              .jnz (Arg.var c6) (.jump J ()) eF))))))) m := by
  refine wp_join_grp_mem
    (fun _ => op = x1 ∨ op = x2 ∨ op = x3 ∨ op = x4 ∨ op = x5 ∨ op = x6)
    (fun _ h => hT h) fun J hJ => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl (by assumption)
    · tactic => exact Or.inr (Or.inl (by assumption))
    · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))
    · tactic => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by assumption)))))
    · tactic => exact hF

private theorem inline2_range_bool {prob : SundanceProb} {nd c0 c1 : NodeRec} {sr sk0 sk1 : SortRec}
    (h1 : 9 ≤ nd.op.toNat) (h2 : nd.op.toNat ≤ 12)
    (hc0 : prob.nodes[nd.a0.toNat]? = some c0) (hc1 : prob.nodes[nd.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hP : sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool) : ProbInline2Typed prob nd sr := by
  refine ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
  have : nd.op.toNat = 9 ∨ nd.op.toNat = 10 ∨ nd.op.toNat = 11 ∨ nd.op.toNat = 12 := by omega
  rcases this with h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .and h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .or h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .xor h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .implies h]; exact hP

private theorem inline2_range_intArith {prob : SundanceProb} {nd c0 c1 : NodeRec}
    {sr sk0 sk1 : SortRec} (h1 : 34 ≤ nd.op.toNat) (h2 : nd.op.toNat ≤ 40)
    (hc0 : prob.nodes[nd.a0.toNat]? = some c0) (hc1 : prob.nodes[nd.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hP : sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .int) : ProbInline2Typed prob nd sr := by
  refine ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
  have : nd.op.toNat = 34 ∨ nd.op.toNat = 35 ∨ nd.op.toNat = 36 ∨ nd.op.toNat = 37 ∨
      nd.op.toNat = 38 ∨ nd.op.toNat = 39 ∨ nd.op.toNat = 40 := by omega
  rcases this with h | h | h | h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .intAdd h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intSub h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intMul h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intDiv h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intMod h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intDivTotal h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intModTotal h]; exact hP

private theorem inline2_range_intRel {prob : SundanceProb} {nd c0 c1 : NodeRec}
    {sr sk0 sk1 : SortRec} (h1 : 41 ≤ nd.op.toNat) (h2 : nd.op.toNat ≤ 44)
    (hc0 : prob.nodes[nd.a0.toNat]? = some c0) (hc1 : prob.nodes[nd.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hP : sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .bool) : ProbInline2Typed prob nd sr := by
  refine ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
  have : nd.op.toNat = 41 ∨ nd.op.toNat = 42 ∨ nd.op.toNat = 43 ∨ nd.op.toNat = 44 := by omega
  rcases this with h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .intLe h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intLt h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intGe h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .intGt h]; exact hP

private theorem inline2_range_realArith {prob : SundanceProb} {nd c0 c1 : NodeRec}
    {sr sk0 sk1 : SortRec} (h1 : 53 ≤ nd.op.toNat) (h2 : nd.op.toNat ≤ 57)
    (hc0 : prob.nodes[nd.a0.toNat]? = some c0) (hc1 : prob.nodes[nd.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hP : sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .real) : ProbInline2Typed prob nd sr := by
  refine ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
  have : nd.op.toNat = 53 ∨ nd.op.toNat = 54 ∨ nd.op.toNat = 55 ∨ nd.op.toNat = 56 ∨
      nd.op.toNat = 57 := by omega
  rcases this with h | h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .realAdd h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .realSub h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .realMul h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .realDiv h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .realDivTotal h]; exact hP

private theorem inline2_range_realRel {prob : SundanceProb} {nd c0 c1 : NodeRec}
    {sr sk0 sk1 : SortRec} (h1 : 58 ≤ nd.op.toNat) (h2 : nd.op.toNat ≤ 61)
    (hc0 : prob.nodes[nd.a0.toNat]? = some c0) (hc1 : prob.nodes[nd.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hP : sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .bool) : ProbInline2Typed prob nd sr := by
  refine ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
  have : nd.op.toNat = 58 ∨ nd.op.toNat = 59 ∨ nd.op.toNat = 60 ∨ nd.op.toNat = 61 := by omega
  rcases this with h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .realLe h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .realLt h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .realGe h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .realGt h]; exact hP

private theorem inline2_range_bvBin {prob : SundanceProb} {nd c0 c1 : NodeRec}
    {sr sk0 sk1 : SortRec} (h1 : 67 ≤ nd.op.toNat) (h2 : nd.op.toNat ≤ 83)
    (hc0 : prob.nodes[nd.a0.toNat]? = some c0) (hc1 : prob.nodes[nd.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hP : sk0.kind = .bv ∧ c0.sortId = c1.sortId ∧ c0.sortId = nd.sortId) :
    ProbInline2Typed prob nd sr := by
  refine ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
  have : nd.op.toNat = 67 ∨ nd.op.toNat = 68 ∨ nd.op.toNat = 69 ∨ nd.op.toNat = 70 ∨
      nd.op.toNat = 71 ∨ nd.op.toNat = 72 ∨ nd.op.toNat = 73 ∨ nd.op.toNat = 74 ∨
      nd.op.toNat = 75 ∨ nd.op.toNat = 76 ∨ nd.op.toNat = 77 ∨ nd.op.toNat = 78 ∨
      nd.op.toNat = 79 ∨ nd.op.toNat = 80 ∨ nd.op.toNat = 81 ∨ nd.op.toNat = 82 ∨
      nd.op.toNat = 83 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .bvand h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvor h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvxor h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvnand h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvnor h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvxnor h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvadd h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsub h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvmul h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvudiv h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvurem h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsdiv h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsrem h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsmod h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvshl h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvlshr h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvashr h]; exact hP

private theorem inline2_range_bvPred {prob : SundanceProb} {nd c0 c1 : NodeRec}
    {sr sk0 sk1 : SortRec} (h1 : 92 ≤ nd.op.toNat) (h2 : nd.op.toNat ≤ 106)
    (hc0 : prob.nodes[nd.a0.toNat]? = some c0) (hc1 : prob.nodes[nd.a1.toNat]? = some c1)
    (hsk0 : prob.sorts[c0.sortId.toNat]? = some sk0)
    (hsk1 : prob.sorts[c1.sortId.toNat]? = some sk1)
    (hP : sk0.kind = .bv ∧ c0.sortId = c1.sortId ∧ sr.kind = .bool) :
    ProbInline2Typed prob nd sr := by
  refine ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
  have : nd.op.toNat = 92 ∨ nd.op.toNat = 93 ∨ nd.op.toNat = 94 ∨ nd.op.toNat = 95 ∨
      nd.op.toNat = 96 ∨ nd.op.toNat = 97 ∨ nd.op.toNat = 98 ∨ nd.op.toNat = 99 ∨
      nd.op.toNat = 100 ∨ nd.op.toNat = 101 ∨ nd.op.toNat = 102 ∨ nd.op.toNat = 103 ∨
      nd.op.toNat = 104 ∨ nd.op.toNat = 105 ∨ nd.op.toNat = 106 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [nodeOp_ofUInt16?_of_toNat .bvult h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvule h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvugt h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvuge h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvslt h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsle h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsgt h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsge h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvuaddo h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsaddo h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvumulo h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsmulo h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvusubo h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvssubo h]; exact hP
  · rw [nodeOp_ofUInt16?_of_toNat .bvsdivo h]; exact hP

/-- `sc_check_inline1_typed` satisfies `scCheckInline1TypedSpec`. -/
theorem sc_check_inline1_typed_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hDtSym : Γ.Has "sc_check_dt_tester_sym" scCheckDtTesterSymSpec) :
    ∀ xs m Q X, scCheckInline1TypedSpec xs m Q X →
      Func.wp Γ sc_check_inline1_typed_body xs m Q X := by
  rintro ⟨probPtr, i, sortOff, symOff, nodeOff, poolOff, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, n, sr, R, hm, hprob, hwf, hiLt, hn, har, hsr, hso, hsy, hno, hpo, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hsortB := hv.sort_bound; have hnodeB := hv.node_bound
  obtain ⟨nd, hnd, ha0Eq, ha1Eq, hopEq, _, hsidEq⟩ := hv.node_get i.toNat hiLt
  rw [hnd, Option.some.injEq] at hn; subst hn
  have hsidLt : nd.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hiLt nd hnd).2.1
  obtain ⟨sr', hsr', hsrK, _⟩ := hv.sort_get nd.sortId.toNat hsidLt
  rw [hsr', Option.some.injEq] at hsr; subst hsr
  have hc0Lt : nd.a0.toNat < prob.nodes.size :=
    Nat.lt_trans (probDagWf_inline1_lt hwf hiLt hnd har) hiLt
  obtain ⟨c0, hc0, _, _, _, _, hc0Sid⟩ := hv.node_get nd.a0.toNat hc0Lt
  have hc0sLt : c0.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hc0Lt c0 hc0).2.1
  obtain ⟨sk0, hsk0, hsk0K, _⟩ := hv.sort_get c0.sortId.toNat hc0sLt
  unfold Func.wp sc_check_inline1_typed_body
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      have ha0Bv : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = nd.a0.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat by bv_omega, ← ha0Eq]
      have ha1Bv : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = nd.a1.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16 + 4).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 4 by bv_omega, ← ha1Eq]
      have hopBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64).toNat =
          nd.op.toNat := by
        rw [rd32Bv64_and_65535_toNat, show (nodeOff + i * 16 + 8).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 8 by bv_omega, ← hopEq]
      have hsidBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat =
          nd.sortId.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16 + 12).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 12 by bv_omega, ← hsidEq]
      generalize ga0 : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
      generalize ga1 : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
      generalize gop : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64 = opBv
      generalize gsid : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
      rw [ga0] at ha0Bv; rw [ga1] at ha1Bv; rw [gop] at hopBv; rw [gsid] at hsidBv
      clear ga0 ga1 gop gsid
      sym =>
        fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
        ftactic =>
          have hrkBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
              sr'.kind.toUInt32.toNat := by
            rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 4).toNat =
              prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 4 by bv_omega, ← hsrK]
          have hcs0Bv : (rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat).toNat =
              c0.sortId.toNat := by
            rw [rd32Bv64_toNat, show (nodeOff + a0Bv * 16 + 12).toNat =
              prob.hdr.layout.nodeOff + 16 * nd.a0.toNat + 12 by bv_omega, ← hc0Sid]
          generalize grk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
          generalize gcs0 : rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat = cs0Bv
          rw [grk] at hrkBv; rw [gcs0] at hcs0Bv; clear grk gcs0
          sym =>
            fcall hRd32
            ftactic =>
              have hck0Bv : (rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 4).toNat).toNat =
                  sk0.kind.toUInt32.toNat := by
                rw [rd32Bv64_toNat, show (sortOff + cs0Bv * 16 + 4).toNat =
                  prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 4 by bv_omega, ← hsk0K]
              generalize gck0 : rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 4).toNat = ck0Bv
              rw [gck0] at hck0Bv; clear gck0
              have hret1 (h : ProbInline1Typed prob nd sr') : Q (1#64, ()) mem :=
                hQ 1#64 (Or.inr rfl) fun _ => h
              refine wp_let_cmp_eq_imm_split (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 =>
                ?_) fun _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                rw [nodeOp_ofUInt16?_of_toNat .not (by rw [← hopBv, hop]; rfl)]
                exact ⟨sortKind_eq_bool (by rw [← hck0Bv, h1]; rfl),
                       sortKind_eq_bool (by rw [← hrkBv, h2]; rfl)⟩
              refine wp_let_cmp_eq_imm_split (fun hop => wp_ret_cmp1_var hret0 fun h1 =>
                ?_) fun _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                rw [nodeOp_ofUInt16?_of_toNat .purify (by rw [← hopBv, hop]; rfl)]
                exact u32_eq_of_toNat (by rw [← hcs0Bv, ← hsidBv, h1])
              refine wp_if_op_or6 (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 => ?_) ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                have hk0 := sortKind_eq_int (by rw [← hck0Bv, h1]; rfl)
                have hkr := sortKind_eq_int (by rw [← hrkBv, h2]; rfl)
                rcases hop with h | h | h | h | h | h
                · rw [nodeOp_ofUInt16?_of_toNat .intNegOp (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .intAbs (by rw [← hopBv, h]; rfl)]; exact ⟨hk0, hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .intPow2 (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .intLog2 (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .intDivByZero (by rw [← hopBv, h]; rfl)];
                    exact ⟨hk0, hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .modByZero (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hkr⟩
              refine wp_let_cmp_eq_imm_split (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 =>
                ?_) fun _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                rw [nodeOp_ofUInt16?_of_toNat .intIsPow2 (by rw [← hopBv, hop]; rfl)]
                exact ⟨sortKind_eq_int (by rw [← hck0Bv, h1]; rfl),
                       sortKind_eq_bool (by rw [← hrkBv, h2]; rfl)⟩
              refine wp_let_cmp_eq_imm_split (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 =>
                ?_) fun _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                rw [nodeOp_ofUInt16?_of_toNat .toReal (by rw [← hopBv, hop]; rfl)]
                exact ⟨sortKind_eq_int (by rw [← hck0Bv, h1]; rfl),
                       sortKind_eq_real (by rw [← hrkBv, h2]; rfl)⟩
              refine wp_let_cmp_eq_imm_split (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 =>
                ?_) fun _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                rw [nodeOp_ofUInt16?_of_toNat .toInt (by rw [← hopBv, hop]; rfl)]
                exact ⟨sortKind_eq_real (by rw [← hck0Bv, h1]; rfl),
                       sortKind_eq_int (by rw [← hrkBv, h2]; rfl)⟩
              refine wp_let_cmp_eq_imm_split (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 =>
                ?_) fun _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                rw [nodeOp_ofUInt16?_of_toNat .isInt (by rw [← hopBv, hop]; rfl)]
                exact ⟨sortKind_eq_real (by rw [← hck0Bv, h1]; rfl),
                       sortKind_eq_bool (by rw [← hrkBv, h2]; rfl)⟩
              refine wp_if_op_or3 (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 => ?_) fun _ _ _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                have hk0 := sortKind_eq_real (by rw [← hck0Bv, h1]; rfl)
                have hkr := sortKind_eq_real (by rw [← hrkBv, h2]; rfl)
                rcases hop with h | h | h
                · rw [nodeOp_ofUInt16?_of_toNat .realNegOp (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .realAbs (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .realDivByZero (by rw [← hopBv, h]; rfl)];
                    exact ⟨hk0, hkr⟩
              refine wp_if_op_or2 (fun hop => wp_ret_cmp2_iv hret0 fun h1 h2 => ?_) fun _ _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                have hk0 := sortKind_eq_bv (by rw [← hck0Bv, h1]; rfl)
                have hsidE : c0.sortId = nd.sortId :=
                  u32_eq_of_toNat (by rw [← hcs0Bv, ← hsidBv, h2])
                rcases hop with h | h
                · rw [nodeOp_ofUInt16?_of_toNat .bvnot (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hsidE⟩
                · rw [nodeOp_ofUInt16?_of_toNat .bvneg (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hsidE⟩
              refine wp_let_cmp_eq_imm_split (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 =>
                ?_) fun _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                rw [nodeOp_ofUInt16?_of_toNat .bvnego (by rw [← hopBv, hop]; rfl)]
                exact ⟨sortKind_eq_bv (by rw [← hck0Bv, h1]; rfl),
                       sortKind_eq_bool (by rw [← hrkBv, h2]; rfl)⟩
              refine wp_if_op_or3 (fun hop => wp_ret_cmp2_ii hret0 fun h1 h2 => ?_) fun _ _ _ => ?_
              · refine hret1 ⟨c0, hc0, sk0, hsk0, ?_⟩
                have hk0 := sortKind_eq_bv (by rw [← hck0Bv, h1]; rfl)
                have hkr := sortKind_eq_int (by rw [← hrkBv, h2]; rfl)
                rcases hop with h | h | h
                · rw [nodeOp_ofUInt16?_of_toNat .ubvToInt (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .sbvToInt (by rw [← hopBv, h]; rfl)]; exact ⟨hk0,
                    hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .bvSize (by rw [← hopBv, h]; rfl)]; exact ⟨hk0, hkr⟩
              refine wp_let_cmp_eq_imm_split (fun hop =>
                wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) fun _ => ?_
              · have hsrB := prob_sort_b_eq hprob hsidLt hsr'
                sym =>
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hebBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 12).toNat).toNat =
                      sr'.b.toNat := by
                      rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 12).toNat =
                        prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 12 by bv_omega, ← hsrB]
                    generalize geb : rd32Bv64 probBytes (sortOff + sidBv * 16 + 12).toNat =
                      elemSidBv
                    rw [geb] at hebBv; clear geb
                    exact wp_ret_cmp1_var hret0 fun hcs => hret1 ⟨c0, hc0, sk0, hsk0, by
                      rw [nodeOp_ofUInt16?_of_toNat .arrayConst (by rw [← hopBv, hop]; rfl)]
                      exact ⟨sortKind_eq_array (by rw [← hrkBv, hrk]; rfl),
                             u32_eq_of_toNat (by rw [← hcs0Bv, ← hebBv, hcs])⟩⟩
              refine wp_let_cmp_eq_imm_split (fun hop =>
                wp_let_cmp_ne_imm_ret0 hret0 fun hck =>
                wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) fun _ => by sym => fsteps; tactic =>
                  exact hret0
              sym =>
                fcall hDtSym
                rename_i rc hrc01 hrcOk
                tactic =>
                  apply hQ rc hrc01; intro hrc1
                  refine ⟨c0, hc0, sk0, hsk0, ?_⟩
                  rw [nodeOp_ofUInt16?_of_toNat .dtTester (by rw [← hopBv, hop]; rfl)]
                  refine ⟨sortKind_eq_dt (by rw [← hck0Bv, hck]; rfl),
                          sortKind_eq_bool (by rw [← hrkBv, hrk]; rfl), ?_⟩
                  simpa [ha1Bv] using hrcOk hrc1

/-- `sc_check_inline2_typed` satisfies `scCheckInline2TypedSpec`. -/
theorem sc_check_inline2_typed_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hNatLit : Γ.Has "sc_read_nat_lit" scReadNatLitSpec) :
    ∀ xs m Q X, scCheckInline2TypedSpec xs m Q X →
      Func.wp Γ sc_check_inline2_typed_body xs m Q X := by
  rintro ⟨probPtr, i, sortOff, nodeOff, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, n, sr, R, hm, hprob, hwf, hiLt, hn, har, hsr, hso, hno, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound
  obtain ⟨nd, hnd, ha0Eq, ha1Eq, hopEq, _, hsidEq⟩ := hv.node_get i.toNat hiLt
  rw [hnd, Option.some.injEq] at hn; subst hn
  have hsidLt : nd.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hiLt nd hnd).2.1
  obtain ⟨sr', hsr', hsrK, hsrA⟩ := hv.sort_get nd.sortId.toNat hsidLt
  rw [hsr', Option.some.injEq] at hsr; subst hsr
  have ⟨hc0Lt', hc1Lt'⟩ := probDagWf_inline2_lt hwf hiLt hnd har
  have hc0Lt : nd.a0.toNat < prob.nodes.size := Nat.lt_trans hc0Lt' hiLt
  have hc1Lt : nd.a1.toNat < prob.nodes.size := Nat.lt_trans hc1Lt' hiLt
  obtain ⟨c0, hc0, _, _, _, _, hc0Sid⟩ := hv.node_get nd.a0.toNat hc0Lt
  obtain ⟨c1, hc1, _, _, _, _, hc1Sid⟩ := hv.node_get nd.a1.toNat hc1Lt
  have hc0sLt : c0.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hc0Lt c0 hc0).2.1
  have hc1sLt : c1.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hc1Lt c1 hc1).2.1
  obtain ⟨sk0, hsk0, hsk0K, hsk0A⟩ := hv.sort_get c0.sortId.toNat hc0sLt
  obtain ⟨sk1, hsk1, hsk1K, hsk1A⟩ := hv.sort_get c1.sortId.toNat hc1sLt
  unfold Func.wp sc_check_inline2_typed_body
  sym =>
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    fsteps_nogrp; fcall hRd32; fsteps_nogrp
    ftactic =>
      have ha0Bv : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = nd.a0.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat by bv_omega, ← ha0Eq]
      have ha1Bv : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = nd.a1.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16 + 4).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 4 by bv_omega, ← ha1Eq]
      have hopBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64).toNat =
          nd.op.toNat := by
        rw [rd32Bv64_and_65535_toNat, show (nodeOff + i * 16 + 8).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 8 by bv_omega, ← hopEq]
      have hsidBv : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat =
          nd.sortId.toNat := by
        rw [rd32Bv64_toNat, show (nodeOff + i * 16 + 12).toNat =
          prob.hdr.layout.nodeOff + 16 * i.toNat + 12 by bv_omega, ← hsidEq]
      generalize ga0 : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
      generalize ga1 : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
      generalize gop : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64 = opBv
      generalize gsid : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
      rw [ga0] at ha0Bv; rw [ga1] at ha1Bv; rw [gop] at hopBv; rw [gsid] at hsidBv
      clear ga0 ga1 gop gsid
      sym =>
        fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp
        ftactic =>
          have hrkBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
              sr'.kind.toUInt32.toNat := by
            rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 4).toNat =
              prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 4 by bv_omega, ← hsrK]
          have hcs0Bv : (rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat).toNat =
              c0.sortId.toNat := by
            rw [rd32Bv64_toNat, show (nodeOff + a0Bv * 16 + 12).toNat =
              prob.hdr.layout.nodeOff + 16 * nd.a0.toNat + 12 by bv_omega, ← hc0Sid]
          have hcs1Bv : (rd32Bv64 probBytes (nodeOff + a1Bv * 16 + 12).toNat).toNat =
              c1.sortId.toNat := by
            rw [rd32Bv64_toNat, show (nodeOff + a1Bv * 16 + 12).toNat =
              prob.hdr.layout.nodeOff + 16 * nd.a1.toNat + 12 by bv_omega, ← hc1Sid]
          generalize grk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
          generalize gcs0 : rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat = cs0Bv
          generalize gcs1 : rd32Bv64 probBytes (nodeOff + a1Bv * 16 + 12).toNat = cs1Bv
          rw [grk] at hrkBv; rw [gcs0] at hcs0Bv; rw [gcs1] at hcs1Bv; clear grk gcs0 gcs1
          sym =>
            fcall hRd32; fsteps_nogrp; fcall hRd32
            ftactic =>
              have hck0Bv : (rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 4).toNat).toNat =
                  sk0.kind.toUInt32.toNat := by
                rw [rd32Bv64_toNat, show (sortOff + cs0Bv * 16 + 4).toNat =
                  prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 4 by bv_omega, ← hsk0K]
              have hck1Bv : (rd32Bv64 probBytes (sortOff + cs1Bv * 16 + 4).toNat).toNat =
                  sk1.kind.toUInt32.toNat := by
                rw [rd32Bv64_toNat, show (sortOff + cs1Bv * 16 + 4).toNat =
                  prob.hdr.layout.sortOff + 16 * c1.sortId.toNat + 4 by bv_omega, ← hsk1K]
              generalize gck0 : rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 4).toNat = ck0Bv
              generalize gck1 : rd32Bv64 probBytes (sortOff + cs1Bv * 16 + 4).toNat = ck1Bv
              rw [gck0] at hck0Bv; rw [gck1] at hck1Bv; clear gck0 gck1
              have hret1 (h : ProbInline2Typed prob nd sr') : Q (1#64, ()) mem :=
                hQ 1#64 (Or.inr rfl) fun _ => h
              refine wp_if_op_range (fun h1 h2 => wp_ret_cmp3_iii hret0 fun a b c =>
                hret1 (inline2_range_bool (by bv_omega) (by bv_omega) hc0 hc1 hsk0 hsk1
                  ⟨sortKind_eq_bool (by rw [← hck0Bv, a]; rfl),
                   sortKind_eq_bool (by rw [← hck1Bv, b]; rfl),
                   sortKind_eq_bool (by rw [← hrkBv, c]; rfl)⟩)) ?_
              refine wp_if_op_or2 (fun hop => wp_ret_cmp2_vi hret0 fun a b => ?_) fun _ _ => ?_
              · refine hret1 ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
                have hcsE : c0.sortId = c1.sortId := u32_eq_of_toNat (by rw [← hcs0Bv, ← hcs1Bv, a])
                have hkr := sortKind_eq_bool (by rw [← hrkBv, b]; rfl)
                rcases hop with h | h
                · rw [nodeOp_ofUInt16?_of_toNat .eq (by rw [← hopBv, h]; rfl)]; exact ⟨hcsE, hkr⟩
                · rw [nodeOp_ofUInt16?_of_toNat .distinct (by rw [← hopBv, h]; rfl)]; exact ⟨hcsE,
                    hkr⟩
              refine wp_if_op_range (fun h1 h2 => wp_ret_cmp3_iii hret0 fun a b c =>
                hret1 (inline2_range_intArith (by bv_omega) (by bv_omega) hc0 hc1 hsk0 hsk1
                  ⟨sortKind_eq_int (by rw [← hck0Bv, a]; rfl),
                   sortKind_eq_int (by rw [← hck1Bv, b]; rfl),
                   sortKind_eq_int (by rw [← hrkBv, c]; rfl)⟩)) ?_
              refine wp_if_op_range (fun h1 h2 => wp_ret_cmp3_iii hret0 fun a b c =>
                hret1 (inline2_range_intRel (by bv_omega) (by bv_omega) hc0 hc1 hsk0 hsk1
                  ⟨sortKind_eq_int (by rw [← hck0Bv, a]; rfl),
                   sortKind_eq_int (by rw [← hck1Bv, b]; rfl),
                   sortKind_eq_bool (by rw [← hrkBv, c]; rfl)⟩)) ?_
              refine wp_if_op_range (fun h1 h2 => wp_ret_cmp3_iii hret0 fun a b c =>
                hret1 (inline2_range_realArith (by bv_omega) (by bv_omega) hc0 hc1 hsk0 hsk1
                  ⟨sortKind_eq_real (by rw [← hck0Bv, a]; rfl),
                   sortKind_eq_real (by rw [← hck1Bv, b]; rfl),
                   sortKind_eq_real (by rw [← hrkBv, c]; rfl)⟩)) ?_
              refine wp_if_op_range (fun h1 h2 => wp_ret_cmp3_iii hret0 fun a b c =>
                hret1 (inline2_range_realRel (by bv_omega) (by bv_omega) hc0 hc1 hsk0 hsk1
                  ⟨sortKind_eq_real (by rw [← hck0Bv, a]; rfl),
                   sortKind_eq_real (by rw [← hck1Bv, b]; rfl),
                   sortKind_eq_bool (by rw [← hrkBv, c]; rfl)⟩)) ?_
              refine wp_if_op_range (fun h1 h2 => wp_ret_cmp3_ivv hret0 fun a b c =>
                hret1 (inline2_range_bvBin (by bv_omega) (by bv_omega) hc0 hc1 hsk0 hsk1
                  ⟨sortKind_eq_bv (by rw [← hck0Bv, a]; rfl),
                   u32_eq_of_toNat (by rw [← hcs0Bv, ← hcs1Bv, b]),
                   u32_eq_of_toNat (by rw [← hcs0Bv, ← hsidBv, c])⟩)) ?_
              refine wp_let_cmp_eq_imm_split (fun hop =>
                wp_let_cmp_ne_imm_ret0 hret0 fun hck =>
                wp_let_cmp_ne_ret0 hret0 fun hcs =>
                wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) fun _ => ?_
              · sym =>
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hrwBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat).toNat =
                      sr'.a.toNat := by
                      rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 8).toNat =
                        prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 8 by bv_omega, ← hsrA]
                    generalize grw : rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat = rwBv
                    rw [grw] at hrwBv; clear grw
                    exact wp_ret_cmp1_imm hret0 fun hrw => hret1 ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0,
                      hsk1, by
                      rw [nodeOp_ofUInt16?_of_toNat .bvcomp (by rw [← hopBv, hop]; rfl)]
                      exact ⟨sortKind_eq_bv (by rw [← hck0Bv, hck]; rfl),
                        u32_eq_of_toNat (by rw [← hcs0Bv, ← hcs1Bv, hcs]),
                        sortKind_eq_bv (by rw [← hrkBv, hrk]; rfl),
                        by rw [← hrwBv, hrw]; rfl⟩⟩
              refine wp_let_cmp_eq_imm_split (fun hop =>
                wp_let_cmp_ne_imm_ret0 hret0 fun hck0 =>
                wp_let_cmp_ne_imm_ret0 hret0 fun hck1 =>
                wp_let_cmp_ne_imm_ret0 hret0 fun hrk => ?_) fun _ => ?_
              · sym =>
                  fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hw0Bv : (rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 8).toNat).toNat =
                      sk0.a.toNat := by
                      rw [rd32Bv64_toNat, show (sortOff + cs0Bv * 16 + 8).toNat =
                        prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 8 by bv_omega, ← hsk0A]
                    have hw1Bv : (rd32Bv64 probBytes (sortOff + cs1Bv * 16 + 8).toNat).toNat =
                      sk1.a.toNat := by
                      rw [rd32Bv64_toNat, show (sortOff + cs1Bv * 16 + 8).toNat =
                        prob.hdr.layout.sortOff + 16 * c1.sortId.toNat + 8 by bv_omega, ← hsk1A]
                    have hrwBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat).toNat =
                      sr'.a.toNat := by
                      rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 8).toNat =
                        prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 8 by bv_omega, ← hsrA]
                    generalize gw0 : rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 8).toNat = w0Bv
                    generalize gw1 : rd32Bv64 probBytes (sortOff + cs1Bv * 16 + 8).toNat = w1Bv
                    generalize grw : rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat = rwBv
                    rw [gw0] at hw0Bv; rw [gw1] at hw1Bv; rw [grw] at hrwBv; clear gw0 gw1 grw
                    refine wp_ret_val_grp fun J8 hJ8 => ?_
                    sym =>
                      fsteps
                      · tactic =>
                          refine hret1 ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
                          rw [nodeOp_ofUInt16?_of_toNat .bvconcat (by rw [← hopBv, hop]; rfl)]
                          have hlt0 : w0Bv.toNat < 2 ^ 32 := by
                            rw [hw0Bv]; exact UInt32.toNat_lt_size _
                          have hlt1 : w1Bv.toNat < 2 ^ 32 := by
                            rw [hw1Bv]; exact UInt32.toNat_lt_size _
                          exact ⟨sortKind_eq_bv (by rw [← hck0Bv, hck0]; rfl),
                            sortKind_eq_bv (by rw [← hck1Bv, hck1]; rfl),
                            sortKind_eq_bv (by rw [← hrkBv, hrk]; rfl), by
                              rw [← hrwBv, ← hw0Bv, ← hw1Bv, (by assumption : rwBv = w0Bv + w1Bv)]
                              bv_omega⟩
                      · tactic => exact hret0
              refine wp_if_op_range (fun h1 h2 => wp_ret_cmp3_ivi hret0 fun a b c =>
                hret1 (inline2_range_bvPred (by bv_omega) (by bv_omega) hc0 hc1 hsk0 hsk1
                  ⟨sortKind_eq_bv (by rw [← hck0Bv, a]; rfl),
                   u32_eq_of_toNat (by rw [← hcs0Bv, ← hcs1Bv, b]),
                   sortKind_eq_bool (by rw [← hrkBv, c]; rfl)⟩)) ?_
              refine wp_join_grp_mem
                (fun _ => (87 ≤ nd.op.toNat ∧ nd.op.toNat ≤ 91) ∨ nd.op.toNat = 107)
                (fun _ hopIdx => ?_) (fun Jidx hJidx => ?_)
              · sym =>
                  fcall hProbSec; fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hlitB := hv.lit_bound
                    have hlo : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                        (4 : BitVec 64).toNat)).toNat = prob.hdr.layout.litOff := by
                      rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.litOff).toNat = _
                      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                    have hnl : (rd32Bv64 probBytes (24 : BitVec 64).toNat).toNat = prob.lits.size :=
                      by
                      rw [rd32Bv64_toNat]; exact hv.nLit_eq
                    generalize glo : BitVec.ofNat 64
                      (probSecOff (probHdrFromBs probBytes).layout (4 : BitVec 64).toNat) = litOffBv
                    generalize gnl : rd32Bv64 probBytes (24 : BitVec 64).toNat = nLitBv
                    rw [glo] at hlo; rw [gnl] at hnl; clear glo gnl
                    sym =>
                      fcall hNatLit
                      rename_i kenc hkenc
                      fsteps_nogrp
                      · tactic => exact hret0
                      · tactic => exact hret0
                      · fcall hRd32
                        ftactic =>
                          have hkOk : (kenc &&& 1#64) = 1#64 := by
                            have h1 : ¬ (kenc &&& 1#64) = 0#64 := by assumption
                            have hm : (kenc &&& 1#64).toNat = kenc.toNat % 2 := by
                              rw [BitVec.toNat_and,
                                show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
                                Nat.and_two_pow_sub_one_eq_mod]
                            apply BitVec.eq_of_toNat_eq; rw [hm]
                            have hne0 : kenc.toNat % 2 ≠ 0 := by
                              intro hz; apply h1; apply BitVec.eq_of_toNat_eq; rw [hm, hz]; rfl
                            change kenc.toNat % 2 = 1; omega
                          obtain ⟨hk32, hnat⟩ := hkenc hkOk
                          rw [ha0Bv] at hnat
                          have hkrBv := sortKind_eq_bv (by rw [← hrkBv,
                            (by assumption : rkindBv = 3#64)]; rfl)
                          have hrwBv : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat).toNat =
                            sr'.a.toNat := by
                            rw [rd32Bv64_toNat, show (sortOff + sidBv * 16 + 8).toNat =
                              prob.hdr.layout.sortOff + 16 * nd.sortId.toNat + 8 by bv_omega,
                                ← hsrA]
                          generalize grw : rd32Bv64 probBytes (sortOff + sidBv * 16 + 8).toNat =
                            rwBv
                          rw [grw] at hrwBv; clear grw
                          refine wp_let_cmp_eq_imm_split (fun hop => ?_) fun hopNe107 => ?_
                          · refine wp_ret_val_grp fun J10 hJ10 => ?_
                            sym =>
                              fsteps
                              · tactic =>
                                  refine hret1 ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
                                  rw [nodeOp_ofUInt16?_of_toNat .intToBv
                                    (by rw [← hopBv, hop]; rfl)]
                                  have hpos : 0 < (kenc >>> (1 : BitVec 64)).toNat := by
                                    have h1 : (0#64 : BitVec 64).toNat < (kenc >>>
                                      (1 : BitVec 64)).toNat := by assumption
                                    exact h1
                                  have hrkEq : rwBv = kenc >>> (1 : BitVec 64) := by assumption
                                  exact ⟨_, hnat, hpos,
                                    sortKind_eq_int (by rw [← hck1Bv,
                                      (by assumption : ck1Bv = 1#64)]; rfl),
                                    hkrBv, by rw [← hrwBv, hrkEq]⟩
                              · tactic => exact hret0
                              · tactic => exact hret0
                              · tactic => exact hret0
                          refine wp_let_cmp_ne_imm_ret0 hret0 fun hck1 => ?_
                          have hk1Bv := sortKind_eq_bv (by rw [← hck1Bv, hck1]; rfl)
                          sym =>
                            fsteps_nogrp; fcall hRd32
                            ftactic =>
                              have hw1Bv : (rd32Bv64 probBytes (sortOff + cs1Bv * 16 +
                                8).toNat).toNat = sk1.a.toNat := by
                                rw [rd32Bv64_toNat, show (sortOff + cs1Bv * 16 + 8).toNat =
                                  prob.hdr.layout.sortOff + 16 * c1.sortId.toNat + 8 by bv_omega,
                                    ← hsk1A]
                              generalize gw1 : rd32Bv64 probBytes (sortOff + cs1Bv * 16 + 8).toNat =
                                w1Bv
                              rw [gw1] at hw1Bv; clear gw1
                              refine wp_if_op_or2 (fun hzs => ?_) fun hne87 hne88 => ?_
                              · refine wp_ret_val_grp fun J11 hJ11 => ?_
                                sym =>
                                  fsteps
                                  · tactic =>
                                      refine hret1 ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
                                      have hlt1 : w1Bv.toNat < 2 ^ 32 := by
                                        rw [hw1Bv]; exact UInt32.toNat_lt_size _
                                      have hsum : rwBv = w1Bv + (kenc >>> (1 : BitVec 64)) := by
                                        assumption
                                      have hsm : sr'.a.toNat = sk1.a.toNat +
                                        (kenc >>> (1 : BitVec 64)).toNat := by
                                        rw [← hrwBv, ← hw1Bv, hsum]; bv_omega
                                      rcases hzs with h | h
                                      · rw [nodeOp_ofUInt16?_of_toNat .bvZeroExtend
                                          (by rw [← hopBv, h]; rfl)]
                                        exact ⟨_, hnat, hk1Bv, hkrBv, hsm⟩
                                      · rw [nodeOp_ofUInt16?_of_toNat .bvSignExtend
                                          (by rw [← hopBv, h]; rfl)]
                                        exact ⟨_, hnat, hk1Bv, hkrBv, hsm⟩
                                  · tactic => exact hret0
                              refine wp_let_cmp_eq_imm_split (fun hop89 => ?_) fun hne89 => ?_
                              · refine wp_ret_val_grp fun J11 hJ11 => ?_
                                sym =>
                                  fsteps
                                  · tactic =>
                                      refine hret1 ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, ?_⟩
                                      rw [nodeOp_ofUInt16?_of_toNat .bvRepeat
                                        (by rw [← hopBv, hop89]; rfl)]
                                      have hlt1 : w1Bv.toNat < 2 ^ 32 := by
                                        rw [hw1Bv]; exact UInt32.toNat_lt_size _
                                      have hpos : 0 < (kenc >>> (1 : BitVec 64)).toNat := by
                                        have h1 : (0#64 : BitVec 64).toNat < (kenc >>>
                                          (1 : BitVec 64)).toNat := by assumption
                                        exact h1
                                      have hmul : rwBv = w1Bv * (kenc >>> (1 : BitVec 64)) := by
                                        assumption
                                      have hprod : w1Bv.toNat * (kenc >>>
                                        (1 : BitVec 64)).toNat < 2 ^ 64 :=
                                        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hlt1 hk32)
                                          (by decide)
                                      exact ⟨_, hnat, hpos, hk1Bv, hkrBv,
                                        by rw [← hrwBv, ← hw1Bv, hmul, BitVec.toNat_mul,
                                          Nat.mod_eq_of_lt hprod]⟩
                                  · tactic => exact hret0
                                  · tactic => exact hret0
                              exact wp_ret_cmp1_var hret0 fun heq => hret1 ⟨c0, c1, hc0, hc1, sk0,
                                sk1, hsk0, hsk1, by
                                have hrot : nd.op.toNat = 90 ∨ nd.op.toNat = 91 := by
                                  rcases hopIdx with ⟨_, _⟩ | h107'
                                  · bv_omega
                                  · exfalso; apply hopNe107; apply BitVec.eq_of_toNat_eq
                                    change opBv.toNat = 107; omega
                                have he : sr'.a.toNat = sk1.a.toNat := by rw [← hrwBv, ← hw1Bv, heq]
                                rcases hrot with h | h
                                · rw [nodeOp_ofUInt16?_of_toNat .bvRotateLeft h]; exact ⟨_, hnat,
                                    hk1Bv, hkrBv, he⟩
                                · rw [nodeOp_ofUInt16?_of_toNat .bvRotateRight h]; exact ⟨_, hnat,
                                    hk1Bv, hkrBv, he⟩⟩
              · refine wp_if_op_range (fun h1 h2 => hJidx () (Or.inl ⟨by bv_omega, by bv_omega⟩)) ?_
                refine wp_let_cmp_eq_imm_split
                  (fun hop => hJidx () (Or.inr (by rw [← hopBv, hop]; rfl))) fun _ => ?_
                refine wp_let_cmp_eq_imm_split (fun hop =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun hck0 => ?_) fun _ => ?_
                · have hsk0B := prob_sort_b_eq hprob hc0sLt hsk0
                  sym =>
                    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
                    ftactic =>
                      have hidxBv : (rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 8).toNat).toNat =
                        sk0.a.toNat := by
                        rw [rd32Bv64_toNat, show (sortOff + cs0Bv * 16 + 8).toNat =
                          prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 8 by bv_omega, ← hsk0A]
                      have helBv : (rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 12).toNat).toNat =
                        sk0.b.toNat := by
                        rw [rd32Bv64_toNat, show (sortOff + cs0Bv * 16 + 12).toNat =
                          prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 12 by bv_omega, ← hsk0B]
                      generalize gi : rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 8).toNat = idxBv
                      generalize ge : rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 12).toNat = elBv
                      rw [gi] at hidxBv; rw [ge] at helBv; clear gi ge
                      exact wp_ret_cmp2_vv hret0 fun h1 h2 => hret1 ⟨c0, c1, hc0, hc1, sk0, sk1,
                        hsk0, hsk1, by
                        rw [nodeOp_ofUInt16?_of_toNat .arraySelect (by rw [← hopBv, hop]; rfl)]
                        exact ⟨sortKind_eq_array (by rw [← hck0Bv, hck0]; rfl),
                          u32_eq_of_toNat (by rw [← hcs1Bv, ← hidxBv, h1]),
                          u32_eq_of_toNat (by rw [← hsidBv, ← helBv, h2])⟩⟩
                refine wp_let_cmp_eq_imm_split (fun hop =>
                  wp_let_cmp_ne_imm_ret0 hret0 fun hck0 =>
                  wp_let_cmp_ne_ret0 hret0 fun hcs => ?_) fun _ => by sym => fsteps; tactic =>
                    exact hret0
                sym =>
                  fsteps_nogrp; fcall hRd32
                  ftactic =>
                    have hidxBv : (rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 8).toNat).toNat =
                      sk0.a.toNat := by
                      rw [rd32Bv64_toNat, show (sortOff + cs0Bv * 16 + 8).toNat =
                        prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 8 by bv_omega, ← hsk0A]
                    generalize gi : rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 8).toNat = idxBv
                    rw [gi] at hidxBv; clear gi
                    exact wp_ret_cmp1_var hret0 fun h1 => hret1 ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0,
                      hsk1, by
                      rw [nodeOp_ofUInt16?_of_toNat .arrayDeqDiff (by rw [← hopBv, hop]; rfl)]
                      exact ⟨sortKind_eq_array (by rw [← hck0Bv, hck0]; rfl),
                        u32_eq_of_toNat (by rw [← hcs0Bv, ← hcs1Bv, hcs]),
                        u32_eq_of_toNat (by rw [← hsidBv, ← hidxBv, h1])⟩⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
