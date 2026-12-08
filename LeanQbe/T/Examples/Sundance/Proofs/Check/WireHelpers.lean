/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.DagEval
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireView
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Compact Wire & `CheckMem` Cell-Focus Helpers (`Sundance.Proofs.Check.WireHelpers`)

One-line `rd32Bv64` / section-offset decoders and exact-equality `CheckMem` cell-focus lemmas
shared by the `Rules`, `SubCcLfk`, `SubBvpLrat`, and top-level driver WP proofs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

theorem rd32Bv64_eq_of_off {bs : List UInt8} (o : BitVec 64) {off v : Nat}
    (ho : o.toNat = off) (hv : (rd32Bs bs off).toNat = v) :
    (rd32Bv64 bs o.toNat).toNat = v := by
  rw [rd32Bv64_toNat, ho, hv]

theorem rd32Bv64_eq_rd32Bs_of_off (bs : List UInt8) (o : BitVec 64) (off : Nat)
    (ho : o.toNat = off) :
    (rd32Bv64 bs o.toNat).toNat = (rd32Bs bs off).toNat := by
  rw [rd32Bv64_toNat, ho]

theorem rd32Bv64_lo16_of_off {bs : List UInt8} (o : BitVec 64) {off v : Nat}
    (ho : o.toNat = off) (hv : (rd32Bs bs off).toUInt16.toNat = v) :
    (rd32Bv64 bs o.toNat &&& 65535#64).toNat = v := by
  rw [rd32Bv64_and_65535_toNat, ho, hv]

theorem rd32Bv64_hi16_of_off {bs : List UInt8} (o : BitVec 64) {off v : Nat}
    (ho : o.toNat = off) (hv : (rd32Bs bs off >>> 16).toUInt16.toNat = v) :
    (rd32Bv64 bs o.toNat >>> (16 : BitVec 64)).toNat = v := by
  rw [rd32Bv64_shr16_toNat, ho, hv]

theorem rd32Bv64_shr8_of_off {bs : List UInt8} (o : BitVec 64) {off v : Nat}
    (ho : o.toNat = off) (hv : (rd32Bs bs off >>> 8).toNat = v) :
    (rd32Bv64 bs o.toNat >>> (8 : BitVec 64)).toNat = v := by
  rw [rd32Bv64_shr8_toNat, ho, hv]

theorem rd32Bv64_u32_of_off {bs : List UInt8} (o : BitVec 64) {off : Nat} {v : UInt32}
    (ho : o.toNat = off) (hv : v = rd32Bs bs off) :
    (rd32Bv64 bs o.toNat).toNat = v.toNat := by
  rw [rd32Bv64_toNat, ho, hv]

theorem rd32Bv64_u16_of_off {bs : List UInt8} (o : BitVec 64) {off : Nat} {v : UInt16}
    (ho : o.toNat = off) (hv : v = (rd32Bs bs off).toUInt16) :
    (rd32Bv64 bs o.toNat &&& 65535#64).toNat = v.toNat := by
  rw [rd32Bv64_and_65535_toNat, ho, hv]

theorem rd32Bv64_hi16_u16_of_off {bs : List UInt8} (o : BitVec 64) {off : Nat} {v : UInt16}
    (ho : o.toNat = off) (hv : v = (rd32Bs bs off >>> 16).toUInt16) :
    (rd32Bv64 bs o.toNat >>> (16 : BitVec 64)).toNat = v.toNat := by
  rw [rd32Bv64_shr16_toNat, ho, hv]

theorem rd32Bv64_u8_of_off {bs : List UInt8} (o : BitVec 64) {off : Nat} {v : UInt8}
    (ho : o.toNat = off) (hv : v = (rd32Bs bs off).toUInt8) :
    (rd32Bv64 bs o.toNat &&& 255#64).toNat = v.toNat := by
  rw [rd32Bv64_and_255_toNat, ho, hv]

theorem rd32Bv64_shr8_u32_of_off {bs : List UInt8} (o : BitVec 64) {off : Nat} {v : UInt32}
    (ho : o.toNat = off) (hv : v = rd32Bs bs off >>> 8) :
    (rd32Bv64 bs o.toNat >>> (8 : BitVec 64)).toNat = v.toNat := by
  rw [rd32Bv64_shr8_toNat, ho, hv]

theorem probSecOff_bv64_toNat {prob : SundanceProb} {probBytes : List UInt8}
    (hph : probHdrFromBs probBytes = prob.hdr) (k : BitVec 64)
    (hlt : probSecOff prob.hdr.layout k.toNat < 2 ^ 64) :
    (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout k.toNat)).toNat =
      probSecOff prob.hdr.layout k.toNat := by
  rw [hph, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

theorem certSecOff_bv64_toNat {cert : SundanceCert} {certBytes : List UInt8}
    (hch : certHdrFromBs certBytes = cert.hdr) (k : BitVec 64)
    (hlt : certSecOff cert.hdr.layout k.toNat < 2 ^ 64) :
    (BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout k.toNat)).toNat =
      certSecOff cert.hdr.layout k.toNat := by
  rw [hch, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

theorem pool_bound_of_typed_pooled {prob : SundanceProb} (htyp : ProbTyped prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size)
    (hn : prob.nodes[id]? = some n) (har : n.ar = .pooled) :
    n.a0.toNat + n.a1.toNat ≤ prob.pool.size := by
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 id hid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody; exact hbody.1

theorem pool_bound_of_typed_symApp {prob : SundanceProb} (htyp : ProbTyped prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size)
    (hn : prob.nodes[id]? = some n) (har : n.ar = .symApp) :
    1 ≤ n.a1.toNat ∧ n.a0.toNat + n.a1.toNat ≤ prob.pool.size := by
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 id hid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody; exact ⟨hbody.1, hbody.2.1⟩

theorem inline1_child_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size)
    (hn : prob.nodes[id]? = some n) (har : n.ar = .inline1) :
    n.a0.toNat < id :=
  (hwf.1.2 id hid n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har])

theorem inline2_children_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size)
    (hn : prob.nodes[id]? = some n) (har : n.ar = .inline2) :
    n.a0.toNat < id ∧ n.a1.toNat < id :=
  ⟨(hwf.1.2 id hid n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har]),
   (hwf.1.2 id hid n hn).2.2 n.a1.toNat (by simp [dagNodeChildIds, har])⟩

theorem nodeOp_eq_of_ofUInt16?_eq_some {w : UInt16} {op : NodeOp}
    (h : NodeOp.ofUInt16? w = some op) : w = op.toUInt16 := by
  unfold NodeOp.ofUInt16? at h
  split at h <;> cases h <;> rfl

theorem pooled_child_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size) (hn : prob.nodes[id]? = some n)
    (har : n.ar = .pooled) (hneF : n.op ≠ NodeOp.forallOp.toUInt16)
    (hneE : n.op ≠ NodeOp.existsOp.toUInt16)
    (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size) {k : Nat} (hk : k < n.a1.toNat)
    {pk : UInt32} (hpk : prob.pool[n.a0.toNat + k]? = some pk) : pk.toNat < id := by
  apply (hwf.1.2 id hid n hn).2.2 pk.toNat
  unfold dagNodeChildIds; rw [har]; dsimp only
  have hnq : NodeOp.ofUInt16? n.op ≠ some .forallOp ∧ NodeOp.ofUInt16? n.op ≠ some .existsOp :=
    ⟨fun h => hneF (nodeOp_eq_of_ofUInt16?_eq_some h),
     fun h => hneE (nodeOp_eq_of_ofUInt16?_eq_some h)⟩
  have hmem : pk.toNat ∈ ((probToDag prob).pool.extract n.a0.toNat
      (n.a0.toNat + n.a1.toNat)).toList.map UInt32.toNat := by
    simp only [probToDag, List.mem_map]; refine ⟨pk, ?_, rfl⟩
    rw [Array.mem_toList_iff, Array.mem_iff_getElem]
    refine ⟨k, by simp only [Array.size_extract]; omega, ?_⟩
    rw [Array.getElem_extract]
    have hlt : n.a0.toNat + k < prob.pool.size := by omega
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hpk; exact hpk
  cases h : NodeOp.ofUInt16? n.op with
  | none => exact hmem
  | some op =>
    cases op <;> first | exact absurd h hnq.1 | exact absurd h hnq.2 | exact hmem

theorem symApp_child_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size) (hn : prob.nodes[id]? = some n)
    (har : n.ar = .symApp) (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k < n.a1.toNat)
    {pk : UInt32} (hpk : prob.pool[n.a0.toNat + k]? = some pk) : pk.toNat < id := by
  apply (hwf.1.2 id hid n hn).2.2 pk.toNat
  unfold dagNodeChildIds; rw [har]
  have hge1 : n.a1.toNat ≥ 1 := by omega
  simp only [hge1, ↓reduceIte, probToDag, List.mem_map]
  refine ⟨pk, ?_, rfl⟩
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  refine ⟨k - 1, by simp only [Array.size_extract]; omega, ?_⟩
  rw [Array.getElem_extract]
  simp only [show n.a0.toNat + 1 + (k - 1) = n.a0.toNat + k by omega]
  have hlt : n.a0.toNat + k < prob.pool.size := by omega
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hpk; exact hpk

theorem node_sortId_lt {prob : SundanceProb} (htyp : ProbTyped prob)
    {id : Nat} {n : NodeRec} (hid : id < prob.nodes.size) (hn : prob.nodes[id]? = some n) :
    n.sortId.toNat < prob.sorts.size := by
  obtain ⟨n', hn', sr, hsr, _⟩ := htyp.2 id hid
  rw [hn, Option.some.injEq] at hn'; subst hn'
  cases Nat.lt_or_ge n.sortId.toNat prob.sorts.size with
  | inl h => exact h
  | inr h => rw [Array.getElem?_eq_none h] at hsr; cases hsr

/-- Read-only focus of `CheckMem` onto `(probPtr, certPtr, workPtr, nProbNodes, factOff)` +
`probBytes` + `certBytes` + `factTerms`, keeping all other slices opaque. -/
theorem checkMem_focus_hpcf_cells {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 st.workPtr st.probPtr ⋆
       cell64 (st.workPtr + 16) st.certPtr ⋆
       cell64 (st.workPtr + 32) st.workPtr ⋆
       cell64 (st.workPtr + 48) st.nProbNodes ⋆
       cell64 (st.workPtr + 80) st.factOff ⋆
       bytes st.probPtr probBytes ⋆
       bytes st.certPtr certBytes ⋆
       array (t := i32) (st.workPtr + st.factOff) factTerms ⋆ R') m := by
  unfold CheckMem at hm
  rw [SundanceStateAt_eq_array64] at hm
  dsimp only [SundanceStateView.toWords64] at hm
  repeat rw [array64_cons] at hm
  exact ⟨_, by framecalc using hm⟩

/-- Exact equality splitting `CheckMem` into `(probPtr, certPtr, workPtr, nProbNodes, factOff,
subWorkOff, subWorkLen)` + `probBytes` + `certBytes` + `factTerms` + `region subWork` + opaque `F`.
Enables O(1) focus AND O(1) unfocus on every return path after mutating `subWork`. -/
theorem checkMem_eq_subwork_cells (st : SundanceStateView) (probBytes certBytes : List UInt8)
    (factTerms scopeWs litMapWs : List (BitVec 32)) :
    ∃ F : Mem 64 → Prop,
      CheckMem st probBytes certBytes factTerms scopeWs litMapWs =
        (cell64 st.workPtr st.probPtr ⋆
         cell64 (st.workPtr + 16) st.certPtr ⋆
         cell64 (st.workPtr + 32) st.workPtr ⋆
         cell64 (st.workPtr + 48) st.nProbNodes ⋆
         cell64 (st.workPtr + 80) st.factOff ⋆
         cell64 (st.workPtr + 104) st.subWorkOff ⋆
         cell64 (st.workPtr + 112) st.subWorkLen ⋆
         bytes st.probPtr probBytes ⋆
         bytes st.certPtr certBytes ⋆
         array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
         region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ F) := by
  refine ⟨cell64 (st.workPtr + 8) st.probLen ⋆
    cell64 (st.workPtr + 24) st.certLen ⋆
    cell64 (st.workPtr + 40) st.workLen ⋆
    cell64 (st.workPtr + 56) st.nCertNodes ⋆
    cell64 (st.workPtr + 64) st.nSteps ⋆
    cell64 (st.workPtr + 72) st.maxDepth ⋆
    cell64 (st.workPtr + 88) st.scopeOff ⋆
    cell64 (st.workPtr + 96) st.litMapOff ⋆
    cell64 (st.workPtr + 120) st.curStep ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs, ?_⟩
  funext m; apply propext
  unfold CheckMem
  rw [SundanceStateAt_eq_array64]
  dsimp only [SundanceStateView.toWords64]
  repeat rw [array64_cons]
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

/-- Exact equality splitting `CheckMem` for sub-checkers that also read `probLen` & `certLen`
(such as `sc_check_sub_cc`, `sc_check_sub_lfk`, `sc_check_sub_bvp`, `sc_check_sub_lrat`). -/
theorem checkMem_eq_subwork_full_cells (st : SundanceStateView) (probBytes certBytes : List UInt8)
    (factTerms scopeWs litMapWs : List (BitVec 32)) :
    ∃ F : Mem 64 → Prop,
      CheckMem st probBytes certBytes factTerms scopeWs litMapWs =
        (cell64 st.workPtr st.probPtr ⋆
         cell64 (st.workPtr + 8) st.probLen ⋆
         cell64 (st.workPtr + 16) st.certPtr ⋆
         cell64 (st.workPtr + 24) st.certLen ⋆
         cell64 (st.workPtr + 32) st.workPtr ⋆
         cell64 (st.workPtr + 48) st.nProbNodes ⋆
         cell64 (st.workPtr + 80) st.factOff ⋆
         cell64 (st.workPtr + 104) st.subWorkOff ⋆
         cell64 (st.workPtr + 112) st.subWorkLen ⋆
         bytes st.probPtr probBytes ⋆
         bytes st.certPtr certBytes ⋆
         array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
         region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ F) := by
  refine ⟨cell64 (st.workPtr + 40) st.workLen ⋆
    cell64 (st.workPtr + 56) st.nCertNodes ⋆
    cell64 (st.workPtr + 64) st.nSteps ⋆
    cell64 (st.workPtr + 72) st.maxDepth ⋆
    cell64 (st.workPtr + 88) st.scopeOff ⋆
    cell64 (st.workPtr + 96) st.litMapOff ⋆
    cell64 (st.workPtr + 120) st.curStep ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs, ?_⟩
  funext m; apply propext
  unfold CheckMem
  rw [SundanceStateAt_eq_array64]
  dsimp only [SundanceStateView.toWords64]
  repeat rw [array64_cons]
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
