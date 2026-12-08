/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: DAG Node Type Checkers (`HelpersValidate4`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the two DAG
typing checkers of `Sundance/Check/Validate.lean`:
- `sc_check_node_typed_one`
- `sc_check_prob_typed`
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

private theorem sortKind_of_toNat {k : SortKind} {n : Nat} (h : k.toUInt32.toNat = n) :
    (n = 0 → k = .bool) ∧ (n = 1 → k = .int) ∧ (n = 2 → k = .real) ∧
    (n = 3 → k = .bv) ∧ (n = 9 → k = .dt) := by
  cases k <;> simp [SortKind.toUInt32] at h <;> subst h <;> decide

private theorem arityCode_of_toNat {ar : ArityCode} {n : Nat} (h : ar.toUInt16.toNat = n) :
    (n = 0 → ar = .inline0) ∧ (n = 1 → ar = .inline1) ∧ (n = 2 → ar = .inline2) ∧
    (n = 3 → ar = .pooled) ∧ (n = 4 → ar = .literal) ∧ (n = 5 → ar = .symRef) ∧
    (n = 6 → ar = .symApp) := by
  cases ar <;> simp [ArityCode.toUInt16] at h <;> subst h <;> decide

private theorem symKind_var_of_toNat {k : SymKind} (h : k.toUInt8.toNat = 1) : k = .varSym := by
  cases k <;> simp [SymKind.toUInt8] at h ⊢

private theorem u16_eq_of_toNat {a b : UInt16} (h : a.toNat = b.toNat) : a = b := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h

private theorem rd32Bv64_and_65535_toNat_v4 (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 65535#64).toNat = (rd32Bs bs off).toUInt16.toNat := by
  rw [BitVec.toNat_and, rd32Bv64_toNat, show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact (UInt32.toNat_toUInt16 (rd32Bs bs off)).symm

private theorem rd32Bv64_shr16_toNat_v4 (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off >>> (16 : Nat)).toNat = ((rd32Bs bs off) >>> 16).toUInt16.toNat := by
  have hlt : (rd32Bs bs off).toNat < 2 ^ 32 := rd32Bs_toNat_lt bs off
  rw [BitVec.toNat_ushiftRight, rd32Bv64_toNat, Nat.shiftRight_eq_div_pow,
      UInt32.toNat_toUInt16, UInt32.toNat_shiftRight]
  have h1 : (rd32Bs bs off).toNat >>> ((16 : UInt32).toNat % 32) =
      (rd32Bs bs off).toNat / 2 ^ 16 := by
    rw [show (16 : UInt32).toNat % 32 = 16 by decide, Nat.shiftRight_eq_div_pow]
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem rd32Bv64_and_255_toNat_v4 (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 255#64).toNat = (rd32Bs bs off).toUInt8.toNat := by
  rw [BitVec.toNat_and, rd32Bv64_toNat, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact (UInt32.toNat_toUInt8 (rd32Bs bs off)).symm

private theorem rd32Bv64_shr8_toNat_v4 (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off >>> (8 : Nat)).toNat = ((rd32Bs bs off) >>> 8).toNat := by
  rw [BitVec.toNat_ushiftRight, rd32Bv64_toNat, Nat.shiftRight_eq_div_pow, UInt32.toNat_shiftRight]
  rw [show (8 : UInt32).toNat % 32 = 8 by decide, Nat.shiftRight_eq_div_pow]

private theorem probDagWf_inline1_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {i : Nat} {n : NodeRec} (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .inline1) : n.a0.toNat < i :=
  (hwf.1.2 i hi n hn).2.2 n.a0.toNat (by simp [dagNodeChildIds, har])

private theorem probDagWf_inline2_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {i : Nat} {n : NodeRec} (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .inline2) : n.a0.toNat < i ∧ n.a1.toNat < i := by
  have hch := (hwf.1.2 i hi n hn).2.2
  exact ⟨hch n.a0.toNat (by simp [dagNodeChildIds, har]),
         hch n.a1.toNat (by simp [dagNodeChildIds, har])⟩

private theorem probDagWf_pooled_child_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
    {i : Nat} {n : NodeRec} (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .pooled) (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (hnoq : n.op ≠ NodeOp.forallOp.toUInt16 ∧ n.op ≠ NodeOp.existsOp.toUInt16)
    {k : Nat} (hk : k < n.a1.toNat) {pk : UInt32} (hpk : prob.pool[n.a0.toNat + k]? = some pk) :
    pk.toNat < i := by
  have hch := (hwf.1.2 i hi n hn).2.2 pk.toNat
  apply hch
  have hmem : pk.toNat ∈ ((prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).toList.map
      UInt32.toNat) := by
    rw [List.mem_map]; refine ⟨pk, ?_, rfl⟩
    rw [Array.mem_toList_iff, Array.mem_iff_getElem]
    have hsz : k < (prob.pool.extract n.a0.toNat (n.a0.toNat + n.a1.toNat)).size := by
      simp only [Array.size_extract]; omega
    refine ⟨k, hsz, ?_⟩
    rw [Array.getElem_extract]
    have hlt : n.a0.toNat + k < prob.pool.size := by omega
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hpk; exact hpk
  unfold dagNodeChildIds; rw [har]; dsimp only [probToDag]
  cases hop : NodeOp.ofUInt16? n.op with
  | none => exact hmem
  | some op =>
    have hnf : op ≠ .forallOp := by
      intro heq; subst heq
      exact hnoq.1 (by unfold NodeOp.ofUInt16? at hop; split at hop <;> cases hop; assumption)
    have hne : op ≠ .existsOp := by
      intro heq; subst heq
      exact hnoq.2 (by unfold NodeOp.ofUInt16? at hop; split at hop <;> cases hop; assumption)
    cases op <;> first | exact absurd rfl hnf | exact absurd rfl hne | exact hmem

private theorem probDagWf_symApp_child_lt {prob : SundanceProb} (hwf : ProbDagWf prob)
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

private structure ProbWireView (probBytes : List UInt8) (prob : SundanceProb) : Prop where
  hdr_eq : probHdrFromBs probBytes = prob.hdr
  len_lt : probBytes.length < 2 ^ 60
  len_64 : 64 ≤ probBytes.length
  nSorts_eq : (rd32Bs probBytes 8).toNat = prob.sorts.size
  nSyms_eq : (rd32Bs probBytes 12).toNat = prob.syms.size
  nNodes_eq : (rd32Bs probBytes 16).toNat = prob.nodes.size
  nPool_eq : (rd32Bs probBytes 20).toNat = prob.pool.size
  sort_bound : prob.hdr.layout.sortOff + 16 * prob.sorts.size ≤ probBytes.length
  sym_bound : prob.hdr.layout.symOff + 16 * prob.syms.size ≤ probBytes.length
  node_bound : prob.hdr.layout.nodeOff + 16 * prob.nodes.size ≤ probBytes.length
  pool_bound : prob.hdr.layout.poolOff + 4 * prob.pool.size ≤ probBytes.length
  sort_get : ∀ s < prob.sorts.size, ∃ sr, prob.sorts[s]? = some sr ∧
    sr.kind.toUInt32 = rd32Bs probBytes (prob.hdr.layout.sortOff + 16 * s + 4)
  sym_get : ∀ s < prob.syms.size, ∃ sym, prob.syms[s]? = some sym ∧
    sym.kind.toUInt8 = (rd32Bs probBytes (prob.hdr.layout.symOff + 16 * s + 4)).toUInt8 ∧
    sym.arity = rd32Bs probBytes (prob.hdr.layout.symOff + 16 * s + 4) >>> 8 ∧
    sym.retSort = rd32Bs probBytes (prob.hdr.layout.symOff + 16 * s + 8) ∧
    sym.argPoolOff = rd32Bs probBytes (prob.hdr.layout.symOff + 16 * s + 12)
  node_get : ∀ id < prob.nodes.size, ∃ nd, prob.nodes[id]? = some nd ∧
    nd.a0 = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id) ∧
    nd.a1 = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 4) ∧
    nd.op = (rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 8)).toUInt16 ∧
    nd.ar.toUInt16 = (rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 8) >>> 16).toUInt16 ∧
    nd.sortId = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 12)
  pool_get : ∀ p < prob.pool.size,
    prob.pool[p]? = some (rd32Bs probBytes (prob.hdr.layout.poolOff + 4 * p))

private theorem ProbWireView.node_sortId {probBytes : List UInt8} {prob : SundanceProb}
    (hv : ProbWireView probBytes prob) (id : Nat) (hid : id < prob.nodes.size) :
    ∃ nd, prob.nodes[id]? = some nd ∧
      nd.sortId = rd32Bs probBytes (prob.hdr.layout.nodeOff + 16 * id + 12) := by
  obtain ⟨nd, hnd, _, _, _, _, hsid⟩ := hv.node_get id hid
  exact ⟨nd, hnd, hsid⟩

private theorem ProbWireView.of_decode {probBytes : List UInt8} {prob : SundanceProb}
    (hprob : decodeProbBytes? probBytes = some prob) : ProbWireView probBytes prob := by
  have he := decodeProbBytes?_elim hprob
  have hpbLt : prob.hdr.probBytes.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hso := decodeSortRecs?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsy := decodeSymRecs?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hno := decodeNodeRecs?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpo := decodeU32Array?_elim he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hns : prob.sorts.size = prob.hdr.nSorts.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hny : prob.syms.size = prob.hdr.nSyms.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnn : prob.nodes.size = prob.hdr.nNodes.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp : prob.pool.size = prob.hdr.nPool.toNat := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhdr : probHdrFromBs probBytes = prob.hdr := by
    obtain ⟨hdrWs, hhw, hhd⟩ := probHeader_ofWords?_of_bs probBytes he.2.2.2.1
    unfold decodeProbBytes? at hprob
    simp only [Option.bind_eq_bind, hhw, Option.bind_some, hhd] at hprob
    split at hprob; · cases hprob
    split at hprob; · cases hprob
    split at hprob; · cases hprob
    cases h1 : decodeSortRecs? probBytes (probHdrFromBs probBytes).layout.sortOff
        (probHdrFromBs probBytes).nSorts.toNat <;> rw [h1] at hprob
    · cases hprob
    simp only [Option.bind_some] at hprob
    cases h2 : decodeSymRecs? probBytes (probHdrFromBs probBytes).layout.symOff
        (probHdrFromBs probBytes).nSyms.toNat <;> rw [h2] at hprob
    · cases hprob
    simp only [Option.bind_some] at hprob
    cases h3 : decodeNodeRecs? probBytes (probHdrFromBs probBytes).layout.nodeOff
        (probHdrFromBs probBytes).nNodes.toNat <;> rw [h3] at hprob
    · cases hprob
    simp only [Option.bind_some] at hprob
    cases h4 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.poolOff
        (probHdrFromBs probBytes).nPool.toNat <;> rw [h4] at hprob
    · cases hprob
    simp only [Option.bind_some] at hprob
    cases h5 : decodeU64Array? probBytes (probHdrFromBs probBytes).layout.litOff
        (probHdrFromBs probBytes).nLit.toNat <;> rw [h5] at hprob
    · cases hprob
    simp only [Option.bind_some] at hprob
    cases h6 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.assertOff
        (probHdrFromBs probBytes).nAsserts.toNat <;> rw [h6] at hprob
    · cases hprob
    simp only [Option.bind_some] at hprob
    cases h7 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.lemmaOff
        (probHdrFromBs probBytes).nLemmas.toNat <;> rw [h7] at hprob
    · cases hprob
    simp only [Option.bind_some] at hprob
    cases h8 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.dtOff
        (probHdrFromBs probBytes).nDt.toNat <;> rw [h8] at hprob
    · cases hprob
    simp only [Option.bind_some] at hprob
    cases h9 : decodeDtTable? _ <;> rw [h9] at hprob
    · cases hprob
    simp only [Option.bind_some, Option.some.injEq] at hprob
    subst hprob; rfl
  refine
    { hdr_eq := hhdr, len_lt := by omega, len_64 := he.2.2.2.1
      nSorts_eq := by rw [he.2.2.2.2.1, hns], nSyms_eq := by rw [he.2.2.2.2.2.1, hny]
      nNodes_eq := by rw [he.2.2.2.2.2.2.1, hnn], nPool_eq := by rw [he.2.2.2.2.2.2.2.1, hnp]
      sort_bound := by rw [hns]; exact hso.1, sym_bound := by rw [hny]; exact hsy.1
      node_bound := by rw [hnn]; exact hno.1, pool_bound := by rw [hnp]; exact hpo.1
      sort_get := fun s hs => by
        obtain ⟨r, hr, _, hk, _, _⟩ := hso.2.2 s (by omega); exact ⟨r, hr, hk⟩
      sym_get := fun s hs => by
        obtain ⟨r, hr, _, hk, ha, hrt, hpoff⟩ := hsy.2.2 s (by omega)
        exact ⟨r, hr, hk, ha, hrt, hpoff⟩
      node_get := fun id hid => by
        obtain ⟨r, hr, ha0, ha1, hop, har, hsid⟩ := hno.2.2 id (by omega)
        exact ⟨r, hr, ha0, ha1, hop, har, hsid⟩
      pool_get := fun p hp => hpo.2.2 p (by omega) }

private theorem inline2_op_bool {op : UInt16} (hge : 9 ≤ op.toNat) (hle : op.toNat ≤ 12) :
    op = NodeOp.and.toUInt16 ∨ op = NodeOp.or.toUInt16 ∨
    op = NodeOp.xor.toUInt16 ∨ op = NodeOp.implies.toUInt16 := by
  have : op.toNat = 9 ∨ op.toNat = 10 ∨ op.toNat = 11 ∨ op.toNat = 12 := by omega
  rcases this with h | h | h | h
  · left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; right; left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; right; right; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)

private theorem inline2_op_intRel {op : UInt16} (hge : 41 ≤ op.toNat) (hle : op.toNat ≤ 44) :
    op = NodeOp.intLe.toUInt16 ∨ op = NodeOp.intLt.toUInt16 ∨
    op = NodeOp.intGe.toUInt16 ∨ op = NodeOp.intGt.toUInt16 := by
  have : op.toNat = 41 ∨ op.toNat = 42 ∨ op.toNat = 43 ∨ op.toNat = 44 := by omega
  rcases this with h | h | h | h
  · left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; right; left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; right; right; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)

private theorem inline2_op_realRel {op : UInt16} (hge : 58 ≤ op.toNat) (hle : op.toNat ≤ 61) :
    op = NodeOp.realLe.toUInt16 ∨ op = NodeOp.realLt.toUInt16 ∨
    op = NodeOp.realGe.toUInt16 ∨ op = NodeOp.realGt.toUInt16 := by
  have : op.toNat = 58 ∨ op.toNat = 59 ∨ op.toNat = 60 ∨ op.toNat = 61 := by omega
  rcases this with h | h | h | h
  · left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; right; left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  · right; right; right; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)

private theorem pool_sum_le_v4 {a0 a1 nPool : BitVec 64} {nP : Nat}
    (hnP : nPool.toNat = nP) (hnPLt : nP < 2 ^ 60)
    (h0 : ¬ nPool.toNat < a0.toNat)
    (h1 : ¬ (2 ^ 64 - a0.toNat + nPool.toNat) % 2 ^ 64 < a1.toNat) :
    a0.toNat + a1.toNat ≤ nP := by
  rw [hnP] at h0 h1
  have hsub : (2 ^ 64 - a0.toNat + nP) % 2 ^ 64 = nP - a0.toNat := by omega
  rw [hsub] at h1; omega

/-- Shared WP proof for the symbol-reference check (`ar == inline0 && op == symRef` and
`ar == symRef`), starting at the first `sc_rd32` call after `a0 < n_syms`. -/
private theorem wp_typed_symref {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {probBytes : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {probPtr symOff a0Bv sidBv : BitVec 64} {n : NodeRec}
    (hm : (bytes probPtr probBytes ⋆ R) mem) (hv : ProbWireView probBytes prob)
    (hsym : symOff.toNat = prob.hdr.layout.symOff)
    (ha0Lt : n.a0.toNat < prob.syms.size)
    (ha0 : a0Bv.toNat = n.a0.toNat) (hsid : sidBv.toNat = n.sortId.toNat)
    (hret0 : Q (0, ()) mem)
    (hret1 : (∃ sym : SymRec, prob.syms[n.a0.toNat]? = some sym ∧
        sym.retSort = n.sortId ∧ (sym.kind = .varSym ∨ sym.arity = 0)) → Q (1#64, ()) mem) :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var probPtr, Arg.var (symOff + a0Bv * 16 + 4, ()).fst, ()) fun ⟨sw1, ⟨⟩⟩ =>
        .let_ (Op.mk (.and i64) (Arg.var sw1, Arg.imm 255, ())) fun ⟨sk, ⟨⟩⟩ =>
          .let_ (Op.mk (.mul i64) (Arg.var a0Bv, Arg.imm 16, ())) fun ⟨o2, ⟨⟩⟩ =>
            .let_ (Op.mk (.add i64) (Arg.var symOff, Arg.var o2, ())) fun ⟨p2, ⟨⟩⟩ =>
              .let_ (Op.mk (.add i64) (Arg.var p2, Arg.imm 8, ())) fun ⟨p2', ⟨⟩⟩ =>
                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                  (Arg.var probPtr, Arg.var p2', ()) fun ⟨sret, ⟨⟩⟩ =>
                  .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                    (Arg.var sk, Arg.imm 1, ())) fun ⟨c1, ⟨⟩⟩ =>
                    .jnz (Arg.var c1)
                      (.group (sig := [[i64]])
                        (fun _ => .cons (fun ⟨v, ⟨⟩⟩ => .ret (Arg.var v, ())) .nil)
                        (fun ⟨Jr, ⟨⟩⟩ =>
                          .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                            (Arg.var sret, Arg.var sidBv, ())) fun ⟨c2, ⟨⟩⟩ =>
                            .jnz (Arg.var c2) (.jump Jr (Arg.imm 1, ()))
                              (.jump Jr (Arg.imm 0, ()))))
                      (.let_ (Op.mk (.lshr i64) (Arg.var sw1, Arg.imm 8, ())) fun ⟨sar, ⟨⟩⟩ =>
                        .group (sig := [[i64]])
                          (fun _ => .cons (fun ⟨v, ⟨⟩⟩ => .ret (Arg.var v, ())) .nil)
                          (fun ⟨Jr, ⟨⟩⟩ =>
                            .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                              (Arg.var sar, Arg.imm 0, ())) fun ⟨c3, ⟨⟩⟩ =>
                              .jnz (Arg.var c3)
                                (.let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                                  (Arg.var sret, Arg.var sidBv, ())) fun ⟨c4, ⟨⟩⟩ =>
                                  .jnz (Arg.var c4) (.jump Jr (Arg.imm 1, ()))
                                    (.jump Jr (Arg.imm 0, ())))
                                (.jump Jr (Arg.imm 0, ()))))) mem := by
  have hlen60 := hv.len_lt
  have hsymB := hv.sym_bound
  obtain ⟨sym, hsymRec, hsymK, hsymAr, hsymRet, _⟩ := hv.sym_get n.a0.toNat ha0Lt
  sym =>
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    ftactic =>
      have hskEq : (rd32Bv64 probBytes (symOff + a0Bv * 16 + 4).toNat &&& 255#64).toNat =
          sym.kind.toUInt8.toNat := by
        have ho : (symOff + a0Bv * 16 + 4).toNat =
            prob.hdr.layout.symOff + 16 * n.a0.toNat + 4 := by bv_omega
        rw [rd32Bv64_and_255_toNat_v4, ho, ← hsymK]
      have hsarEq : (rd32Bv64 probBytes (symOff + a0Bv * 16 + 4).toNat >>> (8 : Nat)).toNat =
          sym.arity.toNat := by
        have ho : (symOff + a0Bv * 16 + 4).toNat =
            prob.hdr.layout.symOff + 16 * n.a0.toNat + 4 := by bv_omega
        rw [rd32Bv64_shr8_toNat_v4, ho, ← hsymAr]
      have hsretEq : (rd32Bv64 probBytes (symOff + a0Bv * 16 + 8).toNat).toNat =
          sym.retSort.toNat := by
        have ho : (symOff + a0Bv * 16 + 8).toNat =
            prob.hdr.layout.symOff + 16 * n.a0.toNat + 8 := by bv_omega
        rw [rd32Bv64_toNat, ho, ← hsymRet]
      generalize hg1 : rd32Bv64 probBytes (symOff + a0Bv * 16 + 4).toNat = sw1Bv
      generalize hg2 : rd32Bv64 probBytes (symOff + a0Bv * 16 + 8).toNat = sretBv
      rw [hg1] at hskEq hsarEq; rw [hg2] at hsretEq; clear hg1 hg2
      sym =>
        fsteps
        · tactic =>
            exact hret1 ⟨sym, hsymRec, u32_eq_of_toNat (by bv_omega),
              Or.inl (symKind_var_of_toNat (by
                have h1 : sw1Bv &&& 255 = 1 := by assumption
                rw [← hskEq, show (255#64 : BitVec 64) = 255 from rfl, h1]; rfl))⟩
        · tactic => exact hret0
        · tactic =>
            exact hret1 ⟨sym, hsymRec, u32_eq_of_toNat (by bv_omega),
              Or.inr (u32_eq_of_toNat (by
                have h1 : sw1Bv >>> (8 : Nat) = 0 := by assumption
                rw [← hsarEq, h1]; rfl))⟩
        · tactic => exact hret0
        · tactic => exact hret0

/-- Reusable WP proof for `while (k < a1) { cid = pool[a0+k]; csid = node[cid].sid;
ckind = sort[csid].kind; if (ckind != want) return 0; k = k + 1; } return 1;`. -/
private theorem wp_typed_pool_kind_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {probBytes : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {probPtr sortOff nodeOff poolOff a0Bv a1Bv wantBv : BitVec 64}
    {i : Nat} {n : NodeRec} {wantKind : SortKind}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hv : ProbWireView probBytes prob) (hwf : ProbDagWf prob)
    (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .pooled) (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (hnoq : n.op ≠ NodeOp.forallOp.toUInt16 ∧ n.op ≠ NodeOp.existsOp.toUInt16)
    (hsort : sortOff.toNat = prob.hdr.layout.sortOff)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (ha0 : a0Bv.toNat = n.a0.toNat) (ha1 : a1Bv.toNat = n.a1.toNat)
    (hwant : ∀ k : SortKind, k.toUInt32.toNat = wantBv.toNat → k = wantKind)
    (hret0 : Q (0, ()) mem)
    (hret1 : (∀ k < n.a1.toNat,
        ∃ pk, prob.pool[n.a0.toNat + k]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = wantKind) →
      Q (1#64, ()) mem) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jl, ⟨⟩⟩ => .cons (fun ⟨k, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var k, Arg.var a1Bv, ()))
            fun ⟨c, ⟨⟩⟩ =>
              .jnz (Arg.var c)
                (.let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.var k, ())) fun ⟨idx, ⟨⟩⟩ =>
                  .let_ (Op.mk (.mul i64) (Arg.var idx, Arg.imm 4, ())) fun ⟨o1, ⟨⟩⟩ =>
                    .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o1, ())) fun ⟨p1, ⟨⟩⟩ =>
                      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                        (Arg.var probPtr, Arg.var p1, ()) fun ⟨cid, ⟨⟩⟩ =>
                          .let_ (Op.mk (.mul i64) (Arg.var cid, Arg.imm 16, ())) fun ⟨o2, ⟨⟩⟩ =>
                            .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var o2, ()))
                              fun ⟨p2, ⟨⟩⟩ =>
                              .let_ (Op.mk (.add i64) (Arg.var p2, Arg.imm 12, ()))
                                fun ⟨p2', ⟨⟩⟩ =>
                                .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                  (Arg.var probPtr, Arg.var p2', ()) fun ⟨csid, ⟨⟩⟩ =>
                                    .let_ (Op.mk (.mul i64) (Arg.var csid, Arg.imm 16, ()))
                                      fun ⟨o3, ⟨⟩⟩ =>
                                      .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var o3, ()))
                                        fun ⟨p3, ⟨⟩⟩ =>
                                        .let_ (Op.mk (.add i64) (Arg.var p3, Arg.imm 4, ()))
                                          fun ⟨p3', ⟨⟩⟩ =>
                                          .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                            (Arg.var probPtr, Arg.var p3', ()) fun ⟨ck, ⟨⟩⟩ =>
                                              .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
                                                (Arg.var ck, Arg.var wantBv, ())) fun ⟨c2, ⟨⟩⟩ =>
                                                .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
                                                  (.let_ (Op.mk (.add i64)
                                                    (Arg.var k, Arg.imm 1, ()))
                                                    fun ⟨k1, ⟨⟩⟩ => .jump Jl (Arg.var k1, ())))
                (.ret (Arg.imm 1, ()))) .nil)
        (fun ⟨Jl, ⟨⟩⟩ => .jump Jl (Arg.imm 0, ()))) mem := by
  have hlen60 := hv.len_lt
  have hsortB := hv.sort_bound
  have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ n.a1.toNat ∧
      ∀ j < k.toNat,
        ∃ pk, prob.pool[n.a0.toNat + j]? = some pk ∧
        ∃ ck, prob.nodes[pk.toNat]? = some ck ∧
        ∃ sk, prob.sorts[ck.sortId.toNat]? = some sk ∧ sk.kind = wantKind)
    (fun (k, ()) _ => n.a1.toNat - k.toNat)
    (fun Jl hJl => ?_) (fun Jl (k, ()) ml hinv ih => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by bv_omega⟩
  · rcases hinv with ⟨rfl, hkLe, hall⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < n.a1.toNat := by bv_omega
          have hpk := hv.pool_get (n.a0.toNat + k.toNat) (by omega)
          have hckLt := Nat.lt_trans (probDagWf_pooled_child_lt hwf hi hn har hpb hnoq hkLt hpk) hi
          obtain ⟨ck, hck, _, _, _, _, hckSid⟩ := hv.node_get _ hckLt
          have hcksLt : ck.sortId.toNat < prob.sorts.size := (hwf.1.2 _ hckLt ck hck).2.1
          obtain ⟨sk, hsk, hskK⟩ := hv.sort_get ck.sortId.toNat hcksLt
          sym =>
            fcall hRd32
            fsteps_nogrp
            ftactic =>
              have hcidEq : (rd32Bv64 probBytes (poolOff + (a0Bv + k) * 4).toNat).toNat =
                  (rd32Bs probBytes (prob.hdr.layout.poolOff +
                    4 * (n.a0.toNat + k.toNat))).toNat := by
                have ho : (poolOff + (a0Bv + k) * 4).toNat =
                    prob.hdr.layout.poolOff + 4 * (n.a0.toNat + k.toNat) := by bv_omega
                rw [rd32Bv64_toNat, ho]
              generalize hg : rd32Bv64 probBytes (poolOff + (a0Bv + k) * 4).toNat = cidBv
              rw [hg] at hcidEq; clear hg
              sym =>
                fcall hRd32
                fsteps_nogrp
                ftactic =>
                  have hcsEq : (rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat).toNat =
                      ck.sortId.toNat := by
                    have ho : (nodeOff + cidBv * 16 + 12).toNat = prob.hdr.layout.nodeOff +
                        16 * (rd32Bs probBytes (prob.hdr.layout.poolOff +
                          4 * (n.a0.toNat + k.toNat))).toNat + 12 := by bv_omega
                    rw [rd32Bv64_toNat, ho, ← hckSid]
                  generalize hg : rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat = csidBv
                  rw [hg] at hcsEq; clear hg
                  sym =>
                    fcall hRd32
                    ftactic =>
                      have hckEq : (rd32Bv64 probBytes (sortOff + csidBv * 16 + 4).toNat).toNat =
                          sk.kind.toUInt32.toNat := by
                        have ho : (sortOff + csidBv * 16 + 4).toNat =
                            prob.hdr.layout.sortOff + 16 * ck.sortId.toNat + 4 := by bv_omega
                        rw [rd32Bv64_toNat, ho, ← hskK]
                      generalize hg : rd32Bv64 probBytes (sortOff + csidBv * 16 + 4).toNat = ckBv
                      rw [hg] at hckEq; clear hg
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hret0
                        · tactic => bv_omega
                        · tactic =>
                            have hckW : ckBv = wantBv := by assumption
                            have hskW : sk.kind = wantKind :=
                              hwant sk.kind (by rw [← hckEq, hckW])
                            have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                            refine ⟨rfl, by omega, fun j hj => ?_⟩
                            rw [hk1] at hj
                            by_cases hje : j < k.toNat
                            · exact hall j hje
                            · have hjEq : j = k.toNat := by omega
                              subst hjEq; exact ⟨_, hpk, ck, hck, sk, hsk, hskW⟩
      · tactic =>
          have hkEq : k.toNat = n.a1.toNat := by bv_omega
          rw [hkEq] at hall; exact hret1 hall

/-- Reusable WP proof for the binder-variable typing loop in `FORALL`/`EXISTS`. -/
private theorem wp_typed_quant_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {probBytes : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {probPtr symOff poolOff nSortsBv nSymsBv a0Bv nvBv : BitVec 64} {n : NodeRec}
    (hm : (bytes probPtr probBytes ⋆ R) mem) (hv : ProbWireView probBytes prob)
    (hsym : symOff.toNat = prob.hdr.layout.symOff) (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hnSorts : nSortsBv.toNat = prob.sorts.size) (hnSyms : nSymsBv.toNat = prob.syms.size)
    (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (ha0 : a0Bv.toNat = n.a0.toNat) (hnv : nvBv.toNat = n.a1.toNat - 1)
    (hret0 : Q (0, ()) mem)
    (hret1 : (∀ j < n.a1.toNat - 1,
        ∃ vsym, prob.pool[n.a0.toNat + j]? = some vsym ∧
        ∃ srec, prob.syms[vsym.toNat]? = some srec ∧ srec.retSort.toNat < prob.sorts.size) →
      Q (1#64, ()) mem) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jl, ⟨⟩⟩ => .cons (fun ⟨k, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var k, Arg.var nvBv, ()))
            fun ⟨c, ⟨⟩⟩ =>
              .jnz (Arg.var c)
                (.let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.var k, ())) fun ⟨idx, ⟨⟩⟩ =>
                  .let_ (Op.mk (.mul i64) (Arg.var idx, Arg.imm 4, ())) fun ⟨o1, ⟨⟩⟩ =>
                    .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o1, ())) fun ⟨p1, ⟨⟩⟩ =>
                      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                        (Arg.var probPtr, Arg.var p1, ()) fun ⟨vsym, ⟨⟩⟩ =>
                          .let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                            (Arg.var vsym, Arg.var nSymsBv, ())) fun ⟨c2, ⟨⟩⟩ =>
                            .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
                              (.let_ (Op.mk (.mul i64) (Arg.var vsym, Arg.imm 16, ()))
                                fun ⟨o2, ⟨⟩⟩ =>
                                .let_ (Op.mk (.add i64) (Arg.var symOff, Arg.var o2, ()))
                                  fun ⟨p2, ⟨⟩⟩ =>
                                  .let_ (Op.mk (.add i64) (Arg.var p2, Arg.imm 8, ()))
                                    fun ⟨p2', ⟨⟩⟩ =>
                                    .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                      (Arg.var probPtr, Arg.var p2', ()) fun ⟨vret, ⟨⟩⟩ =>
                                      .let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                                        (Arg.var vret, Arg.var nSortsBv, ())) fun ⟨c3, ⟨⟩⟩ =>
                                        .jnz (Arg.var c3) (.ret (Arg.imm 0, ()))
                                          (.let_ (Op.mk (.add i64) (Arg.var k, Arg.imm 1, ()))
                                            fun ⟨k1, ⟨⟩⟩ => .jump Jl (Arg.var k1, ()))))
                (.ret (Arg.imm 1, ()))) .nil)
        (fun ⟨Jl, ⟨⟩⟩ => .jump Jl (Arg.imm 0, ()))) mem := by
  have hlen60 := hv.len_lt
  have hsymB := hv.sym_bound
  have hpoolB := hv.pool_bound
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ n.a1.toNat - 1 ∧
      ∀ j < k.toNat,
        ∃ vsym, prob.pool[n.a0.toNat + j]? = some vsym ∧
        ∃ srec, prob.syms[vsym.toNat]? = some srec ∧ srec.retSort.toNat < prob.sorts.size)
    (fun (k, ()) _ => (n.a1.toNat - 1) - k.toNat)
    (fun Jl hJl => ?_) (fun Jl (k, ()) ml hinv ih => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by bv_omega⟩
  · rcases hinv with ⟨rfl, hkLe, hall⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < n.a1.toNat - 1 := by bv_omega
          have hpv := hv.pool_get (n.a0.toNat + k.toNat) (by omega)
          sym =>
            fcall hRd32
            ftactic =>
              have hvsEq : (rd32Bv64 probBytes (poolOff + (a0Bv + k) * 4).toNat).toNat =
                  (rd32Bs probBytes (prob.hdr.layout.poolOff +
                    4 * (n.a0.toNat + k.toNat))).toNat := by
                have ho : (poolOff + (a0Bv + k) * 4).toNat =
                    prob.hdr.layout.poolOff + 4 * (n.a0.toNat + k.toNat) := by bv_omega
                rw [rd32Bv64_toNat, ho]
              generalize hg : rd32Bv64 probBytes (poolOff + (a0Bv + k) * 4).toNat = vsymBv
              rw [hg] at hvsEq; clear hg
              sym =>
                fsteps_nogrp
                · tactic => exact hret0
                · ftactic =>
                    have hvsLt : (rd32Bs probBytes (prob.hdr.layout.poolOff +
                        4 * (n.a0.toNat + k.toNat))).toNat < prob.syms.size := by bv_omega
                    obtain ⟨srec, hsrec, _, _, hsret, _⟩ := hv.sym_get _ hvsLt
                    sym =>
                      fcall hRd32
                      ftactic =>
                        have hvrEq : (rd32Bv64 probBytes (symOff + vsymBv * 16 + 8).toNat).toNat =
                            srec.retSort.toNat := by
                          have ho : (symOff + vsymBv * 16 + 8).toNat = prob.hdr.layout.symOff +
                              16 * (rd32Bs probBytes (prob.hdr.layout.poolOff +
                                4 * (n.a0.toNat + k.toNat))).toNat + 8 := by bv_omega
                          rw [rd32Bv64_toNat, ho, ← hsret]
                        generalize hg : rd32Bv64 probBytes (symOff + vsymBv * 16 + 8).toNat = vretBv
                        rw [hg] at hvrEq; clear hg
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hret0
                          · tactic => bv_omega
                          · tactic =>
                              have hvrLt : srec.retSort.toNat < prob.sorts.size := by bv_omega
                              have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                              refine ⟨rfl, by omega, fun j hj => ?_⟩
                              rw [hk1] at hj
                              by_cases hje : j < k.toNat
                              · exact hall j hje
                              · have hjEq : j = k.toNat := by omega
                                subst hjEq; exact ⟨_, hpv, srec, hsrec, hvrLt⟩
      · tactic =>
          have hkEq : k.toNat = n.a1.toNat - 1 := by bv_omega
          rw [hkEq] at hall; exact hret1 hall

/-- Reusable WP proof for the argument-sort loop in `SYMAPP`. -/
private theorem wp_typed_symapp_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {probBytes : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {probPtr nodeOff poolOff a0Bv sarBv soffBv : BitVec 64}
    {i : Nat} {n : NodeRec} {sym : SymRec}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hv : ProbWireView probBytes prob) (hwf : ProbDagWf prob)
    (hi : i < prob.nodes.size) (hn : prob.nodes[i]? = some n)
    (har : n.ar = .symApp) (ha1Ge : 1 ≤ n.a1.toNat)
    (hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size)
    (hsarA : sym.arity.toNat = n.a1.toNat - 1)
    (hsoffPb : sym.argPoolOff.toNat + sym.arity.toNat ≤ prob.pool.size)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (ha0 : a0Bv.toNat = n.a0.toNat) (hsar : sarBv.toNat = sym.arity.toNat)
    (hsoff : soffBv.toNat = sym.argPoolOff.toNat)
    (hret0 : Q (0, ()) mem)
    (hret1 : (∀ j < sym.arity.toNat,
        ∃ cid, prob.pool[n.a0.toNat + 1 + j]? = some cid ∧
        ∃ cn, prob.nodes[cid.toNat]? = some cn ∧
        prob.pool[sym.argPoolOff.toNat + j]? = some cn.sortId) →
      Q (1#64, ()) mem) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun ⟨Jl, ⟨⟩⟩ => .cons (fun ⟨k, ⟨⟩⟩ =>
          .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var k, Arg.var sarBv, ()))
            fun ⟨c, ⟨⟩⟩ =>
              .jnz (Arg.var c)
                (.let_ (Op.mk (.add i64) (Arg.var a0Bv, Arg.imm 1, ())) fun ⟨a01, ⟨⟩⟩ =>
                  .let_ (Op.mk (.add i64) (Arg.var a01, Arg.var k, ())) fun ⟨idx, ⟨⟩⟩ =>
                    .let_ (Op.mk (.mul i64) (Arg.var idx, Arg.imm 4, ())) fun ⟨o1, ⟨⟩⟩ =>
                      .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o1, ())) fun ⟨p1, ⟨⟩⟩ =>
                        .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                          (Arg.var probPtr, Arg.var p1, ()) fun ⟨cid, ⟨⟩⟩ =>
                            .let_ (Op.mk (.mul i64) (Arg.var cid, Arg.imm 16, ())) fun ⟨o2, ⟨⟩⟩ =>
                              .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var o2, ()))
                                fun ⟨p2, ⟨⟩⟩ =>
                                .let_ (Op.mk (.add i64) (Arg.var p2, Arg.imm 12, ()))
                                  fun ⟨p2', ⟨⟩⟩ =>
                                  .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                    (Arg.var probPtr, Arg.var p2', ()) fun ⟨csid, ⟨⟩⟩ =>
                                      .let_ (Op.mk (.add i64) (Arg.var soffBv, Arg.var k, ()))
                                        fun ⟨sidx, ⟨⟩⟩ =>
                                        .let_ (Op.mk (.mul i64) (Arg.var sidx, Arg.imm 4, ()))
                                          fun ⟨o3, ⟨⟩⟩ =>
                                          .let_ (Op.mk (.add i64) (Arg.var poolOff, Arg.var o3, ()))
                                            fun ⟨p3, ⟨⟩⟩ =>
                                            .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                                              (Arg.var probPtr, Arg.var p3, ()) fun ⟨esid, ⟨⟩⟩ =>
                                                .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
                                                  (Arg.var csid, Arg.var esid, ())) fun ⟨c2, ⟨⟩⟩ =>
                                                  .jnz (Arg.var c2) (.ret (Arg.imm 0, ()))
                                                    (.let_ (Op.mk (.add i64)
                                                      (Arg.var k, Arg.imm 1, ()))
                                                      fun ⟨k1, ⟨⟩⟩ => .jump Jl (Arg.var k1, ())))
                (.ret (Arg.imm 1, ()))) .nil)
        (fun ⟨Jl, ⟨⟩⟩ => .jump Jl (Arg.imm 0, ()))) mem := by
  have hlen60 := hv.len_lt
  have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound
  refine wp_loop_inv (ts := [i64])
    (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ sym.arity.toNat ∧
      ∀ j < k.toNat,
        ∃ cid, prob.pool[n.a0.toNat + 1 + j]? = some cid ∧
        ∃ cn, prob.nodes[cid.toNat]? = some cn ∧
        prob.pool[sym.argPoolOff.toNat + j]? = some cn.sortId)
    (fun (k, ()) _ => sym.arity.toNat - k.toNat)
    (fun Jl hJl => ?_) (fun Jl (k, ()) ml hinv ih => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by bv_omega⟩
  · rcases hinv with ⟨rfl, hkLe, hall⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt : k.toNat < sym.arity.toNat := by bv_omega
          have hcidP := hv.pool_get (n.a0.toNat + 1 + k.toNat) (by omega)
          have hcnLt := Nat.lt_trans
            (probDagWf_symApp_child_lt hwf hi hn har ha1Ge hpb (by omega) hcidP) hi
          obtain ⟨cn, hcn, _, _, _, _, hcnSid⟩ := hv.node_get _ hcnLt
          have hexpP := hv.pool_get (sym.argPoolOff.toNat + k.toNat) (by omega)
          sym =>
            fcall hRd32
            fsteps_nogrp
            ftactic =>
              have hcidEq : (rd32Bv64 probBytes (poolOff + (a0Bv + 1 + k) * 4).toNat).toNat =
                  (rd32Bs probBytes (prob.hdr.layout.poolOff +
                    4 * (n.a0.toNat + 1 + k.toNat))).toNat := by
                have ho : (poolOff + (a0Bv + 1 + k) * 4).toNat =
                    prob.hdr.layout.poolOff + 4 * (n.a0.toNat + 1 + k.toNat) := by bv_omega
                rw [rd32Bv64_toNat, ho]
              generalize hg : rd32Bv64 probBytes (poolOff + (a0Bv + 1 + k) * 4).toNat = cidBv
              rw [hg] at hcidEq; clear hg
              sym =>
                fcall hRd32
                fsteps_nogrp
                ftactic =>
                  have hcsEq : (rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat).toNat =
                      cn.sortId.toNat := by
                    have ho : (nodeOff + cidBv * 16 + 12).toNat = prob.hdr.layout.nodeOff +
                        16 * (rd32Bs probBytes (prob.hdr.layout.poolOff +
                          4 * (n.a0.toNat + 1 + k.toNat))).toNat + 12 := by bv_omega
                    rw [rd32Bv64_toNat, ho, ← hcnSid]
                  generalize hg : rd32Bv64 probBytes (nodeOff + cidBv * 16 + 12).toNat = csidBv
                  rw [hg] at hcsEq; clear hg
                  sym =>
                    fcall hRd32
                    ftactic =>
                      have hexEq : (rd32Bv64 probBytes (poolOff + (soffBv + k) * 4).toNat).toNat =
                          (rd32Bs probBytes (prob.hdr.layout.poolOff +
                            4 * (sym.argPoolOff.toNat + k.toNat))).toNat := by
                        have ho : (poolOff + (soffBv + k) * 4).toNat =
                            prob.hdr.layout.poolOff + 4 * (sym.argPoolOff.toNat + k.toNat) := by
                          bv_omega
                        rw [rd32Bv64_toNat, ho]
                      generalize hg : rd32Bv64 probBytes (poolOff + (soffBv + k) * 4).toNat = esidBv
                      rw [hg] at hexEq; clear hg
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hret0
                        · tactic => bv_omega
                        · tactic =>
                            have hsame : csidBv = esidBv := by assumption
                            have hsidMatch : rd32Bs probBytes (prob.hdr.layout.poolOff +
                                4 * (sym.argPoolOff.toNat + k.toNat)) = cn.sortId :=
                              u32_eq_of_toNat (by rw [← hexEq, ← hsame, hcsEq])
                            have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                            refine ⟨rfl, by omega, fun j hj => ?_⟩
                            rw [hk1] at hj
                            by_cases hje : j < k.toNat
                            · exact hall j hje
                            · have hjEq : j = k.toNat := by omega
                              subst hjEq; rw [hsidMatch] at hexpP
                              exact ⟨_, hcidP, cn, hcn, hexpP⟩
      · tactic =>
          have hkEq : k.toNat = sym.arity.toNat := by bv_omega
          rw [hkEq] at hall; exact hret1 hall


private theorem mk_literal_typed {n : NodeRec} {sr : SortRec}
    (h : ((n.op.toNat = 4 ∨ n.op.toNat = 5) ∧ sr.kind.toUInt32.toNat = 1) ∨
         (n.op.toNat = 6 ∧ sr.kind.toUInt32.toNat = 3) ∨
         (n.op.toNat = 62 ∧ sr.kind.toUInt32.toNat = 2)) :
    ((n.op = NodeOp.intPos.toUInt16 ∨ n.op = NodeOp.intNeg.toUInt16) ∧ sr.kind = .int) ∨
    (n.op = NodeOp.bvLit.toUInt16 ∧ sr.kind = .bv) ∨
    (n.op = NodeOp.realLit.toUInt16 ∧ sr.kind = .real) := by
  rcases h with ⟨ho, hk⟩ | ⟨ho, hk⟩ | ⟨ho, hk⟩
  · left; refine ⟨?_, (sortKind_of_toNat hk).2.1 rfl⟩
    rcases ho with h4 | h5
    · left; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h4)
    · right; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h5)
  · right; left
    exact ⟨u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using ho),
      (sortKind_of_toNat hk).2.2.2.1 rfl⟩
  · right; right
    exact ⟨u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using ho), (sortKind_of_toNat hk).2.2.1 rfl⟩

private theorem mk_inline1_typed {n c0 : NodeRec} {sr sk0 : SortRec}
    (h : (n.op.toNat = 8 ∧ sk0.kind.toUInt32.toNat = 0 ∧ sr.kind.toUInt32.toNat = 0) ∨
         (n.op.toNat = 32 ∧ sk0.kind.toUInt32.toNat = 1 ∧ sr.kind.toUInt32.toNat = 1) ∨
         (n.op.toNat = 51 ∧ sk0.kind.toUInt32.toNat = 2 ∧ sr.kind.toUInt32.toNat = 2) ∨
         (n.op.toNat = 65 ∧ sk0.kind.toUInt32.toNat = 3 ∧ c0.sortId.toNat = n.sortId.toNat) ∨
         (n.op.toNat = 163 ∧ sk0.kind.toUInt32.toNat = 9 ∧ sr.kind.toUInt32.toNat = 0)) :
    (n.op = NodeOp.not.toUInt16 ∧ sk0.kind = .bool ∧ sr.kind = .bool) ∨
    (n.op = NodeOp.intNegOp.toUInt16 ∧ sk0.kind = .int ∧ sr.kind = .int) ∨
    (n.op = NodeOp.realNegOp.toUInt16 ∧ sk0.kind = .real ∧ sr.kind = .real) ∨
    (n.op = NodeOp.bvneg.toUInt16 ∧ sk0.kind = .bv ∧ c0.sortId = n.sortId) ∨
    (n.op = NodeOp.dtTester.toUInt16 ∧ sk0.kind = .dt ∧ sr.kind = .bool) := by
  rcases h with ⟨ho, h0, hr⟩ | ⟨ho, h0, hr⟩ | ⟨ho, h0, hr⟩ | ⟨ho, h0, hr⟩ | ⟨ho, h0, hr⟩
  · exact Or.inl ⟨u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using ho),
      (sortKind_of_toNat h0).1 rfl, (sortKind_of_toNat hr).1 rfl⟩
  · exact Or.inr (Or.inl ⟨u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using ho),
      (sortKind_of_toNat h0).2.1 rfl, (sortKind_of_toNat hr).2.1 rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using ho),
      (sortKind_of_toNat h0).2.2.1 rfl, (sortKind_of_toNat hr).2.2.1 rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using ho),
      (sortKind_of_toNat h0).2.2.2.1 rfl, u32_eq_of_toNat hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using ho),
      (sortKind_of_toNat h0).2.2.2.2 rfl, (sortKind_of_toNat hr).1 rfl⟩)))

private theorem mk_inline2_typed {n c0 c1 : NodeRec} {sr sk0 sk1 : SortRec}
    (h : ((9 ≤ n.op.toNat ∧ n.op.toNat ≤ 12) ∧ sk0.kind.toUInt32.toNat = 0 ∧
            sk1.kind.toUInt32.toNat = 0 ∧ sr.kind.toUInt32.toNat = 0) ∨
         ((n.op.toNat = 13 ∨ n.op.toNat = 14) ∧ c0.sortId.toNat = c1.sortId.toNat ∧
            sr.kind.toUInt32.toNat = 0) ∨
         ((n.op.toNat = 34 ∨ n.op.toNat = 35 ∨ n.op.toNat = 36) ∧ sk0.kind.toUInt32.toNat = 1 ∧
            sk1.kind.toUInt32.toNat = 1 ∧ sr.kind.toUInt32.toNat = 1) ∨
         ((41 ≤ n.op.toNat ∧ n.op.toNat ≤ 44) ∧ sk0.kind.toUInt32.toNat = 1 ∧
            sk1.kind.toUInt32.toNat = 1 ∧ sr.kind.toUInt32.toNat = 0) ∨
         ((n.op.toNat = 53 ∨ n.op.toNat = 54 ∨ n.op.toNat = 55) ∧ sk0.kind.toUInt32.toNat = 2 ∧
            sk1.kind.toUInt32.toNat = 2 ∧ sr.kind.toUInt32.toNat = 2) ∨
         ((58 ≤ n.op.toNat ∧ n.op.toNat ≤ 61) ∧ sk0.kind.toUInt32.toNat = 2 ∧
            sk1.kind.toUInt32.toNat = 2 ∧ sr.kind.toUInt32.toNat = 0) ∨
         ((n.op.toNat = 73 ∨ n.op.toNat = 74 ∨ n.op.toNat = 75) ∧ sk0.kind.toUInt32.toNat = 3 ∧
            c0.sortId.toNat = c1.sortId.toNat ∧ c0.sortId.toNat = n.sortId.toNat)) :
    ((n.op = NodeOp.and.toUInt16 ∨ n.op = NodeOp.or.toUInt16 ∨
      n.op = NodeOp.xor.toUInt16 ∨ n.op = NodeOp.implies.toUInt16) ∧
      sk0.kind = .bool ∧ sk1.kind = .bool ∧ sr.kind = .bool) ∨
    ((n.op = NodeOp.eq.toUInt16 ∨ n.op = NodeOp.distinct.toUInt16) ∧
      c0.sortId = c1.sortId ∧ sr.kind = .bool) ∨
    ((n.op = NodeOp.intAdd.toUInt16 ∨ n.op = NodeOp.intSub.toUInt16 ∨
      n.op = NodeOp.intMul.toUInt16) ∧
      sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .int) ∨
    ((n.op = NodeOp.intLe.toUInt16 ∨ n.op = NodeOp.intLt.toUInt16 ∨
      n.op = NodeOp.intGe.toUInt16 ∨ n.op = NodeOp.intGt.toUInt16) ∧
      sk0.kind = .int ∧ sk1.kind = .int ∧ sr.kind = .bool) ∨
    ((n.op = NodeOp.realAdd.toUInt16 ∨ n.op = NodeOp.realSub.toUInt16 ∨
      n.op = NodeOp.realMul.toUInt16) ∧
      sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .real) ∨
    ((n.op = NodeOp.realLe.toUInt16 ∨ n.op = NodeOp.realLt.toUInt16 ∨
      n.op = NodeOp.realGe.toUInt16 ∨ n.op = NodeOp.realGt.toUInt16) ∧
      sk0.kind = .real ∧ sk1.kind = .real ∧ sr.kind = .bool) ∨
    ((n.op = NodeOp.bvadd.toUInt16 ∨ n.op = NodeOp.bvsub.toUInt16 ∨
      n.op = NodeOp.bvmul.toUInt16) ∧
      sk0.kind = .bv ∧ c0.sortId = c1.sortId ∧ c0.sortId = n.sortId) := by
  rcases h with ⟨⟨h1, h2⟩, k0, k1, kr⟩ | ⟨ho, hs, kr⟩ | ⟨ho, k0, k1, kr⟩ | ⟨⟨h1, h2⟩, k0, k1, kr⟩ |
    ⟨ho, k0, k1, kr⟩ | ⟨⟨h1, h2⟩, k0, k1, kr⟩ | ⟨ho, k0, s1, s2⟩
  · exact Or.inl ⟨inline2_op_bool h1 h2, (sortKind_of_toNat k0).1 rfl,
      (sortKind_of_toNat k1).1 rfl, (sortKind_of_toNat kr).1 rfl⟩
  · refine Or.inr (Or.inl ⟨?_, u32_eq_of_toNat hs, (sortKind_of_toNat kr).1 rfl⟩)
    rcases ho with h1 | h2
    · exact Or.inl (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h1))
    · exact Or.inr (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h2))
  · refine Or.inr (Or.inr (Or.inl ⟨?_, (sortKind_of_toNat k0).2.1 rfl,
      (sortKind_of_toNat k1).2.1 rfl, (sortKind_of_toNat kr).2.1 rfl⟩))
    rcases ho with h1 | h2 | h3
    · exact Or.inl (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h1))
    · exact Or.inr (Or.inl (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h2)))
    · exact Or.inr (Or.inr (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨inline2_op_intRel h1 h2, (sortKind_of_toNat k0).2.1 rfl,
      (sortKind_of_toNat k1).2.1 rfl, (sortKind_of_toNat kr).1 rfl⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, (sortKind_of_toNat k0).2.2.1 rfl,
      (sortKind_of_toNat k1).2.2.1 rfl, (sortKind_of_toNat kr).2.2.1 rfl⟩))))
    rcases ho with h1 | h2 | h3
    · exact Or.inl (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h1))
    · exact Or.inr (Or.inl (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h2)))
    · exact Or.inr (Or.inr (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨inline2_op_realRel h1 h2,
      (sortKind_of_toNat k0).2.2.1 rfl, (sortKind_of_toNat k1).2.2.1 rfl,
      (sortKind_of_toNat kr).1 rfl⟩)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, (sortKind_of_toNat k0).2.2.2.1 rfl,
      u32_eq_of_toNat s1, u32_eq_of_toNat s2⟩)))))
    rcases ho with h1 | h2 | h3
    · exact Or.inl (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h1))
    · exact Or.inr (Or.inl (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h2)))
    · exact Or.inr (Or.inr (u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h3)))


private theorem sc_check_node_typed_one_small (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {probPtr i sortOff symOff nodeOff poolOff : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (hi : i.toNat < prob.nodes.size)
    (hsort : sortOff.toNat = prob.hdr.layout.sortOff)
    (hsym : symOff.toNat = prob.hdr.layout.symOff)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (_hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbNodeTyped prob i.toNat) → Q (rc, ()) mem)
    (hAr : ∀ n, prob.nodes[i.toNat]? = some n →
      n.ar = .inline0 ∨ n.ar = .symRef ∨ n.ar = .literal ∨ n.ar = .inline1) :
    Func.wp Γ sc_check_node_typed_one_body
      (probPtr, i, sortOff, symOff, nodeOff, poolOff, ()) mem Q X := by
  unfold Func.wp sc_check_node_typed_one_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, hna1, hnop, hnar, hnsid⟩ := hv.node_get i.toNat hi
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hi n hn).2.1
  obtain ⟨sr, hsr, hsrk⟩ := hv.sort_get n.sortId.toNat hsidLt
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hsymB := hv.sym_bound
  have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    ftactic =>
      have hnSorts : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
        rw [rd32Bv64_toNat, show (8 : BitVec 64).toNat = 8 from rfl, hv.nSorts_eq]
      have hnSyms : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat, show (12 : BitVec 64).toNat = 12 from rfl, hv.nSyms_eq]
      have hnPool : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat, show (20 : BitVec 64).toNat = 20 from rfl, hv.nPool_eq]
      generalize hns_g : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      rw [hns_g] at hnSorts; clear hns_g
      generalize hny_g : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      rw [hny_g] at hnSyms; clear hny_g
      generalize hnp_g : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      rw [hnp_g] at hnPool; clear hnp_g
      sym =>
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        ftactic =>
          have ha0Eq : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = n.a0.toNat := by
            have ho : (nodeOff + i * 16).toNat =
                prob.hdr.layout.nodeOff + 16 * i.toNat := by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna0]
          have ha1Eq : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = n.a1.toNat := by
            have ho : (nodeOff + i * 16 + 4).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 4 :=
              by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna1]
          have hopEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64).toNat =
              n.op.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 :=
              by bv_omega
            rw [rd32Bv64_and_65535_toNat_v4, ho, ← hnop]
          have harEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat >>> (16 : Nat)).toNat =
              n.ar.toUInt16.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 :=
              by bv_omega
            rw [rd32Bv64_shr16_toNat_v4, ho, ← hnar]
          have hsidEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat =
              n.sortId.toNat := by
            have ho : (nodeOff + i * 16 + 12).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 12 :=
              by bv_omega
            rw [rd32Bv64_toNat, ho, ← hnsid]
          generalize ha0_g : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
          rw [ha0_g] at ha0Eq; clear ha0_g
          generalize ha1_g : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
          rw [ha1_g] at ha1Eq; clear ha1_g
          generalize hw2_g : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat = w2Bv
          rw [hw2_g] at hopEq harEq; clear hw2_g
          generalize hsid_g : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
          rw [hsid_g] at hsidEq; clear hsid_g
          sym =>
            fcall hRd32
            ftactic =>
              have hrkEq : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
                  sr.kind.toUInt32.toNat := by
                have ho : (sortOff + sidBv * 16 + 4).toNat =
                    prob.hdr.layout.sortOff + 16 * n.sortId.toNat + 4 := by bv_omega
                rw [rd32Bv64_toNat, ho, ← hsrk]
              generalize hrk_g : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
              rw [hrk_g] at hrkEq; clear hrk_g
              generalize hop_g : w2Bv &&& 65535#64 = opBv; rw [hop_g] at hopEq; clear hop_g
              generalize har_g : w2Bv >>> (16 : Nat) = arBv; rw [har_g] at harEq; clear har_g
              clear w2Bv hna0 hna1 hnop hnar hnsid hsrk hlen64
              have hArCur : n.ar = .inline0 ∨ n.ar = .symRef ∨ n.ar = .literal ∨ n.ar = .inline1 :=
                hAr n hn
              have hArNat : arBv.toNat = 0 ∨ arBv.toNat = 5 ∨ arBv.toNat = 4 ∨ arBv.toNat = 1 := by
                rcases hArCur with h | h | h | h <;> rw [h] at harEq <;>
                  simp [ArityCode.toUInt16] at harEq <;> omega
              sym =>
                fsteps_nogrp
                · ftactic => -- G0: `inline0`
                    have har0 : n.ar = .inline0 := (arityCode_of_toNat (by bv_omega)).1 rfl
                    refine wp_join_group (fun _ m1 => m1 = mem ∧
                      (n.op = NodeOp.boolTrue.toUInt16 ∨ n.op = NodeOp.boolFalse.toUInt16))
                      (fun _ _ m1 ⟨hm1, hopB⟩ => ?_) (fun Jb hJb => ?_)
                    · subst m1
                      sym =>
                        fsteps
                        all_goals tactic =>
                          first | exact hret0 | exact hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, sr, hsr,
                            by
                              rw [har0]
                              exact Or.inl ⟨hopB, (sortKind_of_toNat (by bv_omega)).1 rfl⟩⟩
                    · sym =>
                        fsteps_nogrp
                        · tactic =>
                            exact ⟨rfl, Or.inl (u16_eq_of_toNat
                              (by simp [NodeOp.toUInt16]; bv_omega))⟩
                        · tactic =>
                            exact ⟨rfl, Or.inr (u16_eq_of_toNat
                              (by simp [NodeOp.toUInt16]; bv_omega))⟩
                        · tactic => exact hret0
                        · ftactic =>
                            have hopS : n.op = NodeOp.symRef.toUInt16 :=
                              u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                            exact wp_typed_symref hRd32 hm hv hsym (by bv_omega) ha0Eq hsidEq hret0
                              fun h => hQ 1#64 (Or.inr rfl) fun _ =>
                                ⟨n, hn, sr, hsr, by rw [har0]; exact Or.inr ⟨hopS, h⟩⟩
                        · tactic => exact hret0
                · tactic => exact hret0
                · ftactic => -- G2: `symRef`
                    have har5 : n.ar = .symRef := (arityCode_of_toNat (by bv_omega)).2.2.2.2.2.1 rfl
                    exact wp_typed_symref hRd32 hm hv hsym (by bv_omega) ha0Eq hsidEq hret0 fun h =>
                      hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, sr, hsr, by rw [har5]; exact h⟩
                · ftactic => -- G3: `literal`
                    have har4 : n.ar = .literal := (arityCode_of_toNat (by bv_omega)).2.2.2.2.1 rfl
                    have hret1 : (((n.op.toNat = 4 ∨ n.op.toNat = 5) ∧ sr.kind.toUInt32.toNat = 1) ∨
                        (n.op.toNat = 6 ∧ sr.kind.toUInt32.toNat = 3) ∨
                        (n.op.toNat = 62 ∧ sr.kind.toUInt32.toNat = 2)) → Q (1, ()) mem := fun h =>
                      hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, sr, hsr, by
                        rw [har4]; exact mk_literal_typed h⟩
                    clear hRd32 hm hv hwf hprob hQ hsort hsym hnode _hpool hsortB hsymB hnodeB
                      hpoolB hlen60 hn hsr hsidLt hnSorts hnSyms hnPool ha0Eq ha1Eq hsidEq harEq
                      har4 hi hAr hArCur hArNat
                    sym =>
                      fsteps
                      all_goals tactic =>
                        first
                        | exact hret0
                        | exact hret1 (by bv_omega)
                · ftactic => -- G4: `inline1`
                    have har1 : n.ar = .inline1 := (arityCode_of_toNat (by bv_omega)).2.1 rfl
                    have ha0Lt := Nat.lt_trans (probDagWf_inline1_lt hwf hi hn har1) hi
                    obtain ⟨c0, hc0, _, _, _, _, hc0sid⟩ := hv.node_get n.a0.toNat ha0Lt
                    have hc0sLt : c0.sortId.toNat < prob.sorts.size :=
                      (hwf.1.2 n.a0.toNat ha0Lt c0 hc0).2.1
                    obtain ⟨sk0, hsk0, hsk0k⟩ := hv.sort_get c0.sortId.toNat hc0sLt
                    sym =>
                      fcall hRd32
                      fsteps_nogrp
                      ftactic =>
                        have hcs0Eq : (rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat).toNat =
                            c0.sortId.toNat := by
                          have ho : (nodeOff + a0Bv * 16 + 12).toNat =
                              prob.hdr.layout.nodeOff + 16 * n.a0.toNat + 12 := by bv_omega
                          rw [rd32Bv64_toNat, ho, ← hc0sid]
                        generalize hg : rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat = cs0Bv
                        rw [hg] at hcs0Eq; clear hg
                        sym =>
                          fcall hRd32
                          ftactic =>
                            have hck0Eq : (rd32Bv64 probBytes
                                (sortOff + cs0Bv * 16 + 4).toNat).toNat =
                                sk0.kind.toUInt32.toNat := by
                              have ho : (sortOff + cs0Bv * 16 + 4).toNat =
                                  prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 4 := by bv_omega
                              rw [rd32Bv64_toNat, ho, ← hsk0k]
                            generalize hg : rd32Bv64 probBytes
                              (sortOff + cs0Bv * 16 + 4).toNat = ck0Bv
                            rw [hg] at hck0Eq; clear hg
                            have hret1 :
                                ((n.op.toNat = 8 ∧ sk0.kind.toUInt32.toNat = 0 ∧
                                    sr.kind.toUInt32.toNat = 0) ∨
                                 (n.op.toNat = 32 ∧ sk0.kind.toUInt32.toNat = 1 ∧
                                    sr.kind.toUInt32.toNat = 1) ∨
                                 (n.op.toNat = 51 ∧ sk0.kind.toUInt32.toNat = 2 ∧
                                    sr.kind.toUInt32.toNat = 2) ∨
                                 (n.op.toNat = 65 ∧ sk0.kind.toUInt32.toNat = 3 ∧
                                    c0.sortId.toNat = n.sortId.toNat) ∨
                                 (n.op.toNat = 163 ∧ sk0.kind.toUInt32.toNat = 9 ∧
                                    sr.kind.toUInt32.toNat = 0)) →
                                Q (1, ()) mem := fun h =>
                              hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, sr, hsr, by
                                rw [har1]; exact ⟨c0, hc0, sk0, hsk0, mk_inline1_typed h⟩⟩
                            clear hRd32 hm hv hwf hprob hQ hsort hsym hnode _hpool hsortB hsymB
                              hnodeB hpoolB hlen60 hn hsr hsidLt hnSorts hnSyms hnPool ha0Eq ha1Eq
                              harEq har1 hi ha0Lt hc0 hc0sid hc0sLt hsk0 hsk0k hAr hArCur hArNat
                            sym =>
                              fsteps
                              all_goals tactic =>
                                first
                                | exact hret0
                                | exact hret1 (by bv_omega)
                all_goals tactic => exfalso; bv_omega

private theorem wp_join_grp_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hBody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hEntry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ P xs) (fun _ xs _m' ⟨hm', hP⟩ => hm' ▸ hBody xs hP)
    (fun J hJ => hEntry J (fun xs hP => hJ xs m ⟨rfl, hP⟩))

private theorem wp_ret_bool_grp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hEntry : ∀ (J : Cont [i64]), (∀ v, Q (v, ()) m → J (v, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil) entry) m :=
  wp_join_grp_mem (fun (v, ()) => Q (v, ()) m) (fun (_, ()) hv => hv)
    (fun J hJ => hEntry J (fun v hv => hJ (v, ()) hv))

private def Inline2PredLo (n c0 c1 : NodeRec) (sr sk0 sk1 : SortRec) : Prop :=
  ((9 ≤ n.op.toNat ∧ n.op.toNat ≤ 12) ∧ sk0.kind.toUInt32.toNat = 0 ∧
      sk1.kind.toUInt32.toNat = 0 ∧ sr.kind.toUInt32.toNat = 0) ∨
  ((n.op.toNat = 13 ∨ n.op.toNat = 14) ∧ c0.sortId.toNat = c1.sortId.toNat ∧
      sr.kind.toUInt32.toNat = 0) ∨
  ((n.op.toNat = 34 ∨ n.op.toNat = 35 ∨ n.op.toNat = 36) ∧ sk0.kind.toUInt32.toNat = 1 ∧
      sk1.kind.toUInt32.toNat = 1 ∧ sr.kind.toUInt32.toNat = 1) ∨
  ((41 ≤ n.op.toNat ∧ n.op.toNat ≤ 44) ∧ sk0.kind.toUInt32.toNat = 1 ∧
      sk1.kind.toUInt32.toNat = 1 ∧ sr.kind.toUInt32.toNat = 0)

private def Inline2PredHi (n c0 c1 : NodeRec) (sr sk0 sk1 : SortRec) : Prop :=
  ((n.op.toNat = 53 ∨ n.op.toNat = 54 ∨ n.op.toNat = 55) ∧ sk0.kind.toUInt32.toNat = 2 ∧
      sk1.kind.toUInt32.toNat = 2 ∧ sr.kind.toUInt32.toNat = 2) ∨
  ((58 ≤ n.op.toNat ∧ n.op.toNat ≤ 61) ∧ sk0.kind.toUInt32.toNat = 2 ∧
      sk1.kind.toUInt32.toNat = 2 ∧ sr.kind.toUInt32.toNat = 0) ∨
  ((n.op.toNat = 73 ∨ n.op.toNat = 74 ∨ n.op.toNat = 75) ∧ sk0.kind.toUInt32.toNat = 3 ∧
      c0.sortId.toNat = c1.sortId.toNat ∧ c0.sortId.toNat = n.sortId.toNat)

private theorem sc_check_node_typed_one_inline2_lo (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {probPtr i sortOff symOff nodeOff poolOff : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (hi : i.toNat < prob.nodes.size)
    (hsort : sortOff.toNat = prob.hdr.layout.sortOff)
    (_hsym : symOff.toNat = prob.hdr.layout.symOff)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (_hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbNodeTyped prob i.toNat) → Q (rc, ()) mem)
    (hAr : ∀ n, prob.nodes[i.toNat]? = some n → n.ar = .inline2)
    (hOp : ∀ n, prob.nodes[i.toNat]? = some n → n.op.toNat ≤ 44) :
    Func.wp Γ sc_check_node_typed_one_body
      (probPtr, i, sortOff, symOff, nodeOff, poolOff, ()) mem Q X := by
  unfold Func.wp sc_check_node_typed_one_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, hna1, hnop, hnar, hnsid⟩ := hv.node_get i.toNat hi
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hi n hn).2.1
  obtain ⟨sr, hsr, hsrk⟩ := hv.sort_get n.sortId.toNat hsidLt
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hsymB := hv.sym_bound
  have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    ftactic =>
      have hnSorts : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
        rw [rd32Bv64_toNat, show (8 : BitVec 64).toNat = 8 from rfl, hv.nSorts_eq]
      have hnSyms : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat, show (12 : BitVec 64).toNat = 12 from rfl, hv.nSyms_eq]
      have hnPool : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat, show (20 : BitVec 64).toNat = 20 from rfl, hv.nPool_eq]
      generalize hns_g : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      rw [hns_g] at hnSorts; clear hns_g
      generalize hny_g : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      rw [hny_g] at hnSyms; clear hny_g
      generalize hnp_g : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      rw [hnp_g] at hnPool; clear hnp_g
      sym =>
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        ftactic =>
          have ha0Eq : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = n.a0.toNat := by
            have ho : (nodeOff + i * 16).toNat =
                prob.hdr.layout.nodeOff + 16 * i.toNat := by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna0]
          have ha1Eq : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = n.a1.toNat := by
            have ho : (nodeOff + i * 16 + 4).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 4 :=
              by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna1]
          have hopEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64).toNat =
              n.op.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 :=
              by bv_omega
            rw [rd32Bv64_and_65535_toNat_v4, ho, ← hnop]
          have harEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat >>> (16 : Nat)).toNat =
              n.ar.toUInt16.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 :=
              by bv_omega
            rw [rd32Bv64_shr16_toNat_v4, ho, ← hnar]
          have hsidEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat =
              n.sortId.toNat := by
            have ho : (nodeOff + i * 16 + 12).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 12 :=
              by bv_omega
            rw [rd32Bv64_toNat, ho, ← hnsid]
          generalize ha0_g : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
          rw [ha0_g] at ha0Eq; clear ha0_g
          generalize ha1_g : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
          rw [ha1_g] at ha1Eq; clear ha1_g
          generalize hw2_g : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat = w2Bv
          rw [hw2_g] at hopEq harEq; clear hw2_g
          generalize hsid_g : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
          rw [hsid_g] at hsidEq; clear hsid_g
          sym =>
            fcall hRd32
            ftactic =>
              have hrkEq : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
                  sr.kind.toUInt32.toNat := by
                have ho : (sortOff + sidBv * 16 + 4).toNat =
                    prob.hdr.layout.sortOff + 16 * n.sortId.toNat + 4 := by bv_omega
                rw [rd32Bv64_toNat, ho, ← hsrk]
              generalize hrk_g : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
              rw [hrk_g] at hrkEq; clear hrk_g
              generalize hop_g : w2Bv &&& 65535#64 = opBv; rw [hop_g] at hopEq; clear hop_g
              generalize har_g : w2Bv >>> (16 : Nat) = arBv; rw [har_g] at harEq; clear har_g
              clear w2Bv hna0 hna1 hnop hnar hnsid hsrk hlen64
              have har2 : n.ar = .inline2 := hAr n hn
              have hArNat : arBv.toNat = 2 := by rw [harEq, har2]; rfl
              sym =>
                fsteps_nogrp
                ftactic => -- G5: `inline2`
                    obtain ⟨ha0lt, ha1lt⟩ := probDagWf_inline2_lt hwf hi hn har2
                    have ha0Lt := Nat.lt_trans ha0lt hi; have ha1Lt := Nat.lt_trans ha1lt hi
                    obtain ⟨c0, hc0, hc0sid⟩ := hv.node_sortId n.a0.toNat ha0Lt
                    obtain ⟨c1, hc1, hc1sid⟩ := hv.node_sortId n.a1.toNat ha1Lt
                    have hc0sLt : c0.sortId.toNat < prob.sorts.size :=
                      (hwf.1.2 n.a0.toNat ha0Lt c0 hc0).2.1
                    have hc1sLt : c1.sortId.toNat < prob.sorts.size :=
                      (hwf.1.2 n.a1.toNat ha1Lt c1 hc1).2.1
                    obtain ⟨sk0, hsk0, hsk0k⟩ := hv.sort_get c0.sortId.toNat hc0sLt
                    obtain ⟨sk1, hsk1, hsk1k⟩ := hv.sort_get c1.sortId.toNat hc1sLt
                    sym =>
                      fcall hRd32
                      fsteps_nogrp
                      fcall hRd32
                      fsteps_nogrp
                      ftactic =>
                        have hcs0Eq : (rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat).toNat =
                            c0.sortId.toNat := by
                          have ho : (nodeOff + a0Bv * 16 + 12).toNat =
                              prob.hdr.layout.nodeOff + 16 * n.a0.toNat + 12 := by bv_omega
                          rw [rd32Bv64_toNat, ho, ← hc0sid]
                        have hcs1Eq : (rd32Bv64 probBytes (nodeOff + a1Bv * 16 + 12).toNat).toNat =
                            c1.sortId.toNat := by
                          have ho : (nodeOff + a1Bv * 16 + 12).toNat =
                              prob.hdr.layout.nodeOff + 16 * n.a1.toNat + 12 := by bv_omega
                          rw [rd32Bv64_toNat, ho, ← hc1sid]
                        generalize hg0 : rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat = cs0Bv
                        generalize hg1 : rd32Bv64 probBytes (nodeOff + a1Bv * 16 + 12).toNat = cs1Bv
                        rw [hg0] at hcs0Eq; rw [hg1] at hcs1Eq; clear hg0 hg1
                        sym =>
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          ftactic =>
                            have hck0Eq : (rd32Bv64 probBytes
                                (sortOff + cs0Bv * 16 + 4).toNat).toNat =
                                sk0.kind.toUInt32.toNat := by
                              have ho : (sortOff + cs0Bv * 16 + 4).toNat =
                                  prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 4 := by bv_omega
                              rw [rd32Bv64_toNat, ho, ← hsk0k]
                            have hck1Eq : (rd32Bv64 probBytes
                                (sortOff + cs1Bv * 16 + 4).toNat).toNat =
                                sk1.kind.toUInt32.toNat := by
                              have ho : (sortOff + cs1Bv * 16 + 4).toNat =
                                  prob.hdr.layout.sortOff + 16 * c1.sortId.toNat + 4 := by bv_omega
                              rw [rd32Bv64_toNat, ho, ← hsk1k]
                            generalize hg0 : rd32Bv64 probBytes
                              (sortOff + cs0Bv * 16 + 4).toNat = ck0Bv
                            generalize hg1 : rd32Bv64 probBytes
                              (sortOff + cs1Bv * 16 + 4).toNat = ck1Bv
                            rw [hg0] at hck0Eq; rw [hg1] at hck1Eq; clear hg0 hg1
                            have hret1 : Inline2PredLo n c0 c1 sr sk0 sk1 → Q (1, ()) mem :=
                              fun h =>
                              hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, sr, hsr, by
                                rw [har2]
                                refine ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1, mk_inline2_typed ?_⟩
                                rcases h with h | h | h | h
                                · exact Or.inl h
                                · exact Or.inr (Or.inl h)
                                · exact Or.inr (Or.inr (Or.inl h))
                                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
                            have hopLo : opBv.toNat ≤ 44 := by have := hOp n hn; omega
                            clear hRd32 hm hv hwf hprob hQ hsort _hsym hnode _hpool hsortB hsymB
                              hnodeB hpoolB hlen60 hn hsr hsidLt hnSorts hnSyms hnPool ha0Eq ha1Eq
                              harEq har2 hi hc0 hc1 hsk0 hsk1 hc0sid hc1sid hsk0k hsk1k ha0lt ha1lt
                              ha0Lt ha1Lt hc0sLt hc1sLt hAr hArNat hOp
                            refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_)
                              (fun J1 hJ1 => ?_)
                            · refine wp_join_grp_mem (fun _ => n.op.toNat = 13 ∨ n.op.toNat = 14)
                                (fun _ hopE => ?_) (fun Je hJe => ?_)
                              · refine wp_ret_bool_grp fun _ _ => ?_
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact hret1 (Or.inr (Or.inl
                                      ⟨hopE, by bv_omega, by bv_omega⟩))
                                  · tactic => exact hret0
                                  · tactic => exact hret0
                              · sym =>
                                  fsteps_nogrp
                                  · tactic => exact Or.inl (by bv_omega)
                                  · tactic => exact Or.inr (by bv_omega)
                                  · ftactic =>
                                      refine wp_join_grp_mem
                                        (fun _ => n.op.toNat = 34 ∨ n.op.toNat = 35 ∨
                                          n.op.toNat = 36)
                                        (fun _ hopI => ?_) (fun Ji hJi => ?_)
                                      · refine wp_ret_bool_grp fun _ _ => ?_
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => exact hret1 (Or.inr (Or.inr (Or.inl
                                              ⟨hopI, by bv_omega, by bv_omega, by bv_omega⟩)))
                                          · tactic => exact hret0
                                          · tactic => exact hret0
                                          · tactic => exact hret0
                                      · sym =>
                                          fsteps_nogrp
                                          · tactic => exact Or.inl (by bv_omega)
                                          · tactic => exact Or.inr (Or.inl (by bv_omega))
                                          · tactic => exact Or.inr (Or.inr (by bv_omega))
                                          · ftactic =>
                                              refine wp_join_grp_mem (fun _ => True)
                                                (fun _ _ => ?_) (fun J2 hJ2 => ?_)
                                              · refine wp_join_grp_mem (fun _ => False)
                                                  (fun _ h => h.elim) (fun Jr _ => ?_)
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine wp_join_grp_mem (fun _ => True)
                                                      (fun _ _ => ?_) (fun J3 hJ3 => ?_)
                                                    · refine wp_join_grp_mem (fun _ => False)
                                                        (fun _ h => h.elim) (fun Jv _ => ?_)
                                                      sym =>
                                                        fsteps_nogrp
                                                        tactic => exact hret0
                                                    · sym =>
                                                        fsteps_nogrp
                                                        all_goals tactic => exact trivial
                                              · sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      refine wp_ret_bool_grp fun _ _ => ?_
                                                      sym =>
                                                        fsteps_nogrp
                                                        · tactic => exact hret1 (Or.inr (Or.inr
                                                            (Or.inr ⟨⟨by bv_omega, by bv_omega⟩,
                                                              by bv_omega, by bv_omega,
                                                              by bv_omega⟩)))
                                                        · tactic => exact hret0
                                                        · tactic => exact hret0
                                                        · tactic => exact hret0
                                                  · tactic => exact trivial
                            · sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_ret_bool_grp fun _ _ => ?_
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => exact hret1 (Or.inl ⟨⟨by bv_omega, by bv_omega⟩,
                                          by bv_omega, by bv_omega, by bv_omega⟩)
                                      · tactic => exact hret0
                                      · tactic => exact hret0
                                      · tactic => exact hret0
                                · tactic => exact trivial
                                · tactic => exact trivial

private theorem sc_check_node_typed_one_inline2_hi (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {probPtr i sortOff symOff nodeOff poolOff : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (hi : i.toNat < prob.nodes.size)
    (hsort : sortOff.toNat = prob.hdr.layout.sortOff)
    (_hsym : symOff.toNat = prob.hdr.layout.symOff)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (_hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbNodeTyped prob i.toNat) → Q (rc, ()) mem)
    (hAr : ∀ n, prob.nodes[i.toNat]? = some n → n.ar = .inline2)
    (hOp : ∀ n, prob.nodes[i.toNat]? = some n → 44 < n.op.toNat) :
    Func.wp Γ sc_check_node_typed_one_body
      (probPtr, i, sortOff, symOff, nodeOff, poolOff, ()) mem Q X := by
  unfold Func.wp sc_check_node_typed_one_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, hna1, hnop, hnar, hnsid⟩ := hv.node_get i.toNat hi
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hi n hn).2.1
  obtain ⟨sr, hsr, hsrk⟩ := hv.sort_get n.sortId.toNat hsidLt
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hsymB := hv.sym_bound
  have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    ftactic =>
      have hnSorts : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
        rw [rd32Bv64_toNat, show (8 : BitVec 64).toNat = 8 from rfl, hv.nSorts_eq]
      have hnSyms : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat, show (12 : BitVec 64).toNat = 12 from rfl, hv.nSyms_eq]
      have hnPool : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat, show (20 : BitVec 64).toNat = 20 from rfl, hv.nPool_eq]
      generalize hns_g : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      rw [hns_g] at hnSorts; clear hns_g
      generalize hny_g : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      rw [hny_g] at hnSyms; clear hny_g
      generalize hnp_g : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      rw [hnp_g] at hnPool; clear hnp_g
      sym =>
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        ftactic =>
          have ha0Eq : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = n.a0.toNat := by
            have ho : (nodeOff + i * 16).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat := by
              bv_omega
            rw [rd32Bv64_toNat, ho, ← hna0]
          have ha1Eq : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = n.a1.toNat := by
            have ho : (nodeOff + i * 16 + 4).toNat =
                prob.hdr.layout.nodeOff + 16 * i.toNat + 4 := by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna1]
          have hopEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64).toNat =
              n.op.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat =
                prob.hdr.layout.nodeOff + 16 * i.toNat + 8 := by bv_omega
            rw [rd32Bv64_and_65535_toNat_v4, ho, ← hnop]
          have harEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat >>> (16 : Nat)).toNat =
              n.ar.toUInt16.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat =
                prob.hdr.layout.nodeOff + 16 * i.toNat + 8 := by bv_omega
            rw [rd32Bv64_shr16_toNat_v4, ho, ← hnar]
          have hsidEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat =
              n.sortId.toNat := by
            have ho : (nodeOff + i * 16 + 12).toNat =
                prob.hdr.layout.nodeOff + 16 * i.toNat + 12 := by bv_omega
            rw [rd32Bv64_toNat, ho, ← hnsid]
          generalize ha0_g : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
          rw [ha0_g] at ha0Eq; clear ha0_g
          generalize ha1_g : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
          rw [ha1_g] at ha1Eq; clear ha1_g
          generalize hw2_g : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat = w2Bv
          rw [hw2_g] at hopEq harEq; clear hw2_g
          generalize hsid_g : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
          rw [hsid_g] at hsidEq; clear hsid_g
          sym =>
            fcall hRd32
            ftactic =>
              have hrkEq : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
                  sr.kind.toUInt32.toNat := by
                have ho : (sortOff + sidBv * 16 + 4).toNat =
                    prob.hdr.layout.sortOff + 16 * n.sortId.toNat + 4 := by bv_omega
                rw [rd32Bv64_toNat, ho, ← hsrk]
              generalize hrk_g : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
              rw [hrk_g] at hrkEq; clear hrk_g
              generalize hop_g : w2Bv &&& 65535#64 = opBv; rw [hop_g] at hopEq; clear hop_g
              generalize har_g : w2Bv >>> (16 : Nat) = arBv; rw [har_g] at harEq; clear har_g
              clear w2Bv hna0 hna1 hnop hnar hnsid hsrk hlen64
              have har2 : n.ar = .inline2 := hAr n hn
              have hArNat : arBv.toNat = 2 := by rw [harEq, har2]; rfl
              sym =>
                fsteps_nogrp
                ftactic =>
                  obtain ⟨ha0lt, ha1lt⟩ := probDagWf_inline2_lt hwf hi hn har2
                  have ha0Lt := Nat.lt_trans ha0lt hi; have ha1Lt := Nat.lt_trans ha1lt hi
                  obtain ⟨c0, hc0, hc0sid⟩ := hv.node_sortId n.a0.toNat ha0Lt
                  obtain ⟨c1, hc1, hc1sid⟩ := hv.node_sortId n.a1.toNat ha1Lt
                  have hc0sLt : c0.sortId.toNat < prob.sorts.size :=
                    (hwf.1.2 n.a0.toNat ha0Lt c0 hc0).2.1
                  have hc1sLt : c1.sortId.toNat < prob.sorts.size :=
                    (hwf.1.2 n.a1.toNat ha1Lt c1 hc1).2.1
                  obtain ⟨sk0, hsk0, hsk0k⟩ := hv.sort_get c0.sortId.toNat hc0sLt
                  obtain ⟨sk1, hsk1, hsk1k⟩ := hv.sort_get c1.sortId.toNat hc1sLt
                  sym =>
                    fcall hRd32
                    fsteps_nogrp
                    fcall hRd32
                    fsteps_nogrp
                    ftactic =>
                      have hcs0Eq : (rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat).toNat =
                          c0.sortId.toNat := by
                        have ho : (nodeOff + a0Bv * 16 + 12).toNat =
                            prob.hdr.layout.nodeOff + 16 * n.a0.toNat + 12 := by bv_omega
                        rw [rd32Bv64_toNat, ho, ← hc0sid]
                      have hcs1Eq : (rd32Bv64 probBytes (nodeOff + a1Bv * 16 + 12).toNat).toNat =
                          c1.sortId.toNat := by
                        have ho : (nodeOff + a1Bv * 16 + 12).toNat =
                            prob.hdr.layout.nodeOff + 16 * n.a1.toNat + 12 := by bv_omega
                        rw [rd32Bv64_toNat, ho, ← hc1sid]
                      generalize hg0 : rd32Bv64 probBytes (nodeOff + a0Bv * 16 + 12).toNat = cs0Bv
                      generalize hg1 : rd32Bv64 probBytes (nodeOff + a1Bv * 16 + 12).toNat = cs1Bv
                      rw [hg0] at hcs0Eq; rw [hg1] at hcs1Eq; clear hg0 hg1
                      sym =>
                        fcall hRd32
                        fsteps_nogrp
                        fcall hRd32
                        ftactic =>
                          have hck0Eq : (rd32Bv64 probBytes
                              (sortOff + cs0Bv * 16 + 4).toNat).toNat =
                              sk0.kind.toUInt32.toNat := by
                            have ho : (sortOff + cs0Bv * 16 + 4).toNat =
                                prob.hdr.layout.sortOff + 16 * c0.sortId.toNat + 4 := by bv_omega
                            rw [rd32Bv64_toNat, ho, ← hsk0k]
                          have hck1Eq : (rd32Bv64 probBytes
                              (sortOff + cs1Bv * 16 + 4).toNat).toNat =
                              sk1.kind.toUInt32.toNat := by
                            have ho : (sortOff + cs1Bv * 16 + 4).toNat =
                                prob.hdr.layout.sortOff + 16 * c1.sortId.toNat + 4 := by bv_omega
                            rw [rd32Bv64_toNat, ho, ← hsk1k]
                          generalize hg0 : rd32Bv64 probBytes
                            (sortOff + cs0Bv * 16 + 4).toNat = ck0Bv
                          generalize hg1 : rd32Bv64 probBytes
                            (sortOff + cs1Bv * 16 + 4).toNat = ck1Bv
                          rw [hg0] at hck0Eq; rw [hg1] at hck1Eq; clear hg0 hg1
                          have hret1 : Inline2PredHi n c0 c1 sr sk0 sk1 → Q (1, ()) mem := fun h =>
                            hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, sr, hsr, by
                              rw [har2]
                              exact ⟨c0, c1, hc0, hc1, sk0, sk1, hsk0, hsk1,
                                mk_inline2_typed (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩⟩
                          have hopHi : 44 < opBv.toNat := by have := hOp n hn; omega
                          clear hRd32 hm hv hwf hprob hQ hsort _hsym hnode _hpool hsortB hsymB
                            hnodeB hpoolB hlen60 hn hsr hsidLt hnSorts hnSyms hnPool ha0Eq ha1Eq
                            harEq har2 hi hc0 hc1 hsk0 hsk1 hc0sid hc1sid hsk0k hsk1k ha0lt ha1lt
                            ha0Lt ha1Lt hc0sLt hc1sLt hAr hArNat hOp
                          refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun J1 hJ1 => ?_)
                          · refine wp_join_grp_mem (fun _ => False) (fun _ h => h.elim)
                              (fun Je _ => ?_)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_grp_mem (fun _ => False) (fun _ h => h.elim)
                                  (fun Ji _ => ?_)
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_)
                                      (fun J2 hJ2 => ?_)
                                    · refine wp_join_grp_mem
                                        (fun _ => n.op.toNat = 53 ∨ n.op.toNat = 54 ∨
                                          n.op.toNat = 55)
                                        (fun _ hopR => ?_) (fun Jr hJr => ?_)
                                      · refine wp_ret_bool_grp fun _ _ => ?_
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => exact hret1 (Or.inl ⟨hopR, by bv_omega,
                                              by bv_omega, by bv_omega⟩)
                                          · tactic => exact hret0
                                          · tactic => exact hret0
                                          · tactic => exact hret0
                                      · sym =>
                                          fsteps_nogrp
                                          · tactic => exact Or.inl (by bv_omega)
                                          · tactic => exact Or.inr (Or.inl (by bv_omega))
                                          · tactic => exact Or.inr (Or.inr (by bv_omega))
                                          · ftactic =>
                                              refine wp_join_grp_mem (fun _ => True)
                                                (fun _ _ => ?_) (fun J3 hJ3 => ?_)
                                              · refine wp_join_grp_mem
                                                  (fun _ => n.op.toNat = 73 ∨ n.op.toNat = 74 ∨
                                                    n.op.toNat = 75)
                                                  (fun _ hopBv => ?_) (fun Jv hJv => ?_)
                                                · refine wp_ret_bool_grp fun _ _ => ?_
                                                  sym =>
                                                    fsteps_nogrp
                                                    · tactic => exact hret1 (Or.inr (Or.inr
                                                        ⟨hopBv, by bv_omega, by bv_omega,
                                                         by bv_omega⟩))
                                                    · tactic => exact hret0
                                                    · tactic => exact hret0
                                                    · tactic => exact hret0
                                                · sym =>
                                                    fsteps_nogrp
                                                    · tactic => exact Or.inl (by bv_omega)
                                                    · tactic => exact Or.inr (Or.inl (by bv_omega))
                                                    · tactic => exact Or.inr (Or.inr (by bv_omega))
                                                    · tactic => exact hret0
                                              · sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      refine wp_ret_bool_grp fun _ _ => ?_
                                                      sym =>
                                                        fsteps_nogrp
                                                        · tactic => exact hret1 (Or.inr (Or.inl
                                                            ⟨⟨by bv_omega, by bv_omega⟩,
                                                             by bv_omega, by bv_omega,
                                                             by bv_omega⟩))
                                                        · tactic => exact hret0
                                                        · tactic => exact hret0
                                                        · tactic => exact hret0
                                                  · tactic => exact trivial
                                                  · tactic => exact trivial
                                    · sym =>
                                        fsteps_nogrp
                                        all_goals tactic => exact trivial
                          · sym =>
                              fsteps_nogrp
                              all_goals tactic => exact trivial

private theorem sc_check_node_typed_one_pooled (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {probPtr i sortOff symOff nodeOff poolOff : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (hi : i.toNat < prob.nodes.size)
    (hsort : sortOff.toNat = prob.hdr.layout.sortOff)
    (hsym : symOff.toNat = prob.hdr.layout.symOff)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbNodeTyped prob i.toNat) → Q (rc, ()) mem)
    (hAr : ∀ n, prob.nodes[i.toNat]? = some n → n.ar = .pooled) :
    Func.wp Γ sc_check_node_typed_one_body
      (probPtr, i, sortOff, symOff, nodeOff, poolOff, ()) mem Q X := by
  unfold Func.wp sc_check_node_typed_one_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, hna1, hnop, hnar, hnsid⟩ := hv.node_get i.toNat hi
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hi n hn).2.1
  obtain ⟨sr, hsr, hsrk⟩ := hv.sort_get n.sortId.toNat hsidLt
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hsymB := hv.sym_bound
  have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    ftactic =>
      have hnSorts : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
        rw [rd32Bv64_toNat, show (8 : BitVec 64).toNat = 8 from rfl, hv.nSorts_eq]
      have hnSyms : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat, show (12 : BitVec 64).toNat = 12 from rfl, hv.nSyms_eq]
      have hnPool : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat, show (20 : BitVec 64).toNat = 20 from rfl, hv.nPool_eq]
      generalize hns_g : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      rw [hns_g] at hnSorts; clear hns_g
      generalize hny_g : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      rw [hny_g] at hnSyms; clear hny_g
      generalize hnp_g : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      rw [hnp_g] at hnPool; clear hnp_g
      sym =>
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        ftactic =>
          have ha0Eq : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = n.a0.toNat := by
            have ho : (nodeOff + i * 16).toNat =
                prob.hdr.layout.nodeOff + 16 * i.toNat := by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna0]
          have ha1Eq : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = n.a1.toNat := by
            have ho : (nodeOff + i * 16 + 4).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 4 :=
              by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna1]
          have hopEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64).toNat =
              n.op.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 :=
              by bv_omega
            rw [rd32Bv64_and_65535_toNat_v4, ho, ← hnop]
          have harEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat >>> (16 : Nat)).toNat =
              n.ar.toUInt16.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 :=
              by bv_omega
            rw [rd32Bv64_shr16_toNat_v4, ho, ← hnar]
          have hsidEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat =
              n.sortId.toNat := by
            have ho : (nodeOff + i * 16 + 12).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 12 :=
              by bv_omega
            rw [rd32Bv64_toNat, ho, ← hnsid]
          generalize ha0_g : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
          rw [ha0_g] at ha0Eq; clear ha0_g
          generalize ha1_g : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
          rw [ha1_g] at ha1Eq; clear ha1_g
          generalize hw2_g : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat = w2Bv
          rw [hw2_g] at hopEq harEq; clear hw2_g
          generalize hsid_g : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
          rw [hsid_g] at hsidEq; clear hsid_g
          sym =>
            fcall hRd32
            ftactic =>
              have hrkEq : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
                  sr.kind.toUInt32.toNat := by
                have ho : (sortOff + sidBv * 16 + 4).toNat =
                    prob.hdr.layout.sortOff + 16 * n.sortId.toNat + 4 := by bv_omega
                rw [rd32Bv64_toNat, ho, ← hsrk]
              generalize hrk_g : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
              rw [hrk_g] at hrkEq; clear hrk_g
              generalize hop_g : w2Bv &&& 65535#64 = opBv; rw [hop_g] at hopEq; clear hop_g
              generalize har_g : w2Bv >>> (16 : Nat) = arBv; rw [har_g] at harEq; clear har_g
              clear w2Bv hna0 hna1 hnop hnar hnsid hsrk hlen64
              have har3 : n.ar = .pooled := hAr n hn
              have hArNat : arBv.toNat = 3 := by rw [harEq, har3]; rfl
              sym =>
                fsteps_nogrp
                · tactic => exact hret0
                · tactic => exact hret0
                · ftactic => -- G8: `pooled`
                    have hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size := by
                      rw [← ha0Eq, ← ha1Eq]
                      exact pool_sum_le_v4 hnPool (by omega) (by assumption) (by assumption)
                    refine wp_join_group (fun _ m1 => m1 = mem ∧
                      (n.op = NodeOp.forallOp.toUInt16 ∨ n.op = NodeOp.existsOp.toUInt16))
                      (fun _ _ m1 ⟨hm1, hopQ⟩ => ?_) (fun Jq hJq => ?_)
                    · subst m1
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · ftactic =>
                            have ha1Pos : 0 < n.a1.toNat := by bv_omega
                            have hrb : sr.kind = .bool := (sortKind_of_toNat (by bv_omega)).1 rfl
                            exact wp_typed_quant_loop hRd32 hm hv hsym hpool hnSorts hnSyms hpb
                              ha0Eq (nvBv := a1Bv - 1#64) (by bv_omega) hret0 fun hall =>
                                hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, sr, hsr, by
                                  rw [har3]; exact ⟨hpb, Or.inl ⟨hopQ, ha1Pos, hrb, hall⟩⟩⟩
                    · sym =>
                        fsteps_nogrp
                        · tactic =>
                            exact ⟨rfl, Or.inl (u16_eq_of_toNat
                              (by simp [NodeOp.toUInt16]; bv_omega))⟩
                        · tactic =>
                            exact ⟨rfl, Or.inr (u16_eq_of_toNat
                              (by simp [NodeOp.toUInt16]; bv_omega))⟩
                        · tactic => exact hret0
                        · ftactic => -- `ITE`
                            have hopIte : n.op = NodeOp.ite.toUInt16 :=
                              u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
                            have hnoq : n.op ≠ NodeOp.forallOp.toUInt16 ∧
                                n.op ≠ NodeOp.existsOp.toUInt16 := by rw [hopIte]; decide
                            have ha13 : n.a1.toNat = 3 := by bv_omega
                            have hp0 := hv.pool_get n.a0.toNat (by omega)
                            have hp1 := hv.pool_get (n.a0.toNat + 1) (by omega)
                            have hp2 := hv.pool_get (n.a0.toNat + 2) (by omega)
                            have hc0lt := Nat.lt_trans (probDagWf_pooled_child_lt hwf hi hn har3
                              hpb hnoq (k := 0) (by omega) (by simpa using hp0)) hi
                            have hc1lt := Nat.lt_trans (probDagWf_pooled_child_lt hwf hi hn har3
                              hpb hnoq (k := 1) (by omega) hp1) hi
                            have hc2lt := Nat.lt_trans (probDagWf_pooled_child_lt hwf hi hn har3
                              hpb hnoq (k := 2) (by omega) hp2) hi
                            obtain ⟨c0, hc0, _, _, _, _, hc0sid⟩ := hv.node_get _ hc0lt
                            obtain ⟨c1, hc1, _, _, _, _, hc1sid⟩ := hv.node_get _ hc1lt
                            obtain ⟨c2, hc2, _, _, _, _, hc2sid⟩ := hv.node_get _ hc2lt
                            have hc0sLt : c0.sortId.toNat < prob.sorts.size :=
                              (hwf.1.2 _ hc0lt c0 hc0).2.1
                            obtain ⟨sk0, hsk0, hsk0k⟩ := hv.sort_get c0.sortId.toNat hc0sLt
                            sym =>
                              fcall hRd32
                              fsteps_nogrp
                              fcall hRd32
                              fsteps_nogrp
                              fcall hRd32
                              fsteps_nogrp
                              ftactic =>
                                let po := prob.hdr.layout.poolOff
                                have hvc0 : (rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat).toNat =
                                    (rd32Bs probBytes (po + 4 * n.a0.toNat)).toNat := by
                                  have ho : (poolOff + a0Bv * 4).toNat =
                                      po + 4 * n.a0.toNat := by bv_omega
                                  rw [rd32Bv64_toNat, ho]
                                have hvc1 : (rd32Bv64 probBytes
                                    (poolOff + (a0Bv + 1) * 4).toNat).toNat =
                                    (rd32Bs probBytes (po + 4 * (n.a0.toNat + 1))).toNat := by
                                  have ho : (poolOff + (a0Bv + 1) * 4).toNat =
                                      po + 4 * (n.a0.toNat + 1) := by bv_omega
                                  rw [rd32Bv64_toNat, ho]
                                have hvc2 : (rd32Bv64 probBytes
                                    (poolOff + (a0Bv + 2) * 4).toNat).toNat =
                                    (rd32Bs probBytes (po + 4 * (n.a0.toNat + 2))).toNat := by
                                  have ho : (poolOff + (a0Bv + 2) * 4).toNat =
                                      po + 4 * (n.a0.toNat + 2) := by bv_omega
                                  rw [rd32Bv64_toNat, ho]
                                generalize hg0 :
                                  rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat = c0Bv
                                generalize hg1 :
                                  rd32Bv64 probBytes (poolOff + (a0Bv + 1) * 4).toNat = c1Bv
                                generalize hg2 :
                                  rd32Bv64 probBytes (poolOff + (a0Bv + 2) * 4).toNat = c2Bv
                                rw [hg0] at hvc0; rw [hg1] at hvc1; rw [hg2] at hvc2
                                clear hg0 hg1 hg2
                                sym =>
                                  fcall hRd32
                                  fsteps_nogrp
                                  fcall hRd32
                                  fsteps_nogrp
                                  fcall hRd32
                                  fsteps_nogrp
                                  ftactic =>
                                    let no := prob.hdr.layout.nodeOff
                                    have hcs0 : (rd32Bv64 probBytes
                                        (nodeOff + c0Bv * 16 + 12).toNat).toNat =
                                        c0.sortId.toNat := by
                                      have ho : (nodeOff + c0Bv * 16 + 12).toNat =
                                          no + 16 * (rd32Bs probBytes
                                            (po + 4 * n.a0.toNat)).toNat + 12 := by
                                        dsimp only [po, no] at hvc0 ⊢; bv_omega
                                      rw [rd32Bv64_toNat, ho, ← hc0sid]
                                    have hcs1 : (rd32Bv64 probBytes
                                        (nodeOff + c1Bv * 16 + 12).toNat).toNat =
                                        c1.sortId.toNat := by
                                      have ho : (nodeOff + c1Bv * 16 + 12).toNat =
                                          no + 16 * (rd32Bs probBytes
                                            (po + 4 * (n.a0.toNat + 1))).toNat + 12 := by
                                        dsimp only [po, no] at hvc1 ⊢; bv_omega
                                      rw [rd32Bv64_toNat, ho, ← hc1sid]
                                    have hcs2 : (rd32Bv64 probBytes
                                        (nodeOff + c2Bv * 16 + 12).toNat).toNat =
                                        c2.sortId.toNat := by
                                      have ho : (nodeOff + c2Bv * 16 + 12).toNat =
                                          no + 16 * (rd32Bs probBytes
                                            (po + 4 * (n.a0.toNat + 2))).toNat + 12 := by
                                        dsimp only [po, no] at hvc2 ⊢; bv_omega
                                      rw [rd32Bv64_toNat, ho, ← hc2sid]
                                    generalize hg0 :
                                      rd32Bv64 probBytes (nodeOff + c0Bv * 16 + 12).toNat = cs0Bv
                                    generalize hg1 :
                                      rd32Bv64 probBytes (nodeOff + c1Bv * 16 + 12).toNat = cs1Bv
                                    generalize hg2 :
                                      rd32Bv64 probBytes (nodeOff + c2Bv * 16 + 12).toNat = cs2Bv
                                    rw [hg0] at hcs0; rw [hg1] at hcs1; rw [hg2] at hcs2
                                    clear hg0 hg1 hg2
                                    sym =>
                                      fcall hRd32
                                      ftactic =>
                                        have hck0 : (rd32Bv64 probBytes
                                            (sortOff + cs0Bv * 16 + 4).toNat).toNat =
                                            sk0.kind.toUInt32.toNat := by
                                          have ho : (sortOff + cs0Bv * 16 + 4).toNat =
                                              prob.hdr.layout.sortOff +
                                                16 * c0.sortId.toNat + 4 := by bv_omega
                                          rw [rd32Bv64_toNat, ho, ← hsk0k]
                                        generalize hg0 :
                                          rd32Bv64 probBytes (sortOff + cs0Bv * 16 + 4).toNat =
                                            ck0Bv
                                        rw [hg0] at hck0; clear hg0
                                        have hret1 : (sk0.kind.toUInt32.toNat = 0 ∧
                                            c1.sortId.toNat = n.sortId.toNat ∧
                                            c2.sortId.toNat = n.sortId.toNat) →
                                            Q (1, ()) mem := fun ⟨hk, s1, s2⟩ =>
                                          hQ 1#64 (Or.inr rfl) fun _ => ⟨n, hn, sr, hsr, by
                                            rw [har3]
                                            exact ⟨hpb, Or.inr (Or.inl ⟨hopIte, ha13, _, _, _,
                                              hp0, hp1, hp2, c0, c1, c2, hc0, hc1, hc2, sk0, hsk0,
                                              (sortKind_of_toNat hk).1 rfl,
                                              u32_eq_of_toNat s1, u32_eq_of_toNat s2⟩)⟩⟩
                                        clear hRd32 hm hv hwf hprob hQ hsort hsym hnode hpool
                                          hsortB hsymB hnodeB hpoolB hlen60 hn hsr hsidLt hnSorts
                                          hnSyms hnPool ha0Eq ha1Eq harEq har3 hi hAr hArNat hpb
                                          hopIte hnoq ha13 hp0 hp1 hp2 hc0lt hc1lt hc2lt hc0 hc1
                                          hc2 hc0sid hc1sid hc2sid hc0sLt hsk0 hsk0k hvc0 hvc1
                                          hvc2 hcs0 hJq Jq po no
                                        sym =>
                                          fsteps
                                          all_goals tactic =>
                                            first
                                            | exact hret0
                                            | exact hret1 ⟨by bv_omega, by bv_omega, by bv_omega⟩
                        · ftactic => -- `AND/OR/XOR` or `INT_ADD/REAL_ADD`
                            have hnoq : n.op ≠ NodeOp.forallOp.toUInt16 ∧
                                n.op ≠ NodeOp.existsOp.toUInt16 := by
                              constructor <;> intro h <;>
                                (have := congrArg UInt16.toNat h
                                 simp [NodeOp.toUInt16] at this; bv_omega)
                            refine wp_join_group (fun _ m1 => m1 = mem ∧
                              (n.op = NodeOp.and.toUInt16 ∨ n.op = NodeOp.or.toUInt16 ∨
                               n.op = NodeOp.xor.toUInt16))
                              (fun _ _ m1 ⟨hm1, hopB⟩ => ?_) (fun Jb hJb => ?_)
                            · subst m1
                              sym =>
                                fsteps_nogrp
                                · tactic => exact hret0
                                · ftactic =>
                                    have hrb : sr.kind = .bool :=
                                      (sortKind_of_toNat (by bv_omega)).1 rfl
                                    exact wp_typed_pool_kind_loop hRd32 hm hv hwf hi hn har3 hpb
                                      hnoq hsort hnode hpool ha0Eq ha1Eq (wantBv := 0#64)
                                      (wantKind := .bool) (fun _ h => (sortKind_of_toNat h).1 rfl)
                                      hret0 fun hall => hQ 1#64 (Or.inr rfl) fun _ =>
                                        ⟨n, hn, sr, hsr, by
                                          rw [har3]
                                          exact ⟨hpb, Or.inr (Or.inr (Or.inl ⟨hopB, hrb, hall⟩))⟩⟩
                            · sym =>
                                fsteps_nogrp
                                · tactic =>
                                    exact ⟨rfl, Or.inl (u16_eq_of_toNat
                                      (by simp [NodeOp.toUInt16]; bv_omega))⟩
                                · tactic =>
                                    exact ⟨rfl, Or.inr (Or.inl (u16_eq_of_toNat
                                      (by simp [NodeOp.toUInt16]; bv_omega)))⟩
                                · tactic =>
                                    exact ⟨rfl, Or.inr (Or.inr (u16_eq_of_toNat
                                      (by simp [NodeOp.toUInt16]; bv_omega)))⟩
                                · ftactic =>
                                    refine wp_join_group (fun _ m1 => m1 = mem ∧
                                      (n.op = NodeOp.intAdd.toUInt16 ∨
                                       n.op = NodeOp.realAdd.toUInt16))
                                      (fun _ _ m1 ⟨hm1, hopA⟩ => ?_) (fun Ja hJa => ?_)
                                    · subst m1
                                      refine wp_join_group (fun (wBv, ()) m2 => m2 = mem ∧
                                        ((n.op = NodeOp.intAdd.toUInt16 ∧ wBv = 1#64) ∨
                                         (n.op = NodeOp.realAdd.toUInt16 ∧ wBv = 2#64)))
                                        (fun _ (wBv, ()) m2 ⟨hm2, hw⟩ => ?_) (fun Jw hJw => ?_)
                                      · subst m2
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => exact hret0
                                          · ftactic =>
                                              rcases hw with ⟨ho, rfl⟩ | ⟨ho, rfl⟩
                                              · have hri : sr.kind = .int :=
                                                  (sortKind_of_toNat (by bv_omega)).2.1 rfl
                                                exact wp_typed_pool_kind_loop hRd32 hm hv hwf hi
                                                  hn har3 hpb hnoq hsort hnode hpool ha0Eq ha1Eq
                                                  (wantBv := 1#64) (wantKind := .int)
                                                  (fun _ h => (sortKind_of_toNat h).2.1 rfl) hret0
                                                  fun hall => hQ 1#64 (Or.inr rfl) fun _ =>
                                                    ⟨n, hn, sr, hsr, by
                                                      rw [har3]
                                                      exact ⟨hpb, Or.inr (Or.inr (Or.inr (Or.inl
                                                        ⟨ho, hri, hall⟩)))⟩⟩
                                              · have hrr : sr.kind = .real :=
                                                  (sortKind_of_toNat (by bv_omega)).2.2.1 rfl
                                                exact wp_typed_pool_kind_loop hRd32 hm hv hwf hi
                                                  hn har3 hpb hnoq hsort hnode hpool ha0Eq ha1Eq
                                                  (wantBv := 2#64) (wantKind := .real)
                                                  (fun _ h => (sortKind_of_toNat h).2.2.1 rfl)
                                                  hret0 fun hall => hQ 1#64 (Or.inr rfl) fun _ =>
                                                    ⟨n, hn, sr, hsr, by
                                                      rw [har3]
                                                      exact ⟨hpb, Or.inr (Or.inr (Or.inr (Or.inr
                                                        ⟨ho, hrr, hall⟩)))⟩⟩
                                      · sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              exact ⟨rfl, Or.inl ⟨u16_eq_of_toNat
                                                (by simp [NodeOp.toUInt16]; bv_omega), rfl⟩⟩
                                          · tactic =>
                                              rcases hopA with hI | hR
                                              · exfalso
                                                have := congrArg UInt16.toNat hI
                                                simp [NodeOp.toUInt16] at this; bv_omega
                                              · exact ⟨rfl, Or.inr ⟨hR, rfl⟩⟩
                                    · sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            exact ⟨rfl, Or.inl (u16_eq_of_toNat
                                              (by simp [NodeOp.toUInt16]; bv_omega))⟩
                                        · tactic =>
                                            exact ⟨rfl, Or.inr (u16_eq_of_toNat
                                              (by simp [NodeOp.toUInt16]; bv_omega))⟩
                                        · tactic => exact hret0

private theorem sc_check_node_typed_one_symapp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {probPtr i sortOff symOff nodeOff poolOff : BitVec 64} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost} {prob : SundanceProb} {probBytes : List UInt8}
    {R : Mem 64 → Prop}
    (hm : (bytes probPtr probBytes ⋆ R) mem)
    (hprob : decodeProbBytes? probBytes = some prob)
    (hwf : ProbDagWf prob) (hi : i.toNat < prob.nodes.size)
    (hsort : sortOff.toNat = prob.hdr.layout.sortOff)
    (hsym : symOff.toNat = prob.hdr.layout.symOff)
    (hnode : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hpool : poolOff.toNat = prob.hdr.layout.poolOff)
    (hQ : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbNodeTyped prob i.toNat) → Q (rc, ()) mem)
    (hAr : ∀ n, prob.nodes[i.toNat]? = some n → n.ar = .symApp) :
    Func.wp Γ sc_check_node_typed_one_body
      (probPtr, i, sortOff, symOff, nodeOff, poolOff, ()) mem Q X := by
  unfold Func.wp sc_check_node_typed_one_body
  have hv := ProbWireView.of_decode hprob
  obtain ⟨n, hn, hna0, hna1, hnop, hnar, hnsid⟩ := hv.node_get i.toNat hi
  have hsidLt : n.sortId.toNat < prob.sorts.size := (hwf.1.2 i.toNat hi n hn).2.1
  obtain ⟨sr, hsr, hsrk⟩ := hv.sort_get n.sortId.toNat hsidLt
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64
  have hsortB := hv.sort_bound; have hsymB := hv.sym_bound
  have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    ftactic =>
      have hnSorts : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
        rw [rd32Bv64_toNat, show (8 : BitVec 64).toNat = 8 from rfl, hv.nSorts_eq]
      have hnSyms : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat, show (12 : BitVec 64).toNat = 12 from rfl, hv.nSyms_eq]
      have hnPool : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat, show (20 : BitVec 64).toNat = 20 from rfl, hv.nPool_eq]
      generalize hns_g : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      rw [hns_g] at hnSorts; clear hns_g
      generalize hny_g : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      rw [hny_g] at hnSyms; clear hny_g
      generalize hnp_g : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      rw [hnp_g] at hnPool; clear hnp_g
      sym =>
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        fcall hRd32
        fsteps_nogrp
        ftactic =>
          have ha0Eq : (rd32Bv64 probBytes (nodeOff + i * 16).toNat).toNat = n.a0.toNat := by
            have ho : (nodeOff + i * 16).toNat =
                prob.hdr.layout.nodeOff + 16 * i.toNat := by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna0]
          have ha1Eq : (rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat).toNat = n.a1.toNat := by
            have ho : (nodeOff + i * 16 + 4).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 4 :=
              by bv_omega
            rw [rd32Bv64_toNat, ho, ← hna1]
          have hopEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat &&& 65535#64).toNat =
              n.op.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 :=
              by bv_omega
            rw [rd32Bv64_and_65535_toNat_v4, ho, ← hnop]
          have harEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat >>> (16 : Nat)).toNat =
              n.ar.toUInt16.toNat := by
            have ho : (nodeOff + i * 16 + 8).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 8 :=
              by bv_omega
            rw [rd32Bv64_shr16_toNat_v4, ho, ← hnar]
          have hsidEq : (rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat).toNat =
              n.sortId.toNat := by
            have ho : (nodeOff + i * 16 + 12).toNat = prob.hdr.layout.nodeOff + 16 * i.toNat + 12 :=
              by bv_omega
            rw [rd32Bv64_toNat, ho, ← hnsid]
          generalize ha0_g : rd32Bv64 probBytes (nodeOff + i * 16).toNat = a0Bv
          rw [ha0_g] at ha0Eq; clear ha0_g
          generalize ha1_g : rd32Bv64 probBytes (nodeOff + i * 16 + 4).toNat = a1Bv
          rw [ha1_g] at ha1Eq; clear ha1_g
          generalize hw2_g : rd32Bv64 probBytes (nodeOff + i * 16 + 8).toNat = w2Bv
          rw [hw2_g] at hopEq harEq; clear hw2_g
          generalize hsid_g : rd32Bv64 probBytes (nodeOff + i * 16 + 12).toNat = sidBv
          rw [hsid_g] at hsidEq; clear hsid_g
          sym =>
            fcall hRd32
            ftactic =>
              have hrkEq : (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat =
                  sr.kind.toUInt32.toNat := by
                have ho : (sortOff + sidBv * 16 + 4).toNat =
                    prob.hdr.layout.sortOff + 16 * n.sortId.toNat + 4 := by bv_omega
                rw [rd32Bv64_toNat, ho, ← hsrk]
              generalize hrk_g : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = rkindBv
              rw [hrk_g] at hrkEq; clear hrk_g
              generalize hop_g : w2Bv &&& 65535#64 = opBv; rw [hop_g] at hopEq; clear hop_g
              generalize har_g : w2Bv >>> (16 : Nat) = arBv; rw [har_g] at harEq; clear har_g
              clear w2Bv hna0 hna1 hnop hnar hnsid hsrk hlen64
              have har6 : n.ar = .symApp := hAr n hn
              have hArNat : arBv.toNat = 6 := by rw [harEq, har6]; rfl
              sym =>
                fsteps_nogrp
                · tactic => exact hret0
                · tactic => exact hret0
                · tactic => exact hret0
                · ftactic => -- G12: `symApp`
                    have ha1Ge : 1 ≤ n.a1.toNat := by bv_omega
                    have hpb : n.a0.toNat + n.a1.toNat ≤ prob.pool.size := by
                      rw [← ha0Eq, ← ha1Eq]
                      exact pool_sum_le_v4 hnPool (by omega) (by assumption) (by assumption)
                    have hpsym := hv.pool_get n.a0.toNat (by omega)
                    sym =>
                      fcall hRd32
                      ftactic =>
                        let po := prob.hdr.layout.poolOff
                        have hsidS : (rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat).toNat =
                            (rd32Bs probBytes (po + 4 * n.a0.toNat)).toNat := by
                          have ho : (poolOff + a0Bv * 4).toNat =
                              po + 4 * n.a0.toNat := by bv_omega
                          rw [rd32Bv64_toNat, ho]
                        generalize hg : rd32Bv64 probBytes (poolOff + a0Bv * 4).toNat = symIdBv
                        rw [hg] at hsidS; clear hg
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hret0
                          · ftactic =>
                              have hsymLt : (rd32Bs probBytes (po + 4 * n.a0.toNat)).toNat <
                                  prob.syms.size := by bv_omega
                              obtain ⟨sym, hsymRec, _, hsymAr, hsymRet, hsymOff⟩ :=
                                hv.sym_get _ hsymLt
                              sym =>
                                fcall hRd32
                                fsteps_nogrp
                                fcall hRd32
                                fsteps_nogrp
                                fcall hRd32
                                ftactic =>
                                  let sy := prob.hdr.layout.symOff
                                  let sid0 := (rd32Bs probBytes (po + 4 * n.a0.toNat)).toNat
                                  have hsarEq : (rd32Bv64 probBytes
                                      (symOff + symIdBv * 16 + 4).toNat >>> (8 : Nat)).toNat =
                                      sym.arity.toNat := by
                                    have ho : (symOff + symIdBv * 16 + 4).toNat =
                                        sy + 16 * sid0 + 4 := by bv_omega
                                    rw [rd32Bv64_shr8_toNat_v4, ho, ← hsymAr]
                                  have hsretEq : (rd32Bv64 probBytes
                                      (symOff + symIdBv * 16 + 8).toNat).toNat =
                                      sym.retSort.toNat := by
                                    have ho : (symOff + symIdBv * 16 + 8).toNat =
                                        sy + 16 * sid0 + 8 := by bv_omega
                                    rw [rd32Bv64_toNat, ho, ← hsymRet]
                                  have hsoffEq : (rd32Bv64 probBytes
                                      (symOff + symIdBv * 16 + 12).toNat).toNat =
                                      sym.argPoolOff.toNat := by
                                    have ho : (symOff + symIdBv * 16 + 12).toNat =
                                        sy + 16 * sid0 + 12 := by bv_omega
                                    rw [rd32Bv64_toNat, ho, ← hsymOff]
                                  generalize hg1 :
                                    rd32Bv64 probBytes (symOff + symIdBv * 16 + 4).toNat = sw1Bv
                                  generalize hg2 :
                                    rd32Bv64 probBytes (symOff + symIdBv * 16 + 8).toNat = sretBv
                                  generalize hg3 :
                                    rd32Bv64 probBytes (symOff + symIdBv * 16 + 12).toNat = soffBv
                                  rw [hg1] at hsarEq; rw [hg2] at hsretEq; rw [hg3] at hsoffEq
                                  clear hg1 hg2 hg3
                                  generalize hg4 : sw1Bv >>> (8 : Nat) = sarBv
                                  rw [hg4] at hsarEq; clear hg4
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => exact hret0
                                    · tactic => exact hret0
                                    · tactic => exact hret0
                                    · tactic => exact hret0
                                    · ftactic =>
                                        have hsarEqA : sym.arity.toNat = n.a1.toNat - 1 := by
                                          bv_omega
                                        have hsretEqS : sym.retSort = n.sortId :=
                                          u32_eq_of_toNat (by bv_omega)
                                        have hsoffPb : sym.argPoolOff.toNat + sym.arity.toNat ≤
                                            prob.pool.size := by
                                          rw [← hsoffEq, ← hsarEq]
                                          exact pool_sum_le_v4 hnPool (by omega)
                                            (by assumption) (by assumption)
                                        exact wp_typed_symapp_loop hRd32 hm hv hwf hi hn har6
                                          ha1Ge hpb hsarEqA hsoffPb hnode hpool ha0Eq hsarEq
                                          hsoffEq hret0 fun hall => hQ 1#64 (Or.inr rfl) fun _ =>
                                            ⟨n, hn, sr, hsr, by
                                              rw [har6]
                                              exact ⟨ha1Ge, hpb, _, hpsym, sym, hsymRec, hsarEqA,
                                                hsretEqS, hsoffPb, hall⟩⟩

/-- `sc_check_node_typed_one` satisfies `scCheckNodeTypedOneSpec`. -/
theorem sc_check_node_typed_one_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scCheckNodeTypedOneSpec xs m Q X →
      Func.wp Γ sc_check_node_typed_one_body xs m Q X := by
  rintro ⟨probPtr, i, sortOff, symOff, nodeOff, poolOff, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, hi, hsort, hsym, hnode, hpool, hQ⟩
  obtain ⟨n0, hn0, _⟩ := (ProbWireView.of_decode hprob).node_get i.toNat hi
  have huniq : ∀ n, prob.nodes[i.toNat]? = some n → n = n0 := fun n hn =>
    Option.some.inj (hn.symm.trans hn0)
  match har : n0.ar with
  | .inline0 =>
      exact sc_check_node_typed_one_small Γ hRd32 hm hprob hwf hi hsort hsym hnode hpool hQ
        (fun n hn => Or.inl (by rw [huniq n hn, har]))
  | .symRef =>
      exact sc_check_node_typed_one_small Γ hRd32 hm hprob hwf hi hsort hsym hnode hpool hQ
        (fun n hn => Or.inr (Or.inl (by rw [huniq n hn, har])))
  | .literal =>
      exact sc_check_node_typed_one_small Γ hRd32 hm hprob hwf hi hsort hsym hnode hpool hQ
        (fun n hn => Or.inr (Or.inr (Or.inl (by rw [huniq n hn, har]))))
  | .inline1 =>
      exact sc_check_node_typed_one_small Γ hRd32 hm hprob hwf hi hsort hsym hnode hpool hQ
        (fun n hn => Or.inr (Or.inr (Or.inr (by rw [huniq n hn, har]))))
  | .inline2 =>
      if hlo : n0.op.toNat ≤ 44 then
        exact sc_check_node_typed_one_inline2_lo Γ hRd32 hm hprob hwf hi hsort hsym hnode hpool hQ
          (fun n hn => by rw [huniq n hn, har]) (fun n hn => by rw [huniq n hn]; exact hlo)
      else
        exact sc_check_node_typed_one_inline2_hi Γ hRd32 hm hprob hwf hi hsort hsym hnode hpool hQ
          (fun n hn => by rw [huniq n hn, har]) (fun n hn => by rw [huniq n hn]; omega)
  | .pooled =>
      exact sc_check_node_typed_one_pooled Γ hRd32 hm hprob hwf hi hsort hsym hnode hpool hQ
        (fun n hn => by rw [huniq n hn, har])
  | .symApp =>
      exact sc_check_node_typed_one_symapp Γ hRd32 hm hprob hwf hi hsort hsym hnode hpool hQ
        (fun n hn => by rw [huniq n hn, har])
/-- `sc_check_prob_typed` satisfies `scCheckProbTypedSpec`. -/
theorem sc_check_prob_typed_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hOne : Γ.Has "sc_check_node_typed_one" scCheckNodeTypedOneSpec) :
    ∀ xs m Q X, scCheckProbTypedSpec xs m Q X →
      Func.wp Γ sc_check_prob_typed_body xs m Q X := by
  rintro ⟨probPtr, upto, ⟨⟩⟩ mem Q X ⟨prob, probBytes, R, hm, hprob, hwf, hQ⟩
  unfold Func.wp sc_check_prob_typed_body
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hsortB := hv.sort_bound; have hsymB := hv.sym_bound
  have hnodeB := hv.node_bound; have hpoolB := hv.pool_bound
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    · tactic => exact hret0
    · ftactic =>
        have huptoLe : upto.toNat ≤ prob.nodes.size := by
          have h1 : ¬ (rd32Bv64 probBytes (16 : BitVec 64).toNat).toNat < upto.toNat := by
            assumption
          rw [rd32Bv64_toNat, show (16 : BitVec 64).toNat = 16 from rfl, hv.nNodes_eq] at h1
          omega
        sym =>
          fcall hProbSec
          fsteps_nogrp
          fcall hProbSec
          fsteps_nogrp
          fcall hProbSec
          fsteps_nogrp
          fcall hProbSec
          fsteps_nogrp
          ftactic =>
            have hso : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                (0 : BitVec 64).toNat)).toNat = prob.hdr.layout.sortOff := by
              rw [hph]; change (BitVec.ofNat 64 prob.hdr.layout.sortOff).toNat = _
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hsy : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                (1 : BitVec 64).toNat)).toNat = prob.hdr.layout.symOff := by
              rw [hph]; change (BitVec.ofNat 64 prob.hdr.layout.symOff).toNat = _
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hno : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                (2 : BitVec 64).toNat)).toNat = prob.hdr.layout.nodeOff := by
              rw [hph]; change (BitVec.ofNat 64 prob.hdr.layout.nodeOff).toNat = _
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hpo : (BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
                (3 : BitVec 64).toNat)).toNat = prob.hdr.layout.poolOff := by
              rw [hph]; change (BitVec.ofNat 64 prob.hdr.layout.poolOff).toNat = _
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            generalize hg0 : BitVec.ofNat 64
              (probSecOff (probHdrFromBs probBytes).layout (0 : BitVec 64).toNat) = sortOff
            generalize hg1 : BitVec.ofNat 64
              (probSecOff (probHdrFromBs probBytes).layout (1 : BitVec 64).toNat) = symOff
            generalize hg2 : BitVec.ofNat 64
              (probSecOff (probHdrFromBs probBytes).layout (2 : BitVec 64).toNat) = nodeOff
            generalize hg3 : BitVec.ofNat 64
              (probSecOff (probHdrFromBs probBytes).layout (3 : BitVec 64).toNat) = poolOff
            rw [hg0] at hso; rw [hg1] at hsy; rw [hg2] at hno; rw [hg3] at hpo
            clear hg0 hg1 hg2 hg3
            refine wp_loop_inv (ts := [i64])
              (fun (i, ()) ml => ml = mem ∧ i.toNat ≤ upto.toNat ∧
                ∀ j < i.toNat, ProbNodeTyped prob j)
              (fun (i, ()) _ => upto.toNat - i.toNat)
              (fun Jl hJl => ?_) (fun Jl (i, ()) ml hinv ih => ?_)
            · sym =>
                fsteps
                tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by bv_omega⟩
            · rcases hinv with ⟨rfl, hiLe, hall⟩
              dsimp only [Blocks.get]
              sym =>
                fsteps_nogrp
                · fcall hOne
                  rename_i rc hrc01 hrcOk
                  fsteps_nogrp
                  · tactic => exact hret0
                  · tactic => bv_omega
                  · tactic =>
                      have hrc1 : rc = 1#64 := by
                        rcases hrc01 with rfl | rfl
                        · exfalso; exact absurd rfl (by assumption)
                        · rfl
                      have hti := hrcOk hrc1
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                      refine ⟨rfl, by omega, fun j hj => ?_⟩
                      rw [hi1] at hj
                      by_cases hje : j < i.toNat
                      · exact hall j hje
                      · have hjEq : j = i.toNat := by omega
                        subst hjEq; exact hti
                · tactic =>
                    have hiEq : i.toNat = upto.toNat := by bv_omega
                    rw [hiEq] at hall
                    exact hQ 1#64 (Or.inr rfl) fun _ => ⟨huptoLe, hall⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
