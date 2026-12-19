/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# Literal Node WP Proofs & `RawNodeCtxUpTo` Helpers (`Cpc.Proofs.Validate.NodeLit`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps):
1. `RawNodeCtxUpTo` & `PROB` closure byte-level helpers (`rawNodeCtxUpTo_self_lt`,
   `rawLocalPoolLit_bounds`, `rawNodeCtxUpTo_child_spack`, `rawNodeCtxUpTo_child_natLit`,
   `rawNodeCtxUpTo_sym_ok`).
2. WP soundness theorems for:
   - `cpc_node_nat_lit`
   - `cpc_check_node_lit`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. `RawNodeCtxUpTo` & `PROB` Closure Byte-Level Helpers -/

private theorem mul4_div4_eq {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n := by
  have hd := Nat.div_add_mod n 4
  rw [h, Nat.add_zero] at hd
  exact hd

private theorem len_le_pow64 {p : BitVec 64} {n : Nat} (h : p.toNat + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)

private theorem prob_lit_le_len {in0 : List UInt8} (hpf : RawProbFramed in0) :
    (probHdrAt in0).toWire.layout.litOff + 8 * (probHdrAt in0).toWire.nLit.toNat ≤ in0.length := by
  have h := probLayout_bounds hpf; dsimp only at h
  rw [← h.2.2.2.2.2.2.2.1]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h.2.2.2.2.2.2.2.2.2.1)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h.2.2.2.2.2.2.2.2.2.2.2.2.1)
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private theorem prob_pool_le_len {in0 : List UInt8} (hpf : RawProbFramed in0) :
    4 * ((probHdrAt in0).toWire.layout.poolOff / 4 + (probHdrAt in0).toWire.nPool.toNat) ≤
      in0.length := by
  have h := probLayout_bounds hpf; dsimp only at h
  rw [Nat.mul_add, mul4_div4_eq h.2.2.2.2.1]
  exact Nat.le_trans h.2.2.2.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) (prob_lit_le_len hpf))

private theorem cert_lit_le_len {cert : List UInt8} (hcf : RawCertFramed cert) :
    (certHdrAt cert).toWire.layout.litXOff + 8 * (certHdrAt cert).toWire.nLitX.toNat ≤
      cert.length := by
  have h := certLayout_bounds hcf; dsimp only at h
  rw [← h.2.2.2.2.2.2.2.1, ← h.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h.2.2.2.2.2.2.2.2.2.1)
    (Nat.le_trans (Nat.le_add_right _ _) h.2.2.2.2.2.2.2.2.2.2.2.1)

private theorem cert_pool_le_len {cert : List UInt8} (hcf : RawCertFramed cert) :
    4 * ((certHdrAt cert).toWire.layout.poolXOff / 4 + (certHdrAt cert).toWire.nPoolX.toNat) ≤
      cert.length := by
  have h := certLayout_bounds hcf; dsimp only at h
  rw [Nat.mul_add, mul4_div4_eq h.2.2.2.2.1]
  exact Nat.le_trans h.2.2.2.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) (cert_lit_le_len hcf))

private theorem mul4_pool_arg_le {pOff a b n len : Nat} (hab : a + b ≤ n)
    (hl : 4 * (pOff + n) ≤ len) : 4 * (pOff + a + b) ≤ len := by
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hab pOff)) hl

private theorem sym_rec_bound {ns ny nn k poolOff len : Nat} (hk : k < ny)
    (hp : poolOff = 64 + 16 * (ns + ny + nn)) (hlen : poolOff ≤ len) :
    64 + 16 * (ns + k) + 16 ≤ len := by
  have h1 : 64 + 16 * (ns + k) + 16 = 64 + 16 * (ns + (k + 1)) := by
    rw [Nat.add_assoc, ← Nat.mul_add_one, Nat.add_assoc]
  rw [h1]
  have hle : ns + (k + 1) ≤ ns + ny + nn :=
    Nat.le_trans (Nat.add_le_add_left hk ns) (Nat.le_add_right _ nn)
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hle) 64) (hp ▸ hlen)

private theorem lit_elem_le {litOff a0 nLit len : Nat} (ha : a0 + 1 ≤ nLit)
    (hl : litOff + 8 * nLit ≤ len) : litOff + 8 * a0 + 8 ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_add_one]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 ha) litOff) hl

private theorem lit_top_elem_le {litOff a0 a1 nLit len : Nat} (ha1 : 1 ≤ a1)
    (hsum : a0 + a1 ≤ nLit) (hl : litOff + 8 * nLit ≤ len) :
    litOff + 8 * (a0 + a1 - 1) + 8 ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_add_one, Nat.sub_add_cancel (Nat.le_trans ha1 (Nat.le_add_left _ _))]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hsum) litOff) hl

public theorem bv64_align8_add_shl2 {off : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : Val i64))) + (7 : Val i64)) &&&
      (0xFFFFFFFFFFFFFFF8 : Val i64) =
    BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) := by
  change ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = _
  have h4n : 4 * n.toNat < 4 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left n.isLt (by decide)
  have h7 : off + 4 * n.toNat + 7 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add hoff h4n) 7) (by decide)
  have hsumLt : off + 4 * n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h7
  have hoff64 : off < 2 ^ 64 := Nat.lt_trans hoff (by decide)
  have h4n64 : 4 * n.toNat < 2 ^ 64 := Nat.lt_trans h4n (by decide)
  have hsum :
      (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)).toNat = off + 4 * n.toNat := by
    rw [bv32_sw64_shl2_eq, bv64_add_toNat (by
      rw [bv64_ofNat_toNat_of_lt hoff64, bv64_ofNat_toNat_of_lt h4n64]; exact hsumLt),
      bv64_ofNat_toNat_of_lt hoff64, bv64_ofNat_toNat_of_lt h4n64]
  rw [bv64_align8_eq (hsum ▸ h7), hsum]

public theorem rawNodeCtxUpTo_self_lt {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId) :
    selfId < rawNodeBound isCert in0 cert := by
  have hb := hctx.2.2.2
  cases isCert <;> simp only [rawNodeBound, ↓reduceIte, Bool.false_eq_true] at hb ⊢
  · exact hb.1
  · exact hb.2.1

public theorem rawLocalPoolLit_bounds {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) :
    let (poolBs, poolOff, nPool, litOff, nLit) := rawLocalPoolLit isCert in0 cert
    let bufPtr := if isCert then certPtr else in0Ptr
    bufPtr.toNat + poolBs.length < 2 ^ 64 ∧
    poolOff % 4 = 0 ∧
    rawLocalPoolBase isCert in0Ptr certPtr in0 cert =
      bufPtr + BitVec.ofNat 64 (4 * (poolOff / 4)) ∧
    4 * (poolOff / 4 + nPool) ≤ poolBs.length ∧
    litOff = Wire.align8 (poolOff + 4 * nPool) ∧
    litOff + 8 * nLit ≤ poolBs.length ∧
    (∀ {R : Mem 64 → Prop} {m : Mem 64},
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m →
      ∃ R_buf : Mem 64 → Prop, (bytes bufPtr poolBs ⋆ R_buf) m) := by
  cases isCert with
  | false =>
    have hpb := probLayout_bounds hdag.1; dsimp only at hpb
    dsimp only [rawLocalPoolLit, rawLocalPoolBase]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hdag.2.1, hpb.2.2.2.2.1, congrArg (in0Ptr + BitVec.ofNat 64 ·)
      (mul4_div4_eq hpb.2.2.2.2.1).symm, prob_pool_le_len hdag.1, hpb.2.2.2.2.2.2.1,
      prob_lit_le_len hdag.1, fun hm => ⟨_, cpcBufs_in0 hm⟩⟩
  | true =>
    have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
    have hcb := certLayout_bounds hcertB.1; dsimp only at hcb
    dsimp only [rawLocalPoolLit, rawLocalPoolBase]
    simp only [↓reduceIte]
    exact ⟨hcertB.2.1, hcb.2.2.2.2.1, congrArg (certPtr + BitVec.ofNat 64 ·)
      (mul4_div4_eq hcb.2.2.2.2.1).symm, cert_pool_le_len hcertB.1, hcb.2.2.2.2.2.2.1,
      cert_lit_le_len hcertB.1, fun hm => ⟨_, cpcBufs_cert rfl hm⟩⟩

public theorem rawSortPack_cert_irrel {in0 cert : List UInt8} {sid : Nat}
    (hsid : sid < (probHdrAt in0).toWire.nSorts.toNat) :
    rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat sid =
      rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat sid := by
  simp only [rawSortPack, rawSortRec, hsid, ↓reduceIte]

public theorem rawNodeRec_cert_irrel {in0 cert : List UInt8} {nid : Nat}
    (hnid : nid < (probHdrAt in0).toWire.nNodes.toNat) :
    rawNodeRec in0 cert nid = rawNodeRec in0 [] nid := by
  simp only [rawNodeRec, hnid, ↓reduceIte]

public theorem rawNodeSpack_cert_irrel {in0 cert : List UInt8} {nid : Nat}
    (hnid : nid < (probHdrAt in0).toWire.nNodes.toNat)
    (hsid : (rawNodeRec in0 [] nid).sort_id.toNat < (probHdrAt in0).toWire.nSorts.toNat) :
    rawNodeSpack in0 cert nid = rawNodeSpack in0 [] nid := by
  unfold rawNodeSpack
  rw [rawNodeRec_cert_irrel hnid, rawSortPack_cert_irrel hsid]

public theorem rawNodeNatLitCode_cert_irrel {in0 cert : List UInt8} {nid : Nat}
    (hnid : nid < (probHdrAt in0).toWire.nNodes.toNat) :
    rawNodeNatLitCode in0 cert nid = rawNodeNatLitCode in0 [] nid := by
  unfold rawNodeNatLitCode
  simp only [rawNodeRec_cert_irrel hnid, hnid, ↓reduceIte]

public theorem rawNodeCtxUpTo_child_spack {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId cid : Nat}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId)
    (hcid : cid < selfId) :
    cid < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert cid).sort_id.toNat < rawSortBound isCert in0 cert := by
  refine ⟨Nat.lt_trans hcid (rawNodeCtxUpTo_self_lt hctx), ?_⟩
  have hdag := hctx.1; have hb := hctx.2.2.2
  cases isCert with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hcertNil : cert = [] := hdag.2.2.2
    subst hcertNil
    have h1 := (hb.2 cid hcid).1
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
    exact h1
  | true =>
    simp only [↓reduceIte] at hb
    by_cases hltP : cid < (probHdrAt in0).toWire.nNodes.toNat
    · have h1 := (hb.2.2.1 cid hltP).1
      simp only [Nat.zero_add, rawSortBound, Bool.false_eq_true, ↓reduceIte] at h1
      rw [rawNodeRec_cert_irrel hltP]
      unfold rawSortBound; simp only [↓reduceIte]
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    · have hgeP := Nat.le_of_not_lt hltP
      have h1 := (hb.2.2.2.2.2 (cid - (probHdrAt in0).toWire.nNodes.toNat)
        (Nat.sub_lt_sub_right hgeP hcid)).1
      simp only [↓reduceIte, Nat.add_sub_of_le hgeP] at h1
      exact h1

public theorem rawOpFramed_children_lt {isCert : Bool} {in0 cert : List UInt8} {selfId : Nat}
    (hopf : RawOpFramedAt isCert in0 cert selfId) :
    let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
    ∀ c ∈ rawOpChildren poolBs (poolOff / 4) (rawNodeRec in0 cert selfId), c < selfId := by
  dsimp only
  rcases hopf with ⟨_, harLe3, hcases⟩
  unfold rawOpChildren
  intro c hc
  rw [List.mem_map] at hc
  rcases hc with ⟨j, hjR, rfl⟩
  rw [List.mem_range] at hjR
  rcases hcases with ⟨har0, _, _⟩ | ⟨har1, ha0, _⟩ | ⟨har2, ha0, ha1⟩ | ⟨har3, _, _, hplt⟩
  · rw [har0] at hjR; simp at hjR
  · rw [har1] at hjR ⊢
    simp only [show (1#32 : BitVec 32) ≠ 3#32 from by decide, ↓reduceIte, rawOpChildAt] at hjR ⊢
    exact ha0
  · rw [har2] at hjR ⊢
    simp only [show (2#32 : BitVec 32) ≠ 3#32 from by decide,
      show (2#32 : BitVec 32) ≠ 1#32 from by decide, ↓reduceIte, rawOpChildAt] at hjR ⊢
    by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] <;> assumption
  · rw [har3] at hjR ⊢
    simp only [↓reduceIte, rawOpChildAt, show (3#32 : BitVec 32) ≠ 1#32 from by decide,
      show (3#32 : BitVec 32) ≠ 2#32 from by decide] at hjR ⊢
    have hlt := hplt j hjR
    have hlt32 := u32AtBytes_lt (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (rawNodeRec in0 cert selfId).a0.toNat + j)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
    exact hlt

private theorem rawNodeSymOk_false_cert_irrel {in0 : List UInt8} (cert : List UInt8) {nid : Nat}
    (hpf : RawProbFramed in0)
    (hnid : nid < (probHdrAt in0).toWire.nNodes.toNat)
    (hSymsP : RawSymTableOk in0 (probHdrAt in0).toWire.layout.symOff
      (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
      ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat)
    (hspChild : ∀ c < nid, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hdeclEq :
      rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 [] nid).sort_id.toNat =
      rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 [] nid).sort_id.toNat)
    (hsymOk : RawNodeSymOk false in0 [] nid) :
    RawNodeSymOk false in0 cert nid := by
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  have hnrEq := rawNodeRec_cert_irrel (cert := cert) hnid
  unfold RawNodeSymOk at hsymOk ⊢
  dsimp only [rawSymBound, rawLocalPoolLit] at hsymOk ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hsymOk ⊢
  rw [hnrEq, hdeclEq]
  rcases hsymOk with h | h
  · have ha0Sym := h.2.2.2.1
    have hyrEq : rawSymRec in0 cert (rawNodeRec in0 [] nid).a0.toNat =
        rawSymRec in0 [] (rawNodeRec in0 [] nid).a0.toNat := by
      simp only [rawSymRec, ha0Sym, ↓reduceIte]
    have hsymRow := hSymsP (rawNodeRec in0 [] nid).a0.toNat ha0Sym
    rw [hpb.2.1, Nat.zero_add,
      show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat +
          16 * (rawNodeRec in0 [] nid).a0.toNat =
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + (rawNodeRec in0 [] nid).a0.toNat)
        by rw [Nat.mul_add, Nat.add_assoc]] at hsymRow
    have hretLt : (rawSymRec in0 [] (rawNodeRec in0 [] nid).a0.toNat).ret_sort.toNat <
        (probHdrAt in0).toWire.nSorts.toNat := by
      simp only [rawSymRec, ha0Sym, ↓reduceIte]; exact hsymRow.2.2.1
    exact Or.inl (by rwa [hyrEq, rawSortPack_cert_irrel hretLt])
  · let symId := u32AtBytes in0
      ((probHdrAt in0).toWire.layout.poolOff / 4 + (rawNodeRec in0 [] nid).a0.toNat)
    have hsymLt : symId < (probHdrAt in0).toWire.nSyms.toNat := h.2.2.2.2.1
    have hyrEq : rawSymRec in0 cert symId = rawSymRec in0 [] symId := by
      simp only [rawSymRec, hsymLt, ↓reduceIte]
    have hpsEq : rawSymPoolSlice in0 cert symId = rawSymPoolSlice in0 [] symId := by
      simp only [rawSymPoolSlice, hsymLt, ↓reduceIte]
    have hsymRow := hSymsP symId hsymLt; dsimp only [RawOneSymOk] at hsymRow
    rw [hpb.2.1, Nat.zero_add,
      show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat + 16 * symId =
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)
        by rw [Nat.mul_add, Nat.add_assoc]] at hsymRow
    have hretLt : (rawSymRec in0 [] symId).ret_sort.toNat <
        (probHdrAt in0).toWire.nSorts.toNat := by
      simp only [rawSymRec, hsymLt, ↓reduceIte]; exact hsymRow.2.2.1
    refine Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hsymLt,
      by rw [hyrEq]; exact h.2.2.2.2.2.1,
      by rw [hyrEq, rawSortPack_cert_irrel hretLt]; exact h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, fun j hj => ?_⟩
    have hcidLt := h.2.2.2.2.2.2.2.1 j hj
    have h5 : ((rawSymRec in0 [] symId).kind_arity >>> 8).toNat =
        (rawNodeRec in0 [] nid).a1.toNat - 1 := h.2.2.2.2.2.1
    have hdomLt : u32AtBytes in0
        ((probHdrAt in0).toWire.layout.poolOff / 4 +
          (rawSymRec in0 [] symId).arg_pool_off.toNat + j) <
        (probHdrAt in0).toWire.nSorts.toNat := by
      have hp := hsymRow.2.2.2.2 j (by
        simp only [rawSymRec, hsymLt, ↓reduceIte] at h5; rw [h5]; exact hj)
      simp only [rawSymRec, hsymLt, ↓reduceIte]; exact hp
    have hps0 : rawSymPoolSlice in0 [] symId = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
      simp only [rawSymPoolSlice, hsymLt, ↓reduceIte]
    have hjOld := h.2.2.2.2.2.2.2.2 j hj
    rw [hyrEq, hpsEq, hps0, hspChild _ hcidLt, rawSortPack_cert_irrel hdomLt]
    rwa [hps0] at hjOld

private theorem rawOpCoreOk_cert_irrel {in0 : List UInt8} (cert : List UInt8)
    {children : List Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hsp : ∀ c ∈ children, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hok : RawOpCoreOk in0 [] children op declSp) :
    RawOpCoreOk in0 cert children op declSp := by
  dsimp only [RawOpCoreOk] at hok ⊢
  rcases hok with h | ⟨h1, c0, hch, h⟩ | ⟨h1, h2, h3, hall⟩ |
    ⟨h1, c0, c1, hch, h⟩ | ⟨h1, h2, h3, c0, rest, hch, hall⟩ |
    ⟨h1, c0, c1, c2, hch, h⟩ | ⟨h1, c0, hch, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, c0, hch, by rwa [hsp c0 (hch ▸ List.mem_cons_self)]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, fun c hc => by rw [hsp c hc]; exact hall c hc⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, c0, c1, hch,
      by rwa [hsp c0 (hch ▸ List.mem_cons_self),
        hsp c1 (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self)]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, c0, rest, hch,
      fun c hc => by rw [hsp c hc, hsp c0 (hch ▸ List.mem_cons_self)]; exact hall c hc⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, c0, c1, c2, hch,
      by rwa [hsp c0 (hch ▸ List.mem_cons_self),
        hsp c1 (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        hsp c2 (hch ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h1, c0, hch, by rwa [hsp c0 (hch ▸ List.mem_cons_self)]⟩)))))

private theorem rawOpIntOk_cert_irrel {in0 : List UInt8} (cert : List UInt8)
    {children : List Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hsp : ∀ c ∈ children, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hok : RawOpIntOk in0 [] children op declSp) :
    RawOpIntOk in0 cert children op declSp := by
  dsimp only [RawOpIntOk] at hok ⊢
  rcases hok with ⟨h1, c0, hch, h⟩ | ⟨h1, c0, hch, h⟩ |
    ⟨h1, h2, h3, hall⟩ | ⟨h1, h2, c0, c1, hch, h⟩ | ⟨h1, h2, c0, c1, hch, h⟩
  · exact Or.inl ⟨h1, c0, hch, by rwa [hsp c0 (hch ▸ List.mem_cons_self)]⟩
  · exact Or.inr (Or.inl ⟨h1, c0, hch, by rwa [hsp c0 (hch ▸ List.mem_cons_self)]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, fun c hc => by rw [hsp c hc]; exact hall c hc⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, c0, c1, hch,
      by rwa [hsp c0 (hch ▸ List.mem_cons_self),
        hsp c1 (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self)]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, c0, c1, hch,
      by rwa [hsp c0 (hch ▸ List.mem_cons_self),
        hsp c1 (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self)]⟩)))

private theorem rawOpBvIdxOk_cert_irrel {in0 : List UInt8} (cert : List UInt8)
    {children : List Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hsp : ∀ c ∈ children, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hnat : ∀ c ∈ children, rawNodeNatLitCode in0 cert c = rawNodeNatLitCode in0 [] c)
    (hok : RawOpBvIdxOk in0 [] children op declSp) :
    RawOpBvIdxOk in0 cert children op declSp := by
  dsimp only [RawOpBvIdxOk] at hok ⊢
  rcases hok with ⟨h1, cHi, cLo, cBv, hch, h⟩ | ⟨h1, cW, cInt, hch, h⟩ |
    ⟨h1, cK, cBv, hch, h⟩ | ⟨h1, cK, cBv, hch, h⟩ | ⟨h1, cK, cBv, hch, h⟩
  · exact Or.inl ⟨h1, cHi, cLo, cBv, hch, by
      rwa [hsp cHi (hch ▸ List.mem_cons_self),
        hsp cLo (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        hsp cBv (hch ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        hnat cHi (hch ▸ List.mem_cons_self),
        hnat cLo (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self)]⟩
  · exact Or.inr (Or.inl ⟨h1, cW, cInt, hch, by
      rwa [hsp cW (hch ▸ List.mem_cons_self),
        hsp cInt (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        hnat cW (hch ▸ List.mem_cons_self)]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, cK, cBv, hch, by
      rwa [hsp cK (hch ▸ List.mem_cons_self),
        hsp cBv (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        hnat cK (hch ▸ List.mem_cons_self)]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, cK, cBv, hch, by
      rwa [hsp cK (hch ▸ List.mem_cons_self),
        hsp cBv (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        hnat cK (hch ▸ List.mem_cons_self)]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, cK, cBv, hch, by
      rwa [hsp cK (hch ▸ List.mem_cons_self),
        hsp cBv (hch ▸ List.mem_cons_of_mem _ List.mem_cons_self),
        hnat cK (hch ▸ List.mem_cons_self)]⟩)))

private theorem rawOpBvSimpleOk_cert_irrel {in0 : List UInt8} (cert : List UInt8)
    {children : List Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hsp : ∀ c ∈ children, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hok : RawOpBvSimpleOk in0 [] children op declSp) :
    RawOpBvSimpleOk in0 cert children op declSp := by
  dsimp only [RawOpBvSimpleOk] at hok ⊢
  rcases hok with ⟨c0, rest, hch, hbv0, hsub⟩
  have e0 := hsp c0 (hch ▸ List.mem_cons_self)
  refine ⟨c0, rest, hch, e0.symm ▸ hbv0, ?_⟩
  rcases hsub with h | h | h | ⟨h1, h2, h3, hall⟩ |
    ⟨h1, c1, hr, h⟩ | ⟨h1, c1, hr, h⟩ | ⟨h1, h2, hbvAll, h⟩ | ⟨h1, h2, c1, hr, h⟩
  · exact Or.inl (by rwa [e0])
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, e0.symm ▸ h3,
      fun c hc => by rw [hsp c hc, e0]; exact hall c hc⟩)))
  · have e1 := hsp c1 (by rw [hch, hr]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, c1, hr, by rwa [e0, e1]⟩))))
  · have e1 := hsp c1 (by rw [hch, hr]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, c1, hr, by rwa [e0, e1]⟩)))))
  · have hmapEq :
        (List.map (fun c => (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat) children) =
        (List.map (fun c => (BitVec.setWidth 32 (rawNodeSpack in0 [] c)).toNat) children) :=
      List.map_congr_left fun c hc => by rw [hsp c hc]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, h2, fun c hc => by rw [hsp c hc]; exact hbvAll c hc, by rwa [hmapEq]⟩))))))
  · have e1 := hsp c1 (by rw [hch, hr]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h1, h2, c1, hr, by rwa [e0, e1]⟩))))))

private theorem rawOneNodeOk_false_cert_irrel {in0 : List UInt8} (cert : List UInt8) {nid : Nat}
    (hpf : RawProbFramed in0)
    (hnid : nid < (probHdrAt in0).toWire.nNodes.toNat)
    (hSymsP : RawSymTableOk in0 (probHdrAt in0).toWire.layout.symOff
      (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
      ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat)
    (hNodesP : RawNodePrefixOk false in0 [] (probHdrAt in0).toWire.nNodes.toNat)
    (hok : RawOneNodeOk false in0 [] nid) :
    RawOneNodeOk false in0 cert nid := by
  have hnrEq := rawNodeRec_cert_irrel (cert := cert) hnid
  have hspChild : ∀ c < nid, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c := by
    intro c hc
    have hcP := Nat.lt_trans hc hnid
    have hcs := (hNodesP c hcP).1
    simp only [Nat.zero_add, rawSortBound, Bool.false_eq_true, ↓reduceIte] at hcs
    exact rawNodeSpack_cert_irrel hcP hcs
  have hnatChild : ∀ c < nid, rawNodeNatLitCode in0 cert c = rawNodeNatLitCode in0 [] c :=
    fun c hc => rawNodeNatLitCode_cert_irrel (Nat.lt_trans hc hnid)
  unfold RawOneNodeOk at hok ⊢
  dsimp only [rawSortBound, rawLocalPoolLit] at hok ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hdeclEq := rawSortPack_cert_irrel (cert := cert) hok.1
  rw [hnrEq, hdeclEq]
  refine ⟨hok.1, hok.2.1, ?_⟩
  rcases hok.2.2 with ⟨harSym, hsymOk⟩ | ⟨harLit, hlitOk⟩ | ⟨harOp, hfr, hopOk⟩
  · exact Or.inl ⟨harSym,
      rawNodeSymOk_false_cert_irrel cert hpf hnid hSymsP hspChild hdeclEq hsymOk⟩
  · exact Or.inr (Or.inl ⟨harLit, hlitOk⟩)
  · have hfrCert : RawOpFramedAt false in0 cert nid := by
      unfold RawOpFramedAt
      simp only [rawSortBound, rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte, hnrEq]
      exact ⟨hok.1, harOp, hfr⟩
    have hchLt : ∀ c ∈ rawOpChildren in0 ((probHdrAt in0).toWire.layout.poolOff / 4)
        (rawNodeRec in0 [] nid), c < nid := by
      have h1 := rawOpFramed_children_lt hfrCert
      dsimp only [rawLocalPoolLit] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, hnrEq] at h1
      exact h1
    refine Or.inr (Or.inr ⟨harOp, hfr, ?_⟩)
    have hspCh : ∀ c ∈ rawOpChildren in0 ((probHdrAt in0).toWire.layout.poolOff / 4)
        (rawNodeRec in0 [] nid), rawNodeSpack in0 cert c = rawNodeSpack in0 [] c :=
      fun c hc => hspChild c (hchLt c hc)
    have hnatCh : ∀ c ∈ rawOpChildren in0 ((probHdrAt in0).toWire.layout.poolOff / 4)
        (rawNodeRec in0 [] nid), rawNodeNatLitCode in0 cert c = rawNodeNatLitCode in0 [] c :=
      fun c hc => hnatChild c (hchLt c hc)
    rcases hopOk with ⟨hg, hcOk⟩ | ⟨hg, hiOk⟩ | ⟨hg, hbiOk⟩ | ⟨hg, hbsOk⟩
    · exact Or.inl ⟨hg, rawOpCoreOk_cert_irrel cert hspCh hcOk⟩
    · exact Or.inr (Or.inl ⟨hg, rawOpIntOk_cert_irrel cert hspCh hiOk⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hg, rawOpBvIdxOk_cert_irrel cert hspCh hnatCh hbiOk⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hg, rawOpBvSimpleOk_cert_irrel cert hspCh hbsOk⟩))

public theorem rawNodeCtxUpTo_child_natLit {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId cid : Nat}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId)
    (hcid : cid < selfId) :
    RawOneNodeOk (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ cid)) in0 cert cid := by
  have hdag := hctx.1; have hSymsP := hctx.2.2.1; have hb := hctx.2.2.2
  cases isCert with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hcertNil : cert = [] := hdag.2.2.2
    subst hcertNil
    rw [decide_eq_false (Nat.not_le.mpr (Nat.lt_trans hcid hb.1))]
    have h1 := hb.2 cid hcid
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
    exact h1
  | true =>
    simp only [↓reduceIte] at hb
    by_cases hleP : (probHdrAt in0).toWire.nNodes.toNat ≤ cid
    · rw [decide_eq_true hleP]
      have h1 := hb.2.2.2.2.2 (cid - (probHdrAt in0).toWire.nNodes.toNat)
        (Nat.sub_lt_sub_right hleP hcid)
      simp only [↓reduceIte, Nat.add_sub_of_le hleP] at h1
      exact h1
    · rw [decide_eq_false hleP]
      have hltP := Nat.lt_of_not_le hleP
      have hok0 := hb.2.2.1 cid hltP
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hok0
      exact rawOneNodeOk_false_cert_irrel cert hdag.1 hltP hSymsP hb.2.2.1 hok0

@[expose] public noncomputable def rawSymAddr (in0Ptr certPtr : BitVec 64)
    (in0 cert : List UInt8) (symId : Nat) : BitVec 64 :=
  let ph := (probHdrAt in0).toWire
  if symId < ph.nSyms.toNat then
    in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.nSorts.toNat + symId))
  else
    let c := (certHdrAt cert).toWire
    certPtr + BitVec.ofNat 64 (64 + 16 * (c.nSortsX.toNat + (symId - ph.nSyms.toNat)))

public theorem rawNodeCtxUpTo_sym_ok {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId symId : Nat}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId)
    (hsym : symId < rawSymBound isCert in0 cert) :
    let yr := rawSymRec in0 cert symId
    let arity := (yr.kind_arity >>> 8).toNat
    let (sBs, sOff) := rawSymPoolSlice in0 cert symId
    let symIsCert := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
    (symIsCert = true → isCert = true) ∧
    sBs = (if symIsCert then cert else in0) ∧
    rawLocalPoolBase symIsCert in0Ptr certPtr in0 cert =
      (if symIsCert then certPtr else in0Ptr) + BitVec.ofNat 64 (4 * (sOff / 4)) ∧
    sOff % 4 = 0 ∧
    yr.ret_sort.toNat < rawSortBound isCert in0 cert ∧
    4 * (sOff / 4 + yr.arg_pool_off.toNat + arity) ≤ sBs.length ∧
    (∀ j < arity, u32AtBytes sBs (sOff / 4 + yr.arg_pool_off.toNat + j) <
      rawSortBound isCert in0 cert) ∧
    (∀ {R : Mem 64 → Prop} {m : Mem 64},
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m →
      ∃ R_sym : Mem 64 → Prop,
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
          bytes (rawSymAddr in0Ptr certPtr in0 cert symId) yr.toBytes ⋆ R_sym) m) := by
  have hdag := hctx.1
  have hpf := hdag.1
  have hin0Fit := hdag.2.1
  have hcertB := hdag.2.2
  have hSymsP := hctx.2.2.1
  have hb := hctx.2.2.2
  by_cases hltP : symId < (probHdrAt in0).toWire.nSyms.toNat
  · have hpb := probLayout_bounds hpf; dsimp only at hpb
    have hdec : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = false :=
      decide_eq_false (Nat.not_le.mpr hltP)
    have hrow := hSymsP symId hltP
    dsimp only [RawOneSymOk] at hrow
    rw [hpb.2.1, Nat.zero_add,
      show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat + 16 * symId =
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)
        by rw [Nat.mul_add, Nat.add_assoc]] at hrow
    have hyr : rawSymRec in0 cert symId =
        symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)) := by
      simp only [rawSymRec, hltP, ↓reduceIte]
    have hps : rawSymPoolSlice in0 cert symId = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
      simp only [rawSymPoolSlice, hltP, ↓reduceIte]
    have hsbGe : (probHdrAt in0).toWire.nSorts.toNat ≤ rawSortBound isCert in0 cert := by
      cases isCert <;> simp only [rawSortBound, ↓reduceIte, Bool.false_eq_true]
      · exact Nat.le_refl _
      · exact Nat.le_add_right _ _
    dsimp only
    rw [hdec, hyr, hps]
    dsimp only [rawLocalPoolBase]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨fun h => False.elim h, trivial,
      congrArg (in0Ptr + BitVec.ofNat 64 ·) (mul4_div4_eq hpb.2.2.2.2.1).symm, hpb.2.2.2.2.1,
      Nat.lt_of_lt_of_le hrow.2.2.1 hsbGe, mul4_pool_arg_le hrow.2.2.2.1 (prob_pool_le_len hpf),
      fun j hj => Nat.lt_of_lt_of_le (hrow.2.2.2.2 j hj) hsbGe, ?_⟩
    intro R m hm
    let relOff := 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)
    have hpoolLe : (probHdrAt in0).toWire.layout.poolOff ≤ in0.length :=
      Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans hpb.2.2.2.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) (prob_lit_le_len hpf)))
    have hrelB : relOff + 16 ≤ (in0.drop 64).length := by
      rw [List.length_drop]
      exact Nat.le_sub_of_add_le'
        (by rw [← Nat.add_assoc]; exact sym_rec_bound hltP hpb.2.2.2.1 hpoolLe)
    have hm0 := bytes_focus_probHdr hpf.1 (len_le_pow64 hin0Fit) (cpcBufs_in0 hm)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := fperm% hm0
    have hm2 := bytes_focus_symRec (off := relOff) hrelB
      (by rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le _ _) (len_le_pow64 hin0Fit)) hm1
    rw [symRecAt_drop 64 relOff, ptr_add_ofNat_assoc in0Ptr 64 relOff] at hm2
    have hA : rawSymAddr in0Ptr certPtr in0 cert symId =
        in0Ptr + BitVec.ofNat 64 (64 + relOff) := by
      simp only [rawSymAddr, hltP, ↓reduceIte, relOff]
    rw [← hA] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (symRecAt in0 (64 + relOff)).toBytes ⋆
        (bytes (in0Ptr + 64#64) ((in0.drop 64).take relOff) ⋆
         bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (relOff + 16))
           ((in0.drop 64).drop (relOff + 16)) ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := fperm% hm2
    exact ⟨_, hm3⟩
  · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ symId := Nat.le_of_not_lt hltP
    have hdec : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = true :=
      decide_eq_true hgeP
    have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at hsym
        exact absurd hsym hltP
    subst hisCert
    simp only [↓reduceIte] at hcertB hb
    have hcf := hcertB.1
    have hcertFit := hcertB.2.1
    have hcb := certLayout_bounds hcf
    dsimp only at hcb
    have hSymsC := hb.2.2.2.2.1
    simp only [rawSymBound, ↓reduceIte] at hsym
    let kIdx := symId - (probHdrAt in0).toWire.nSyms.toNat
    have hkLt : kIdx < (certHdrAt cert).toWire.nSymsX.toNat :=
      Nat.sub_lt_left_of_lt_add hgeP hsym
    have hrow := hSymsC kIdx hkLt
    dsimp only [RawOneSymOk] at hrow
    rw [hcb.2.1,
      show 64 + 16 * (certHdrAt cert).toWire.nSortsX.toNat + 16 * kIdx =
        64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)
        by rw [Nat.mul_add, Nat.add_assoc]] at hrow
    have hyr : rawSymRec in0 cert symId =
        symRecAt cert (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)) := by
      simp only [rawSymRec, hltP, ↓reduceIte, kIdx]
    have hps : rawSymPoolSlice in0 cert symId =
        (cert, (certHdrAt cert).toWire.layout.poolXOff) := by
      simp only [rawSymPoolSlice, hltP, ↓reduceIte]
    dsimp only
    rw [hdec, hyr, hps]
    dsimp only [rawLocalPoolBase, rawSortBound]
    simp only [ite_true]
    refine ⟨fun _ => trivial, trivial,
      congrArg (certPtr + BitVec.ofNat 64 ·) (mul4_div4_eq hcb.2.2.2.2.1).symm, hcb.2.2.2.2.1,
      hrow.2.2.1, mul4_pool_arg_le hrow.2.2.2.1 (cert_pool_le_len hcf),
      fun j hj => hrow.2.2.2.2 j hj, ?_⟩
    intro R m hm
    let cOff := 64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)
    have hpoolLe : (certHdrAt cert).toWire.layout.poolXOff ≤ cert.length :=
      Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans hcb.2.2.2.2.2.1 (Nat.le_trans (Nat.le_add_right _ _) (cert_lit_le_len hcf)))
    have hoffB : cOff + 16 ≤ cert.length := sym_rec_bound hkLt hcb.2.2.2.1 hpoolLe
    have hm0 := bytes_focus_probHdr hpf.1 (len_le_pow64 hin0Fit) (cpcBufs_in0 hm)
    simp only [↓reduceIte] at hm0
    have hm1 : (bytes certPtr cert ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := fperm% hm0
    have hm2 := bytes_focus_symRec (off := cOff) hoffB (len_le_pow64 hcertFit) hm1
    have hA : rawSymAddr in0Ptr certPtr in0 cert symId = certPtr + BitVec.ofNat 64 cOff := by
      simp only [rawSymAddr, hltP, ↓reduceIte, cOff, kIdx]
    rw [← hA] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (symRecAt cert cOff).toBytes ⋆
        (bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆
         bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := fperm% hm2
    exact ⟨_, hm3⟩

/-! ## 2. WP Soundness Proofs: `cpc_node_nat_lit`, `cpc_check_node_lit` -/

private theorem bv64_litBase_eq (ptr : BitVec 64) (ns ny nn np : BitVec 32)
    {poolOff litOff : Nat}
    (hp : poolOff = 64 + 16 * (ns.toNat + ny.toNat + nn.toNat))
    (hl : litOff = Wire.align8 (poolOff + 4 * np.toNat)) :
    ptr + ((((64#64 + ((BitVec.setWidth 64 ns + BitVec.setWidth 64 ny +
      BitVec.setWidth 64 nn) <<< (4 : Nat))) + (BitVec.setWidth 64 np <<< (2 : Nat))) + 7#64) &&&
      ~~~7#64) = ptr + BitVec.ofNat 64 litOff := by
  have hpEq : 64#64 + ((BitVec.setWidth 64 ns + BitVec.setWidth 64 ny +
      BitVec.setWidth 64 nn) <<< (4 : Nat)) = BitVec.ofNat 64 poolOff := by
    have h := bv64_hdr_off3_eq ns ny nn
    rw [hp]; exact h
  have hoff40 : poolOff < 2 ^ 40 := by
    rw [hp]
    exact Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add (Nat.add_lt_add ns.isLt ny.isLt) nn.isLt) (by decide)) 64) (by decide)
  have hlEq := bv64_align8_add_shl2 (n := np) hoff40
  dsimp only [i64, i32, Val] at hlEq
  rw [show (~~~(7#64 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 from rfl, hpEq]
  congr 1
  rw [hl]
  exact hlEq

private theorem bv32_pos_of_ne_zero {x : BitVec 32} (h : x ≠ 0#32) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

private theorem wp_load_i32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} {m : Mem 64} {v : BitVec 32}
    (hl : loadVal m i32 a.val = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  ⟨v, hl, hk⟩

private theorem loadVal_i32_at {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (off : Nat) {v : BitVec 32} (hlen : off + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (heq : (bs.drop off).take 4 = Int.toBytes 4 v.toInt) (hm : (bytes a bs ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 off) = some v := by
  rw [bytes_slice a bs off 4 hlen hfit, heq, sep_assoc] at hm
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm (by decide)

private theorem ld_node_a0 {isCert : Bool} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hnid : nid < rawNodeBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    loadVal m i32 (rawNodeAddr in0Ptr certPtr in0 cert nid) =
      some (rawNodeRec in0 cert nid).a0 := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid hm
  rw [bytes_prefix _ _ 4 (by rw [CpcNodeRec.toBytes_length]; decide)
    (by rw [CpcNodeRec.toBytes_length]; decide), CpcNodeRec.slice_a0, sep_assoc] at hmN
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hmN (by decide)

private theorem ld_node {isCert : Bool} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64} (off : Nat) {v : BitVec 32}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hnid : nid < rawNodeBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) (hoff : off + 4 ≤ 16)
    (hs : ((rawNodeRec in0 cert nid).toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) :
    loadVal m i32 (rawNodeAddr in0Ptr certPtr in0 cert nid + BitVec.ofNat 64 off) = some v := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid hm
  exact loadVal_i32_at off (by rw [CpcNodeRec.toBytes_length]; exact hoff)
    (by rw [CpcNodeRec.toBytes_length]; decide) hs hmN

private theorem ld_prob {isCert : Bool} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (off : Nat) {v : BitVec 32}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) (hoff : off + 4 ≤ 64)
    (hs : ((probHdrAt in0).toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) :
    loadVal m i32 (in0Ptr + BitVec.ofNat 64 off) = some v :=
  loadVal_i32_at off (by rw [CpcProbHdr.toBytes_length]; exact hoff)
    (by rw [CpcProbHdr.toBytes_length]; decide) hs
    (bytes_focus_probHdr hdag.1.1 (len_le_pow64 hdag.2.1) (cpcBufs_in0 hm))

private theorem ld_cert {isCert : Bool} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (off : Nat) {v : BitVec 32}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hisC : isCert = true)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) (hoff : off + 4 ≤ 64)
    (hs : ((certHdrAt cert).toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) :
    loadVal m i32 (certPtr + BitVec.ofNat 64 off) = some v := by
  subst hisC
  have hcB := hdag.2.2; simp only [↓reduceIte] at hcB
  exact loadVal_i32_at off (by rw [CpcCertHdr.toBytes_length]; exact hoff)
    (by rw [CpcCertHdr.toBytes_length]; decide) hs
    (bytes_focus_certHdr hcB.1.1 (len_le_pow64 hcB.2.1) (cpcBufs_cert rfl hm))

public theorem cpc_node_nat_lit_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) :
    ∀ xs m Q X, cpcNodeNatLitSpec xs m Q X → Func.wp Γ cpc_node_nat_lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hdag, hnid, hnodeOk, hm, hQ⟩
  dsimp only [Func.wp, cpc_node_nat_lit_body]
  c0_hfast_nogrp_nobound
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hnid, hm, ?_⟩
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (ld_node 8 hdag hnid hm (by decide) (CpcNodeRec.slice_op_ar _))
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (ld_node 8 hdag hnid hm (by decide) (CpcNodeRec.slice_op_ar _))
  c0_hfast_nogrp_nobound
  · have hne : ((rawNodeRec in0 cert nid.toNat).op_ar >>> 16) ≠ 4#32 := by assumption
    simp only [rawNodeNatLitCode, bne_iff_ne.mpr hne, Bool.true_or, ↓reduceIte] at hQ; exact hQ
  · have hne : ((rawNodeRec in0 cert nid.toNat).op_ar &&& 0xFFFF#32) ≠ 0x0004#32 := by assumption
    simp only [rawNodeNatLitCode, bne_iff_ne.mpr hne, Bool.or_true, ↓reduceIte] at hQ; exact hQ
  · have har4 : ((rawNodeRec in0 cert nid.toNat).op_ar >>> 16) = 4#32 := by assumption
    have hop4 : ((rawNodeRec in0 cert nid.toNat).op_ar &&& 0xFFFF#32) = 0x0004#32 := by assumption
    apply wp_load_i32 (ld_node 4 hdag hnid hm (by decide) (CpcNodeRec.slice_a1 _))
    c0_hfast_nogrp_nobound
    · have ha1 : (rawNodeRec in0 cert nid.toNat).a1 = 0#32 := by assumption
      simp only [rawNodeNatLitCode, har4, hop4, bne_self_eq_false, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, ha1] at hQ; exact hQ
    · have ha1_0 : (rawNodeRec in0 cert nid.toNat).a1 ≠ 0#32 := by assumption
      apply wp_load_i32 (ld_node 4 hdag hnid hm (by decide) (CpcNodeRec.slice_a1 _))
      c0_hfast_nogrp_nobound
      · have hgt : 1 < (rawNodeRec in0 cert nid.toNat).a1.toNat := by assumption
        simp only [rawNodeNatLitCode, har4, hop4, bne_self_eq_false, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte, ha1_0, hgt] at hQ; exact hQ
      · have ha1_gt1 : ¬ 1 < (rawNodeRec in0 cert nid.toNat).a1.toNat := by assumption
        have ha1_eq1 : (rawNodeRec in0 cert nid.toNat).a1 = 1#32 :=
          BitVec.eq_of_toNat_eq (Nat.le_antisymm (Nat.le_of_not_lt ha1_gt1)
            (bv32_pos_of_ne_zero ha1_0))
        simp only [rawNodeNatLitCode, har4, hop4, bne_self_eq_false, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte, ha1_0, ha1_gt1] at hQ
        refine wp_join_same (ts := [i64])
          (fun p =>
            p.1 = if nid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
              in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
            else
              certPtr + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff)
          (fun _j p hlb => ?_) (fun _j hJ => ?_)
        · rcases p with ⟨litBase, ⟨⟩⟩; dsimp only at hlb
          apply wp_load_i32 (ld_node_a0 hdag hnid hm)
          fsteps_straight
          have hlitW : ∃ base bs litOff Rbuf,
              litBase = base + BitVec.ofNat 64 litOff ∧
              base.toNat + bs.length < 2 ^ 64 ∧
              litOff + 8 * (rawNodeRec in0 cert nid.toNat).a0.toNat + 8 ≤ bs.length ∧
              (bytes base bs ⋆ Rbuf) m ∧
              (if nid.toNat < (probHdrAt in0).toWire.nNodes.toNat then
                u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff
                  (rawNodeRec in0 cert nid.toNat).a0.toNat
              else
                u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff
                  (rawNodeRec in0 cert nid.toNat).a0.toNat) =
              u64AtByteOff bs litOff (rawNodeRec in0 cert nid.toNat).a0.toNat := by
            by_cases hltN : nid.toNat < (probHdrAt in0).toWire.nNodes.toNat
            · simp only [hltN, ↓reduceIte] at hlb ⊢
              rw [decide_eq_false (Nat.not_le.mpr hltN)] at hnodeOk
              exact ⟨in0Ptr, in0, (probHdrAt in0).toWire.layout.litOff, _, hlb, hdag.2.1,
                lit_elem_le (hnodeOk har4 hop4 ha1_eq1) (prob_lit_le_len hdag.1),
                cpcBufs_in0 hm, rfl⟩
            · simp only [hltN, ↓reduceIte] at hlb ⊢
              have hgeN := Nat.le_of_not_lt hltN
              have hisCert : isCert = true := by
                cases isCert with
                | true => rfl
                | false =>
                  simp only [rawNodeBound, Bool.false_eq_true, ↓reduceIte] at hnid
                  exact absurd hnid hltN
              subst hisCert
              rw [decide_eq_true hgeN] at hnodeOk
              have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
              exact ⟨certPtr, cert, (certHdrAt cert).toWire.layout.litXOff, _, hlb,
                hcertB.2.1, lit_elem_le (hnodeOk har4 hop4 ha1_eq1) (cert_lit_le_len hcertB.1),
                cpcBufs_cert rfl hm, rfl⟩
          rcases hlitW with ⟨base, bs, litOff, Rbuf, hlb', hfit', hlen', hmBuf, hvEq⟩
          rw [hvEq] at hQ
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
          refine ⟨base, bs, litOff, Rbuf, hlb', hfit',
            by rw [bv32_setWidth64_toNat]; exact hlen', hmBuf, ?_⟩
          rw [bv32_setWidth64_toNat]
          c0_hfast_nobound
          · have hge : 0xFFFFFFFFFFFFFFFE ≤
                (u64AtByteOff bs litOff (rawNodeRec in0 cert nid.toNat).a0.toNat).toNat := by
              assumption
            simp only [hge, ↓reduceIte] at hQ; exact hQ
          · have hnge : ¬ 0xFFFFFFFFFFFFFFFE ≤
                (u64AtByteOff bs litOff (rawNodeRec in0 cert nid.toNat).a0.toNat).toNat := by
              assumption
            simp only [hnge, ↓reduceIte] at hQ; exact hQ
        · c0_hfast_nogrp_nobound
          apply wp_load_i32 (ld_prob 16 hdag hm (by decide) (CpcProbHdr.slice_n_nodes _))
          c0_hfast_nogrp_nobound
          · have hltN : nid.toNat < (probHdrAt in0).toWire.nNodes.toNat := by assumption
            apply wp_load_i32 (ld_prob 8 hdag hm (by decide) (CpcProbHdr.slice_n_sorts _))
            c0_hfast_nogrp_nobound
            apply wp_load_i32 (ld_prob 12 hdag hm (by decide) (CpcProbHdr.slice_n_syms _))
            c0_hfast_nogrp_nobound
            apply wp_load_i32 (ld_prob 16 hdag hm (by decide) (CpcProbHdr.slice_n_nodes _))
            c0_hfast_nogrp_nobound
            apply wp_load_i32 (ld_prob 20 hdag hm (by decide) (CpcProbHdr.slice_n_pool _))
            c0_hfast_nogrp_nobound
            apply hJ
            have hpb := probLayout_bounds hdag.1; dsimp only at hpb
            simp only [hltN, ↓reduceIte]
            exact bv64_litBase_eq in0Ptr (probHdrAt in0).n_sorts (probHdrAt in0).n_syms
              (probHdrAt in0).n_nodes (probHdrAt in0).n_pool hpb.2.2.2.1 hpb.2.2.2.2.2.2.1
          · have hnotLtN : ¬ nid.toNat < (probHdrAt in0).toWire.nNodes.toNat := by assumption
            have hisCert : isCert = true := by
              cases isCert with
              | true => rfl
              | false =>
                simp only [rawNodeBound, Bool.false_eq_true, ↓reduceIte] at hnid
                exact absurd hnid hnotLtN
            subst hisCert
            apply wp_load_i32 (ld_cert 8 hdag rfl hm (by decide) (CpcCertHdr.slice_n_sorts_x _))
            c0_hfast_nogrp_nobound
            apply wp_load_i32 (ld_cert 12 hdag rfl hm (by decide) (CpcCertHdr.slice_n_syms_x _))
            c0_hfast_nogrp_nobound
            apply wp_load_i32 (ld_cert 16 hdag rfl hm (by decide) (CpcCertHdr.slice_n_nodes_x _))
            c0_hfast_nogrp_nobound
            apply wp_load_i32 (ld_cert 20 hdag rfl hm (by decide) (CpcCertHdr.slice_n_pool_x _))
            c0_hfast_nogrp_nobound
            apply hJ
            have hcertB := hdag.2.2; simp only [↓reduceIte] at hcertB
            have hcb := certLayout_bounds hcertB.1; dsimp only at hcb
            simp only [hnotLtN, ↓reduceIte]
            exact bv64_litBase_eq certPtr (certHdrAt cert).n_sorts_x (certHdrAt cert).n_syms_x
              (certHdrAt cert).n_nodes_x (certHdrAt cert).n_pool_x hcb.2.2.2.1 hcb.2.2.2.2.2.2.1

private theorem top_limb_idx_toNat {a0 a1 : BitVec 32} (ha1 : 1 ≤ a1.toNat) :
    (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - (1 : Val i64)).toNat =
      a0.toNat + a1.toNat - 1 := by
  change (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - 1#64).toNat = _
  have hsumLt : a0.toNat + a1.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add a0.isLt a1.isLt) (by decide)
  have hsum : (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1).toNat = a0.toNat + a1.toNat := by
    rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact hsumLt),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [hsum, show (1#64 : BitVec 64).toNat = 1 from rfl]
    exact Nat.le_trans ha1 (Nat.le_add_left _ _))),
    hsum, show (1#64 : BitVec 64).toNat = 1 from rfl]

private theorem bv32_sum_le_of_not_lt {a0 a1 n : BitVec 32}
    (h : ¬ n.toNat % 2 ^ 64 < (a0.toNat + a1.toNat) % 2 ^ 64) :
    a0.toNat + a1.toNat ≤ n.toNat := by
  have h1 : n.toNat < 2 ^ 64 := Nat.lt_trans n.isLt (by decide)
  have h2 : a0.toNat + a1.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add a0.isLt a1.isLt) (by decide)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  exact Nat.le_of_not_lt h

private theorem bv_lit_a1_want {declSp : BitVec 64} {a1 : BitVec 32}
    (h1 : BitVec.setWidth 64 a1 =
      (BitVec.setWidth 64 (BitVec.setWidth 32 declSp) + 63#64) >>> 6) :
    a1.toNat = ((BitVec.setWidth 32 declSp).toNat + 63) / 64 := by
  have h2 := congrArg BitVec.toNat h1
  rw [bv32_setWidth64_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show 2 ^ 6 = 64 from rfl,
    bv64_add_toNat (by
      rw [bv32_setWidth64_toNat, show (63#64 : BitVec 64).toNat = 63 from rfl]
      exact Nat.lt_trans (Nat.add_lt_add_right (BitVec.setWidth 32 declSp).isLt 63) (by decide)),
    bv32_setWidth64_toNat] at h2
  exact h2

public theorem cpc_check_node_lit_wp (Γ : Env)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) :
    ∀ xs m Q X, cpcCheckNodeLitSpec xs m Q X →
      Func.wp Γ cpc_check_node_lit_body xs m Q X := by
  rintro ⟨litBase, nLit, op, declSp, a0, a1, ⟨⟩⟩ m Q X
    ⟨base, bs, litOff, R, hlb, hfit, hlen, hw1, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_check_node_lit_body]
  c0_hfast_nobound
  all_goals try exact herr0
  all_goals (have hsumLe : a0.toNat + a1.toNat ≤ nLit.toNat :=
    bv32_sum_le_of_not_lt (by assumption))
  · exact hQ 1#64 (Or.inr rfl) fun _ =>
      ⟨hsumLe, Or.inl ⟨by assumption, by assumption,
        Or.inl (congrArg BitVec.toNat (show a1 = 0#32 by assumption))⟩⟩
  · have ha1Pos : 1 ≤ a1.toNat := bv32_pos_of_ne_zero (by assumption)
    apply wp_call_of_spec
    dsimp only [vals, Arg.val]
    apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, ?_, hm, ?_⟩
    · rw [top_limb_idx_toNat ha1Pos]; exact lit_top_elem_le ha1Pos hsumLe hlen
    · rw [top_limb_idx_toNat ha1Pos]
      c0_hfast_nobound
      · exact hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨hsumLe, Or.inl ⟨by assumption, by assumption, Or.inr (by assumption)⟩⟩
      · exact herr0
  · have ha1Pos : 1 ≤ a1.toNat := bv32_pos_of_ne_zero (by assumption)
    apply wp_call_of_spec
    dsimp only [vals, Arg.val]
    apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, ?_, hm, ?_⟩
    · rw [top_limb_idx_toNat ha1Pos]; exact lit_top_elem_le ha1Pos hsumLe hlen
    · rw [top_limb_idx_toNat ha1Pos]
      c0_hfast_nobound
      · exact hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨hsumLe, Or.inr (Or.inl ⟨by assumption, by assumption, ha1Pos, by assumption⟩)⟩
      · exact herr0
  · have htag : (declSp >>> 32) = 3#64 := by assumption
    have ha1Want := bv_lit_a1_want (by assumption)
    have hrem0 : (BitVec.setWidth 32 declSp).toNat % 64 = 0 := by
      have h1 : (BitVec.setWidth 32 declSp) &&& 63#32 = 0#32 := by assumption
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_and, show (63#32 : BitVec 32).toNat = 63 from rfl,
        show (0#32 : BitVec 32).toNat = 0 from rfl,
        Nat.and_two_pow_sub_one_eq_mod _ 6] at h2
      exact h2
    exact hQ 1#64 (Or.inr rfl) fun _ =>
      ⟨hsumLe, Or.inr (Or.inr ⟨by assumption, htag, ha1Want, Or.inl hrem0⟩)⟩
  · have htag : (declSp >>> 32) = 3#64 := by assumption
    let w := (BitVec.setWidth 32 declSp).toNat
    have ha1Want := bv_lit_a1_want (by assumption)
    have ha1Pos : 1 ≤ a1.toNat :=
      ha1Want ▸ Nat.div_pos (Nat.add_le_add_right (hw1 htag) 63) (by decide)
    have hremEq : ((BitVec.setWidth 32 declSp) &&& 63#32).toNat = w % 64 := by
      rw [BitVec.toNat_and, show (63#32 : BitVec 32).toNat = 63 from rfl]
      exact Nat.and_two_pow_sub_one_eq_mod w 6
    apply wp_call_of_spec
    dsimp only [vals, Arg.val]
    apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, ?_, hm, ?_⟩
    · rw [top_limb_idx_toNat ha1Pos]; exact lit_top_elem_le ha1Pos hsumLe hlen
    · rw [top_limb_idx_toNat ha1Pos]
      c0_hfast_nobound
      · have hwModLt : w % 64 < 64 := Nat.mod_lt w (by decide)
        have hmod64 : ((BitVec.setWidth 32 declSp &&& 63#32).toNat % 2 ^ 64) % 64 = w % 64 := by
          rw [hremEq, Nat.mod_eq_of_lt (Nat.lt_trans hwModLt (by decide)), Nat.mod_eq_of_lt hwModLt]
        have hsh0 :
            (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)) >>> (w % 64) = 0#64 := by
          rw [← hmod64]; assumption
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨hsumLe, Or.inr (Or.inr ⟨by assumption, htag, ha1Want, Or.inr hsh0⟩)⟩
      · exact herr0

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
