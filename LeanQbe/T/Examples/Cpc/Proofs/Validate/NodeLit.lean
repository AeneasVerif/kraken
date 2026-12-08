/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Src.Header
public import LeanQbe.T.Examples.Cpc.Src.Validate
public import LeanQbe.T.Examples.Cpc.Spec.Validate
public import LeanQbe.T.Examples.Cpc.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.Proofs.Validate.SortSym
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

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

namespace LeanQbe.T.Examples.Cpc.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Src
open LeanQbe.T.Examples.Cpc.Src.Validate
open LeanQbe.T.Examples.Cpc.Spec.Validate
open scoped LeanQbe.T.FC

/-! ## 1. `RawNodeCtxUpTo` & `PROB` Closure Byte-Level Helpers -/

public theorem bv64_align8_add_shl2 {off : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : Val i64))) + (7 : Val i64)) &&&
      (0xFFFFFFFFFFFFFFF8 : Val i64) =
    BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) := by
  change ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = _
  have hn := n.isLt
  have hsum :
      (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)).toNat = off + 4 * n.toNat := by
    rw [bv32_sw64_shl2_eq, bv64_add_toNat (by
      rw [bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
  have h7 : (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)).toNat + 7 < 2 ^ 64 := by
    rw [hsum]; omega
  rw [bv64_align8_eq h7, hsum]

public theorem rawNodeCtxUpTo_self_lt {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId) :
    selfId < rawNodeBound isCert in0 cert := by
  rcases hctx with ⟨_, _, _, hb⟩
  cases isCert <;> simp only [rawNodeBound, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> omega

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
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  cases isCert with
  | false =>
    dsimp only [rawLocalPoolLit, rawLocalPoolBase]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hin0Fit, hpb.2.2.2.2.1, ?_, by omega, hpb.2.2.2.2.2.2.1, by omega,
      fun hm => ⟨_, cpcBufs_in0 hm⟩⟩
    congr 1; congr 1; omega
  | true =>
    simp only [↓reduceIte] at hcertB
    rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf
    dsimp only at hcb
    dsimp only [rawLocalPoolLit, rawLocalPoolBase]
    simp only [↓reduceIte]
    refine ⟨hcertFit, hcb.2.2.2.2.1, ?_, by omega, hcb.2.2.2.2.2.2.1, by omega,
      fun hm => ⟨_, cpcBufs_cert rfl hm⟩⟩
    congr 1; congr 1; omega

public theorem rawSortPack_cert_irrel {in0 cert : List UInt8} {sid : Nat}
    (hsid : sid < (probHdrAt in0).toWire.nSorts.toNat) :
    rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat sid =
      rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat sid := by
  unfold rawSortPack rawSortRec
  simp [hsid]

public theorem rawNodeRec_cert_irrel {in0 cert : List UInt8} {nid : Nat}
    (hnid : nid < (probHdrAt in0).toWire.nNodes.toNat) :
    rawNodeRec in0 cert nid = rawNodeRec in0 [] nid := by
  unfold rawNodeRec
  simp [hnid]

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
  have hselfLt := rawNodeCtxUpTo_self_lt hctx
  refine ⟨Nat.lt_trans hcid hselfLt, ?_⟩
  rcases hctx with ⟨hdag, _, _, hb⟩
  cases isCert with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    rcases hdag with ⟨_, _, _, hcertNil⟩
    subst hcertNil
    have h1 := hb.2 cid hcid
    simpa [RawNodePrefixOk] using h1.1
  | true =>
    simp only [↓reduceIte] at hb
    rcases hb with ⟨hge, _, hNodesP, _, _, hNodesC⟩
    by_cases hltP : cid < (probHdrAt in0).toWire.nNodes.toNat
    · have h1 := (hNodesP cid hltP).1
      simp only [Nat.zero_add, rawSortBound, Bool.false_eq_true, ↓reduceIte] at h1
      rw [rawNodeRec_cert_irrel hltP]
      unfold rawSortBound; simp only [↓reduceIte]; omega
    · have h1 := (hNodesC (cid - (probHdrAt in0).toWire.nNodes.toNat) (by omega)).1
      have hidx : (probHdrAt in0).toWire.nNodes.toNat +
          (cid - (probHdrAt in0).toWire.nNodes.toNat) = cid := by omega
      simpa [hidx] using h1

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
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  have hnrEq := rawNodeRec_cert_irrel (cert := cert) hnid
  unfold RawNodeSymOk at hsymOk ⊢
  dsimp only [rawSymBound, rawLocalPoolLit] at hsymOk ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hsymOk ⊢
  rw [hnrEq, hdeclEq]
  rcases hsymOk with ⟨h1, h2, h3, ha0Sym, h4, h5⟩ |
    ⟨h1, h2, h3, h4, hsymLt, h5, h6, hplt, hargs⟩
  · have hyrEq : rawSymRec in0 cert (rawNodeRec in0 [] nid).a0.toNat =
        rawSymRec in0 [] (rawNodeRec in0 [] nid).a0.toNat := by
      unfold rawSymRec; simp [ha0Sym]
    have hsymRow := hSymsP (rawNodeRec in0 [] nid).a0.toNat ha0Sym
    rw [hpb.2.1, Nat.zero_add,
      show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat +
          16 * (rawNodeRec in0 [] nid).a0.toNat =
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + (rawNodeRec in0 [] nid).a0.toNat)
        by omega] at hsymRow
    have hretLt : (rawSymRec in0 [] (rawNodeRec in0 [] nid).a0.toNat).ret_sort.toNat <
        (probHdrAt in0).toWire.nSorts.toNat := by
      unfold rawSymRec; simp only [ha0Sym, ↓reduceIte]; exact hsymRow.2.2.1
    refine Or.inl ⟨h1, h2, h3, ha0Sym, ?_, ?_⟩
    · rw [hyrEq]; exact h4
    · rw [hyrEq, rawSortPack_cert_irrel hretLt]; exact h5
  · have ⟨symId, hsymId⟩ :
        ∃ x, u32AtBytes in0
          ((probHdrAt in0).toWire.layout.poolOff / 4 + (rawNodeRec in0 [] nid).a0.toNat) = x :=
      ⟨_, rfl⟩
    rw [hsymId] at hsymLt h5 h6 hargs ⊢
    have hyrEq : rawSymRec in0 cert symId = rawSymRec in0 [] symId := by
      unfold rawSymRec; simp only [hsymLt, ↓reduceIte]
    have hpsEq : rawSymPoolSlice in0 cert symId = rawSymPoolSlice in0 [] symId := by
      unfold rawSymPoolSlice; simp only [hsymLt, ↓reduceIte]
    have hsymRow := hSymsP symId hsymLt
    dsimp only [RawOneSymOk] at hsymRow
    rw [hpb.2.1, Nat.zero_add,
      show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat + 16 * symId =
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId) by omega] at hsymRow
    have hretLt : (rawSymRec in0 [] symId).ret_sort.toNat <
        (probHdrAt in0).toWire.nSorts.toNat := by
      unfold rawSymRec; simp only [hsymLt, ↓reduceIte]; exact hsymRow.2.2.1
    refine Or.inr ⟨h1, h2, h3, h4, hsymLt, ?_, ?_, hplt, ?_⟩
    · rw [hyrEq]; exact h5
    · rw [hyrEq, rawSortPack_cert_irrel hretLt]; exact h6
    · intro j hj
      have hcidLt := hplt j hj
      have hdomLt : u32AtBytes in0
          ((probHdrAt in0).toWire.layout.poolOff / 4 +
            (rawSymRec in0 [] symId).arg_pool_off.toNat + j) <
          (probHdrAt in0).toWire.nSorts.toNat := by
        have hp := hsymRow.2.2.2.2 j (by
          unfold rawSymRec at h5; simp only [hsymLt, ↓reduceIte] at h5; omega)
        unfold rawSymRec; simp only [hsymLt, ↓reduceIte]
        exact hp
      have hps0 : rawSymPoolSlice in0 [] symId = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
        unfold rawSymPoolSlice; simp only [hsymLt, ↓reduceIte]
      rw [hyrEq, hpsEq, hps0]
      have hjOld := hargs j hj
      rw [hps0] at hjOld
      rw [hspChild _ hcidLt, rawSortPack_cert_irrel hdomLt]
      exact hjOld

private theorem rawOpCoreOk_cert_irrel {in0 : List UInt8} (cert : List UInt8)
    {children : List Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hsp : ∀ c ∈ children, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hok : RawOpCoreOk in0 [] children op declSp) :
    RawOpCoreOk in0 cert children op declSp := by
  dsimp only [RawOpCoreOk] at hok ⊢
  rcases hok with h | ⟨h1, c0, hch, h2, h3⟩ | ⟨h1, h2, h3, hall⟩ |
    ⟨h1, c0, c1, hch, h2, h3, h4⟩ | ⟨h1, h2, h3, c0, rest, hch, hall⟩ |
    ⟨h1, c0, c1, c2, hch, h2, h3, h4⟩ | ⟨h1, c0, hch, h2⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h1, c0, hch, h2, ?_⟩)
    rw [hsp c0 (by simp [hch])]; exact h3
  · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, fun c hc => ?_⟩))
    rw [hsp c hc]; exact hall c hc
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, c0, c1, hch, h2, ?_, ?_⟩)))
    · rw [hsp c0 (by simp [hch])]; exact h3
    · rw [hsp c1 (by simp [hch])]; exact h4
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, h2, h3, c0, rest, hch, fun c hc => ?_⟩))))
    rw [hsp c hc, hsp c0 (by simp [hch])]; exact hall c hc
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, c0, c1, c2, hch, ?_, ?_, ?_⟩)))))
    · rw [hsp c0 (by simp [hch])]; exact h2
    · rw [hsp c2 (by simp [hch]), hsp c1 (by simp [hch])]; exact h3
    · rw [hsp c1 (by simp [hch])]; exact h4
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, c0, hch, ?_⟩)))))
    rw [hsp c0 (by simp [hch])]; exact h2

private theorem rawOpIntOk_cert_irrel {in0 : List UInt8} (cert : List UInt8)
    {children : List Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hsp : ∀ c ∈ children, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hok : RawOpIntOk in0 [] children op declSp) :
    RawOpIntOk in0 cert children op declSp := by
  dsimp only [RawOpIntOk] at hok ⊢
  rcases hok with ⟨h1, c0, hch, h2, h3⟩ | ⟨h1, c0, hch, h2, h3⟩ |
    ⟨h1, h2, h3, hall⟩ | ⟨h1, h2, c0, c1, hch, h3, h4, h5⟩ | ⟨h1, h2, c0, c1, hch, h3, h4, h5⟩
  · refine Or.inl ⟨h1, c0, hch, h2, ?_⟩
    rw [hsp c0 (by simp [hch])]; exact h3
  · refine Or.inr (Or.inl ⟨h1, c0, hch, h2, ?_⟩)
    rw [hsp c0 (by simp [hch])]; exact h3
  · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, fun c hc => ?_⟩))
    rw [hsp c hc]; exact hall c hc
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, c0, c1, hch, h3, ?_, ?_⟩)))
    · rw [hsp c0 (by simp [hch])]; exact h4
    · rw [hsp c1 (by simp [hch])]; exact h5
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, c0, c1, hch, h3, ?_, ?_⟩)))
    · rw [hsp c0 (by simp [hch])]; exact h4
    · rw [hsp c1 (by simp [hch])]; exact h5

private theorem rawOpBvIdxOk_cert_irrel {in0 : List UInt8} (cert : List UInt8)
    {children : List Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hsp : ∀ c ∈ children, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hnat : ∀ c ∈ children, rawNodeNatLitCode in0 cert c = rawNodeNatLitCode in0 [] c)
    (hok : RawOpBvIdxOk in0 [] children op declSp) :
    RawOpBvIdxOk in0 cert children op declSp := by
  dsimp only [RawOpBvIdxOk] at hok ⊢
  rcases hok with
    ⟨h1, cHi, cLo, cBv, hch, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, cW, cInt, hch, h2, h3, h4, h5, h6⟩ |
    ⟨h1, cK, cBv, hch, h2, h3, h4, h5, h6⟩ |
    ⟨h1, cK, cBv, hch, h2, h3, h4, h5, h6, h7⟩ |
    ⟨h1, cK, cBv, hch, h2, h3, h4, h5⟩
  · have eHi := hsp cHi (by rw [hch]; simp)
    have eLo := hsp cLo (by rw [hch]; simp)
    have eBv := hsp cBv (by rw [hch]; simp)
    have nHi := hnat cHi (by rw [hch]; simp)
    have nLo := hnat cLo (by rw [hch]; simp)
    exact Or.inl ⟨h1, cHi, cLo, cBv, hch,
      by rw [eHi]; exact h2, by rw [eLo]; exact h3, by rw [eBv]; exact h4,
      by rw [nLo, nHi]; exact h5, by rw [nHi, eBv]; exact h6, by rw [nHi, nLo]; exact h7⟩
  · have eW := hsp cW (by rw [hch]; simp)
    have eI := hsp cInt (by rw [hch]; simp)
    have nW := hnat cW (by rw [hch]; simp)
    exact Or.inr (Or.inl ⟨h1, cW, cInt, hch,
      by rw [eW]; exact h2, by rw [eI]; exact h3,
      by rw [nW]; exact h4, by rw [nW]; exact h5, by rw [nW]; exact h6⟩)
  · have eK := hsp cK (by rw [hch]; simp)
    have eB := hsp cBv (by rw [hch]; simp)
    have nK := hnat cK (by rw [hch]; simp)
    exact Or.inr (Or.inr (Or.inl ⟨h1, cK, cBv, hch,
      by rw [eK]; exact h2, by rw [eB]; exact h3,
      by rw [nK]; exact h4, by rw [eB, nK]; exact h5, by rw [eB, nK]; exact h6⟩))
  · have eK := hsp cK (by rw [hch]; simp)
    have eB := hsp cBv (by rw [hch]; simp)
    have nK := hnat cK (by rw [hch]; simp)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, cK, cBv, hch,
      by rw [eK]; exact h2, by rw [eB]; exact h3,
      by rw [nK]; exact h4, by rw [nK]; exact h5,
      by rw [eB, nK]; exact h6, by rw [eB, nK]; exact h7⟩)))
  · have eK := hsp cK (by rw [hch]; simp)
    have eB := hsp cBv (by rw [hch]; simp)
    have nK := hnat cK (by rw [hch]; simp)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, cK, cBv, hch,
      by rw [eK]; exact h2, by rw [eB]; exact h3,
      by rw [nK]; exact h4, by rw [eB]; exact h5⟩)))

private theorem rawOpBvSimpleOk_cert_irrel {in0 : List UInt8} (cert : List UInt8)
    {children : List Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hsp : ∀ c ∈ children, rawNodeSpack in0 cert c = rawNodeSpack in0 [] c)
    (hok : RawOpBvSimpleOk in0 [] children op declSp) :
    RawOpBvSimpleOk in0 cert children op declSp := by
  dsimp only [RawOpBvSimpleOk] at hok ⊢
  rcases hok with ⟨c0, rest, hch, hbv0, hsub⟩
  have e0 := hsp c0 (by rw [hch]; simp)
  refine ⟨c0, rest, hch, by rw [e0]; exact hbv0, ?_⟩
  rcases hsub with ⟨h1, h2, h3⟩ | h | h | ⟨h1, h2, h3, hall⟩ |
    ⟨h1, c1, hr, h2, h3⟩ | ⟨h1, c1, hr, h2, h3⟩ |
    ⟨h1, h2, hbvAll, htw1, htw2, hdecl⟩ | ⟨h1, h2, c1, hr, h3, h4⟩
  · exact Or.inl ⟨h1, h2, by rw [e0]; exact h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by rw [e0]; exact h3, fun c hc => ?_⟩)))
    rw [hsp c hc, e0]; exact hall c hc
  · have e1 := hsp c1 (by rw [hch, hr]; simp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, c1, hr, by rw [e0]; exact h2, by rw [e1, e0]; exact h3⟩))))
  · have e1 := hsp c1 (by rw [hch, hr]; simp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, c1, hr, h2, by rw [e1, e0]; exact h3⟩)))))
  · have hmapEq :
        (List.map (fun c => (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat) children) =
        (List.map (fun c => (BitVec.setWidth 32 (rawNodeSpack in0 [] c)).toNat) children) :=
      List.map_congr_left fun c hc => by rw [hsp c hc]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, h2, fun c hc => by rw [hsp c hc]; exact hbvAll c hc, ?_⟩))))))
    rw [hmapEq]
    exact ⟨htw1, htw2, hdecl⟩
  · have e1 := hsp c1 (by rw [hch, hr]; simp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h1, h2, c1, hr, h3, by rw [e1, e0]; exact h4⟩))))))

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
    have hcP : c < (probHdrAt in0).toWire.nNodes.toNat := Nat.lt_trans hc hnid
    have hcs := (hNodesP c hcP).1
    simp only [Nat.zero_add, rawSortBound, Bool.false_eq_true, ↓reduceIte] at hcs
    exact rawNodeSpack_cert_irrel hcP hcs
  have hnatChild : ∀ c < nid, rawNodeNatLitCode in0 cert c = rawNodeNatLitCode in0 [] c :=
    fun c hc => rawNodeNatLitCode_cert_irrel (Nat.lt_trans hc hnid)
  unfold RawOneNodeOk at hok ⊢
  dsimp only [rawSortBound, rawLocalPoolLit] at hok ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
  rcases hok with ⟨hsortLt, harLe6, hkind⟩
  have hdeclEq :
      rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 [] nid).sort_id.toNat =
      rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 [] nid).sort_id.toNat :=
    rawSortPack_cert_irrel hsortLt
  refine ⟨by rw [hnrEq]; exact hsortLt, by rw [hnrEq]; exact harLe6, ?_⟩
  rcases hkind with ⟨harSym, hsymOk⟩ | ⟨harLit, hlitOk⟩ | ⟨harOp, hfr, hopOk⟩
  · exact Or.inl ⟨by rw [hnrEq]; exact harSym,
      rawNodeSymOk_false_cert_irrel cert hpf hnid hSymsP hspChild hdeclEq hsymOk⟩
  · refine Or.inr (Or.inl ⟨by rw [hnrEq]; exact harLit, ?_⟩)
    rw [hnrEq, hdeclEq]; exact hlitOk
  · have hfrCert : RawOpFramedAt false in0 cert nid := by
      unfold RawOpFramedAt
      simp only [rawSortBound, rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte]
      rw [hnrEq]
      exact ⟨hsortLt, harOp, hfr⟩
    have hchLt : ∀ c ∈ rawOpChildren in0 ((probHdrAt in0).toWire.layout.poolOff / 4)
        (rawNodeRec in0 [] nid), c < nid := by
      have h1 := rawOpFramed_children_lt hfrCert
      dsimp only [rawLocalPoolLit] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rwa [hnrEq] at h1
    refine Or.inr (Or.inr ⟨by rw [hnrEq]; exact harOp, by rw [hnrEq]; exact hfr, ?_⟩)
    rw [hnrEq, hdeclEq]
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
  rcases hctx with ⟨hdag, _, hSymsP, hb⟩
  cases isCert with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    rcases hdag with ⟨_, _, _, hcertNil⟩
    subst hcertNil
    have hltP : cid < (probHdrAt in0).toWire.nNodes.toNat := Nat.lt_trans hcid hb.1
    have hdec : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ cid) = false :=
      decide_eq_false (Nat.not_le.mpr hltP)
    rw [hdec]
    simpa [RawNodePrefixOk] using hb.2 cid hcid
  | true =>
    simp only [↓reduceIte] at hb
    rcases hb with ⟨hge, _, hNodesP, _, _, hNodesC⟩
    by_cases hleP : (probHdrAt in0).toWire.nNodes.toNat ≤ cid
    · rw [decide_eq_true hleP]
      have h1 := hNodesC (cid - (probHdrAt in0).toWire.nNodes.toNat) (by omega)
      have hidx : (probHdrAt in0).toWire.nNodes.toNat +
          (cid - (probHdrAt in0).toWire.nNodes.toNat) = cid := by omega
      simpa [RawNodePrefixOk, hidx] using h1
    · rw [decide_eq_false hleP]
      have hltP : cid < (probHdrAt in0).toWire.nNodes.toNat := Nat.lt_of_not_le hleP
      have hok0 : RawOneNodeOk false in0 [] cid := by
        simpa [RawNodePrefixOk] using hNodesP cid hltP
      exact rawOneNodeOk_false_cert_irrel cert hdag.1 hltP hSymsP hNodesP hok0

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
  rcases hctx with ⟨hdag, _, hSymsP, hb⟩
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  have hpb := probLayout_bounds hpf
  dsimp only at hpb
  by_cases hltP : symId < (probHdrAt in0).toWire.nSyms.toNat
  · have hdec : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = false :=
      decide_eq_false (Nat.not_le.mpr hltP)
    have hrow := hSymsP symId hltP
    dsimp only [RawOneSymOk] at hrow
    rw [hpb.2.1, Nat.zero_add,
      show 64 + 16 * (probHdrAt in0).toWire.nSorts.toNat + 16 * symId =
        64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId) by omega] at hrow
    have hyr : rawSymRec in0 cert symId =
        symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)) := by
      unfold rawSymRec; simp [hltP]
    have hps : rawSymPoolSlice in0 cert symId = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
      unfold rawSymPoolSlice; simp [hltP]
    have hsbGe : (probHdrAt in0).toWire.nSorts.toNat ≤ rawSortBound isCert in0 cert := by
      cases isCert <;> simp [rawSortBound]
    dsimp only
    rw [hdec, hyr, hps]
    dsimp only [rawLocalPoolBase]
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨fun h => False.elim h, trivial, by congr 1; congr 1; omega, hpb.2.2.2.2.1,
      Nat.lt_of_lt_of_le hrow.2.2.1 hsbGe, by have := hrow.2.2.2.1; omega,
      fun j hj => Nat.lt_of_lt_of_le (hrow.2.2.2.2 j hj) hsbGe, ?_⟩
    intro R m hm
    let relOff := 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)
    have hrelB : relOff + 16 ≤ (in0.drop 64).length := by
      simp only [List.length_drop, relOff]; omega
    have hm0 := bytes_focus_probHdr hpf.1 (by omega) (cpcBufs_in0 hm)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := by
      framecalc using hm0
    have hm2 := bytes_focus_symRec (off := relOff) hrelB
      (by simp only [List.length_drop]; omega) hm1
    rw [symRecAt_drop 64 relOff, ptr_add_ofNat_assoc in0Ptr 64 relOff] at hm2
    have hA : rawSymAddr in0Ptr certPtr in0 cert symId =
        in0Ptr + BitVec.ofNat 64 (64 + relOff) := by
      unfold rawSymAddr; simp [hltP, relOff]
    rw [← hA] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (symRecAt in0 (64 + relOff)).toBytes ⋆
        (bytes (in0Ptr + 64#64) ((in0.drop 64).take relOff) ⋆
         bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (relOff + 16))
           ((in0.drop 64).drop (relOff + 16)) ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := by
      framecalc using hm2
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
    rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf
    dsimp only at hcb
    rcases hb with ⟨_, _, _, _, hSymsC, _⟩
    simp only [rawSymBound, ↓reduceIte] at hsym
    let kIdx := symId - (probHdrAt in0).toWire.nSyms.toNat
    have hrow := hSymsC kIdx (by dsimp only [kIdx]; omega)
    dsimp only [RawOneSymOk] at hrow
    rw [hcb.2.1,
      show 64 + 16 * (certHdrAt cert).toWire.nSortsX.toNat + 16 * kIdx =
        64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx) by omega] at hrow
    have hyr : rawSymRec in0 cert symId =
        symRecAt cert (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)) := by
      unfold rawSymRec; simp [hltP, kIdx]
    have hps : rawSymPoolSlice in0 cert symId =
        (cert, (certHdrAt cert).toWire.layout.poolXOff) := by
      unfold rawSymPoolSlice; simp [hltP]
    dsimp only
    rw [hdec, hyr, hps]
    dsimp only [rawLocalPoolBase, rawSortBound]
    simp only [ite_true]
    refine ⟨fun _ => trivial, trivial, by congr 1; congr 1; omega, hcb.2.2.2.2.1,
      hrow.2.2.1, by have := hrow.2.2.2.1; omega,
      fun j hj => hrow.2.2.2.2 j hj, ?_⟩
    intro R m hm
    let cOff := 64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)
    have hoffB : cOff + 16 ≤ cert.length := by dsimp only [cOff, kIdx]; omega
    have hm0 := bytes_focus_probHdr hpf.1 (by omega) (cpcBufs_in0 hm)
    simp only [↓reduceIte] at hm0
    have hm1 : (bytes certPtr cert ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
      framecalc using hm0
    have hm2 := bytes_focus_symRec (off := cOff) hoffB (by omega) hm1
    have hA : rawSymAddr in0Ptr certPtr in0 cert symId = certPtr + BitVec.ofNat 64 cOff := by
      unfold rawSymAddr; simp [hltP, cOff, kIdx]
    rw [← hA] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (symRecAt cert cOff).toBytes ⋆
        (bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆
         bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
      framecalc using hm2
    exact ⟨_, hm3⟩

/-! ## 2. WP Soundness Proofs: `cpc_node_nat_lit`, `cpc_check_node_lit`, `cpc_check_sym_app_args`,
`cpc_check_node_lit` -/

public theorem cpc_node_nat_lit_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) :
    ∀ xs m Q X, cpcNodeNatLitSpec xs m Q X → Func.wp Γ cpc_node_nat_lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨isCert, in0, cert, R, hdag, hnid, hnodeOk, hm, hQ⟩
  unfold Func.wp cpc_node_nat_lit_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hAddr
      refine ⟨isCert, in0, cert, R, hdag, hnid, hm, ?_⟩
      obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hnid hm
      have hhm : CtxBox ((cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) := hm
      clear hm
      by_cases har4 : ((rawNodeRec in0 cert nid.toNat).op_ar >>> 16) = 4#32
      · by_cases hop4 : ((rawNodeRec in0 cert nid.toNat).op_ar &&& 0xFFFF#32) = 0x0004#32
        · by_cases ha1_0 : (rawNodeRec in0 cert nid.toNat).a1 = 0#32
          · unfold rawNodeNatLitCode at hQ
            simp only [har4, hop4, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
              ↓reduceIte, ha1_0] at hQ
            sym => fsteps
          · by_cases ha1_gt1 : 1 < (rawNodeRec in0 cert nid.toNat).a1.toNat
            · unfold rawNodeNatLitCode at hQ
              simp only [har4, hop4, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
                ↓reduceIte, ha1_0, ha1_gt1] at hQ
              sym => fsteps
            · have ha1_eq1 : (rawNodeRec in0 cert nid.toNat).a1 = 1#32 := by
                have : (rawNodeRec in0 cert nid.toNat).a1.toNat ≠ 0 :=
                  fun h => ha1_0 (BitVec.eq_of_toNat_eq h)
                exact BitVec.eq_of_toNat_eq (by change _ = 1; omega)
              unfold rawNodeNatLitCode at hQ
              simp only [har4, hop4, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
                ↓reduceIte, ha1_0, ha1_gt1] at hQ
              by_cases hltN : nid.toNat < (probHdrAt in0).toWire.nNodes.toNat
              · simp only [hltN, ↓reduceIte] at hQ
                have hdecF : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat) = false :=
                  decide_eq_false (Nat.not_le.mpr hltN)
                rw [hdecF] at hnodeOk
                have ha0Lt : (rawNodeRec in0 cert nid.toNat).a0.toNat + 1 ≤
                    (probHdrAt in0).toWire.nLit.toNat := by
                  rcases hnodeOk.2.2 with ⟨h56, _⟩ | ⟨_, hlitOk⟩ | ⟨h3, _, _⟩
                  · rcases h56 with h5 | h6 <;> rw [har4] at * <;>
                      exact absurd (by assumption) (by decide)
                  · have h1 := hlitOk.1
                    dsimp only [rawLocalPoolLit] at h1
                    rw [ha1_eq1] at h1
                    exact h1
                  · rw [har4] at h3; simp at h3
                rcases hdag with ⟨hpf, hin0Fit, _⟩
                have hpb := probLayout_bounds hpf
                dsimp only at hpb
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_same (ts := [i64])
                      (fun (litBase, ()) =>
                        litBase = in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff)
                      (fun _j (litBase, ()) hlb => ?_) (fun _j hJ => ?_)
                    · sym =>
                        fsteps
                        ftactic =>
                          clear hmBoth Rboth
                          apply wp_call_of_spec
                          dsimp only [vals, Arg.val]
                          apply hRd64
                          refine ⟨in0Ptr, in0, (probHdrAt in0).toWire.layout.litOff,
                            if isCert then bytes certPtr cert ⋆ R else R,
                            hlb, hin0Fit, ?_, cpcBufs_in0 hhm.elim, ?_⟩
                          · rw [bv32_setWidth64_toNat]; omega
                          · rw [bv32_setWidth64_toNat]
                            by_cases hbig : 0xFFFFFFFFFFFFFFFE ≤
                                (u64AtByteOff in0 (probHdrAt in0).toWire.layout.litOff
                                  (rawNodeRec in0 cert nid.toNat).a0.toNat).toNat
                            · simp only [hbig, ↓reduceIte] at hQ
                              sym => fsteps
                            · simp only [hbig, ↓reduceIte] at hQ
                              sym => fsteps
                    · have hnnEq : (probHdrAt in0).toWire.nNodes.toNat =
                          (probHdrAt in0).n_nodes.toNat := rfl
                      have hltN' : nid.toNat < (probHdrAt in0).n_nodes.toNat := by
                        rwa [← hnnEq]
                      sym =>
                        fsteps
                        tactic =>
                          have hpEq :
                              (64 : Val i64) +
                                ((BitVec.setWidth 64 (probHdrAt in0).n_sorts +
                                  BitVec.setWidth 64 (probHdrAt in0).n_syms +
                                  BitVec.setWidth 64 (probHdrAt in0).n_nodes) <<<
                                  (4 : Val i64)) =
                              BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff := by
                            rw [bv64_hdr_off3_eq, hpb.2.2.2.1]; rfl
                          have hlEq := bv64_align8_add_shl2
                            (off := (probHdrAt in0).toWire.layout.poolOff)
                            (n := (probHdrAt in0).n_pool)
                            (by
                              have : (probHdrAt in0).toWire.nSorts.toNat < 2 ^ 32 :=
                                (probHdrAt in0).n_sorts.isLt
                              have : (probHdrAt in0).toWire.nSyms.toNat < 2 ^ 32 :=
                                (probHdrAt in0).n_syms.isLt
                              have : (probHdrAt in0).toWire.nNodes.toNat < 2 ^ 32 :=
                                (probHdrAt in0).n_nodes.isLt
                              omega)
                          dsimp only [i64, i32, Val] at hpEq hlEq ⊢
                          simp only [BitVec.shiftLeft_eq',
                            show (OfNat.ofNat 4 : BitVec 64).toNat = 4 from rfl,
                            show (OfNat.ofNat 2 : BitVec 64).toNat = 2 from rfl,
                            show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
                            show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl,
                            show (0xFFFFFFFFFFFFFFF8 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
                            show (~~~(7#64 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 from rfl]
                            at hpEq hlEq ⊢
                          change _ = in0Ptr +
                            BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
                          congr 1
                          have hnpEq : (probHdrAt in0).n_pool.toNat =
                              (probHdrAt in0).toWire.nPool.toNat := rfl
                          rw [hpEq, hlEq, hnpEq, hpb.2.2.2.2.2.2.1]
              · simp only [hltN, ↓reduceIte] at hQ
                have hgeN : (probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat :=
                  Nat.le_of_not_lt hltN
                have hisCert : isCert = true := by
                  cases isCert with
                  | true => rfl
                  | false =>
                    simp only [rawNodeBound, Bool.false_eq_true, ↓reduceIte] at hnid
                    exact absurd hnid hltN
                subst hisCert
                have hdecT : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat) = true :=
                  decide_eq_true hgeN
                rw [hdecT] at hnodeOk
                have ha0Lt : (rawNodeRec in0 cert nid.toNat).a0.toNat + 1 ≤
                    (certHdrAt cert).toWire.nLitX.toNat := by
                  rcases hnodeOk.2.2 with ⟨h56, _⟩ | ⟨_, hlitOk⟩ | ⟨h3, _, _⟩
                  · rcases h56 with h5 | h6 <;> rw [har4] at * <;>
                      exact absurd (by assumption) (by decide)
                  · have h1 := hlitOk.1
                    dsimp only [rawLocalPoolLit] at h1
                    rw [ha1_eq1] at h1
                    exact h1
                  · rw [har4] at h3; simp at h3
                clear hmBoth Rboth
                obtain ⟨Rall, hmAll⟩ :=
                  focus_probHdr_certHdr_and_certNodeRec hdag hgeN hnid hhm.elim
                rcases hdag with ⟨_, _, hcertB⟩
                simp only [↓reduceIte] at hcertB
                rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
                have hcb := certLayout_bounds hcf
                dsimp only at hcb
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_same (ts := [i64])
                      (fun (litBase, ()) =>
                        litBase = certPtr + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff)
                      (fun _j (litBase, ()) hlb => ?_) (fun _j hJ => ?_)
                    · sym =>
                        fsteps
                        ftactic =>
                          clear hmAll Rall
                          apply wp_call_of_spec
                          dsimp only [vals, Arg.val]
                          apply hRd64
                          refine ⟨certPtr, cert, (certHdrAt cert).toWire.layout.litXOff,
                            bytes in0Ptr in0 ⋆ R,
                            hlb, hcertFit, ?_, cpcBufs_cert rfl hhm.elim, ?_⟩
                          · rw [bv32_setWidth64_toNat]; omega
                          · rw [bv32_setWidth64_toNat]
                            by_cases hbig : 0xFFFFFFFFFFFFFFFE ≤
                                (u64AtByteOff cert (certHdrAt cert).toWire.layout.litXOff
                                  (rawNodeRec in0 cert nid.toNat).a0.toNat).toNat
                            · simp only [hbig, ↓reduceIte] at hQ
                              sym => fsteps
                            · simp only [hbig, ↓reduceIte] at hQ
                              sym => fsteps
                    · have hnnEq : (probHdrAt in0).toWire.nNodes.toNat =
                          (probHdrAt in0).n_nodes.toNat := rfl
                      have hgeN' : (probHdrAt in0).n_nodes.toNat ≤ nid.toNat := by
                        rwa [← hnnEq]
                      sym =>
                        fsteps
                        tactic =>
                          have hpEq :
                              (64 : Val i64) +
                                ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
                                  BitVec.setWidth 64 (certHdrAt cert).n_syms_x +
                                  BitVec.setWidth 64 (certHdrAt cert).n_nodes_x) <<<
                                  (4 : Val i64)) =
                              BitVec.ofNat 64 (certHdrAt cert).toWire.layout.poolXOff := by
                            rw [bv64_hdr_off3_eq, hcb.2.2.2.1]; rfl
                          have hlEq := bv64_align8_add_shl2
                            (off := (certHdrAt cert).toWire.layout.poolXOff)
                            (n := (certHdrAt cert).n_pool_x)
                            (by
                              have : (certHdrAt cert).toWire.nSortsX.toNat < 2 ^ 32 :=
                                (certHdrAt cert).n_sorts_x.isLt
                              have : (certHdrAt cert).toWire.nSymsX.toNat < 2 ^ 32 :=
                                (certHdrAt cert).n_syms_x.isLt
                              have : (certHdrAt cert).toWire.nNodesX.toNat < 2 ^ 32 :=
                                (certHdrAt cert).n_nodes_x.isLt
                              omega)
                          dsimp only [i64, i32, Val] at hpEq hlEq ⊢
                          simp only [BitVec.shiftLeft_eq',
                            show (OfNat.ofNat 4 : BitVec 64).toNat = 4 from rfl,
                            show (OfNat.ofNat 2 : BitVec 64).toNat = 2 from rfl,
                            show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
                            show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl,
                            show (0xFFFFFFFFFFFFFFF8 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from rfl,
                            show (~~~(7#64 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 from rfl]
                            at hpEq hlEq ⊢
                          change _ = certPtr +
                            BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff
                          congr 1
                          have hnpEq : (certHdrAt cert).n_pool_x.toNat =
                              (certHdrAt cert).toWire.nPoolX.toNat := rfl
                          rw [hpEq, hlEq, hnpEq, hcb.2.2.2.2.2.2.1]
        · have hopB : (((rawNodeRec in0 cert nid.toNat).op_ar &&& 0xFFFF#32) != 0x0004#32) =
              true := bne_iff_ne.mpr hop4
          unfold rawNodeNatLitCode at hQ
          simp only [hopB, Bool.or_true, ↓reduceIte] at hQ
          sym => fsteps
      · have harB : (((rawNodeRec in0 cert nid.toNat).op_ar >>> 16) != 4#32) = true :=
          bne_iff_ne.mpr har4
        unfold rawNodeNatLitCode at hQ
        simp only [harB, Bool.true_or, ↓reduceIte] at hQ
        sym => fsteps

private theorem top_limb_idx_toNat {a0 a1 : BitVec 32} (ha1 : 1 ≤ a1.toNat) :
    (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - (1 : Val i64)).toNat =
      a0.toNat + a1.toNat - 1 := by
  change (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - 1#64).toNat = _
  have := a0.isLt; have := a1.isLt
  have hsum : (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1).toNat = a0.toNat + a1.toNat := by
    rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    rw [hsum, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)),
    hsum, show (1#64 : BitVec 64).toNat = 1 from rfl]

public theorem cpc_check_node_lit_wp (Γ : Env)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) :
    ∀ xs m Q X, cpcCheckNodeLitSpec xs m Q X →
      Func.wp Γ cpc_check_node_lit_body xs m Q X := by
  rintro ⟨litBase, nLit, op, declSp, a0, a1, ⟨⟩⟩ m Q X
    ⟨base, bs, litOff, R, hlb, hfit, hlen, hw1, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have ha0Lt := a0.isLt; have ha1Lt := a1.isLt; have hnLitLt := nLit.isLt
  unfold Func.wp cpc_check_node_lit_body
  c0_hfast_nobound
  all_goals try exact herr0
  all_goals (
    have hsumLe : a0.toNat + a1.toNat ≤ nLit.toNat := by bv_omega)
  · exact hQ 1#64 (Or.inr rfl) fun _ =>
      ⟨hsumLe, Or.inl ⟨by bv_omega, by bv_omega, Or.inl (by bv_omega)⟩⟩
  · have ha1Pos : 1 ≤ a1.toNat := by bv_omega
    apply wp_call_of_spec
    dsimp only [vals, Arg.val]
    apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, ?_, hm, ?_⟩
    · rw [top_limb_idx_toNat ha1Pos]; omega
    · rw [top_limb_idx_toNat ha1Pos]
      c0_hfast_nobound
      · exact hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨hsumLe, Or.inl ⟨by bv_omega, by bv_omega, Or.inr (by bv_omega)⟩⟩
      · exact herr0
  · have ha1Pos : 1 ≤ a1.toNat := by bv_omega
    apply wp_call_of_spec
    dsimp only [vals, Arg.val]
    apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, ?_, hm, ?_⟩
    · rw [top_limb_idx_toNat ha1Pos]; omega
    · rw [top_limb_idx_toNat ha1Pos]
      c0_hfast_nobound
      · exact hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨hsumLe, Or.inr (Or.inl ⟨by bv_omega, by bv_omega, ha1Pos, by bv_omega⟩)⟩
      · exact herr0
  · have htag : (declSp >>> 32) = 3#64 := by assumption
    let w := (BitVec.setWidth 32 declSp).toNat
    have hwLt : w < 2 ^ 32 := (BitVec.setWidth 32 declSp).isLt
    have hwantEq :
        ((BitVec.setWidth 64 (BitVec.setWidth 32 declSp) + 63#64) >>> 6).toNat =
          (w + 63) / 64 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 6 = 64 from rfl,
        bv64_add_toNat (by
          rw [bv32_setWidth64_toNat, show (63#64 : BitVec 64).toNat = 63 from rfl]; omega),
        bv32_setWidth64_toNat]
      rfl
    have ha1Want : a1.toNat = (w + 63) / 64 := by
      have h1 : BitVec.setWidth 64 a1 =
          (BitVec.setWidth 64 (BitVec.setWidth 32 declSp) + 63#64) >>> 6 := by assumption
      have h2 := congrArg BitVec.toNat h1
      rwa [bv32_setWidth64_toNat, hwantEq] at h2
    have hrem0 : w % 64 = 0 := by
      have h1 : (BitVec.setWidth 32 declSp) &&& 63#32 = 0#32 := by bv_omega
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_and, show (63#32 : BitVec 32).toNat = 63 from rfl,
        show (0#32 : BitVec 32).toNat = 0 from rfl,
        show w &&& 63 = w % 64 from Nat.and_two_pow_sub_one_eq_mod w 6] at h2
      exact h2
    exact hQ 1#64 (Or.inr rfl) fun _ =>
      ⟨hsumLe, Or.inr (Or.inr ⟨by bv_omega, htag, ha1Want, Or.inl hrem0⟩)⟩
  · have htag : (declSp >>> 32) = 3#64 := by assumption
    let w := (BitVec.setWidth 32 declSp).toNat
    have hwLt : w < 2 ^ 32 := (BitVec.setWidth 32 declSp).isLt
    have hwPos : 1 ≤ w := hw1 htag
    have hwantEq :
        ((BitVec.setWidth 64 (BitVec.setWidth 32 declSp) + 63#64) >>> 6).toNat =
          (w + 63) / 64 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 6 = 64 from rfl,
        bv64_add_toNat (by
          rw [bv32_setWidth64_toNat, show (63#64 : BitVec 64).toNat = 63 from rfl]; omega),
        bv32_setWidth64_toNat]
      rfl
    have ha1Want : a1.toNat = (w + 63) / 64 := by
      have h1 : BitVec.setWidth 64 a1 =
          (BitVec.setWidth 64 (BitVec.setWidth 32 declSp) + 63#64) >>> 6 := by assumption
      have h2 := congrArg BitVec.toNat h1
      rwa [bv32_setWidth64_toNat, hwantEq] at h2
    have ha1Pos : 1 ≤ a1.toNat := by omega
    have hremEq : ((BitVec.setWidth 32 declSp) &&& 63#32).toNat = w % 64 := by
      rw [BitVec.toNat_and, show (63#32 : BitVec 32).toNat = 63 from rfl]
      exact Nat.and_two_pow_sub_one_eq_mod w 6
    apply wp_call_of_spec
    dsimp only [vals, Arg.val]
    apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, ?_, hm, ?_⟩
    · rw [top_limb_idx_toNat ha1Pos]; omega
    · rw [top_limb_idx_toNat ha1Pos]
      c0_hfast_nobound
      · have hmod64 : ((BitVec.setWidth 32 declSp &&& 63#32).toNat % 2 ^ 64) % 64 = w % 64 := by
          rw [hremEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hsh0 :
            (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)) >>> (w % 64) = 0#64 := by
          rw [← hmod64]
          assumption
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨hsumLe, Or.inr (Or.inr ⟨by bv_omega, htag, ha1Want, Or.inr hsh0⟩)⟩
      · exact herr0


end LeanQbe.T.Examples.Cpc.Proofs.Validate
