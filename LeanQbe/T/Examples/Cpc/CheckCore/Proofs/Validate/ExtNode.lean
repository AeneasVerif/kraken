/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsBvTable
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeSymDt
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
# Extended Validator Single-Node & Node-Table WP Proofs (`ExtNode`)

FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for:
- `cpc_check_one_node_mode` (mode-parameterized single-node validation dispatching to base
  `cpc_check_one_node` at `mode = 0`, `cpc_check_node_sym_mode`, `cpc_check_real_lit`,
  `cpc_check_node_lit`, `cpc_check_node_dt_quant`, `cpc_check_op_{core,int,real,bv_idx,bv_simple}`)
- `cpc_check_node_table_mode` (inductive node-table validation loop)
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
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. `RawNodeCtxUpToMode` Projection & Conversion Lemmas -/

public theorem rawNodeCtxUpToMode_self_lt {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawNodeCtxUpToMode mode isCert in0Ptr in0 certPtr cert selfId) :
    selfId < rawNodeBound isCert in0 cert := by
  by_cases hm0 : mode = 0#64
  · subst hm0; unfold RawNodeCtxUpToMode at hctx; simp only [↓reduceIte] at hctx
    exact rawNodeCtxUpTo_self_lt hctx
  · unfold RawNodeCtxUpToMode at hctx; simp only [hm0, ↓reduceIte] at hctx
    rcases hctx with ⟨_, _, _, hb⟩
    cases isCert with
    | false => exact hb.1
    | true => exact hb.2.1

public theorem rawNodeCtxUpToMode_bv_width_pos {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {selfId sid : Nat}
    (hctx : RawNodeCtxUpToMode mode isCert in0Ptr in0 certPtr cert selfId)
    (hsid : sid < rawSortBound isCert in0 cert)
    (hbv : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat sid >>> 32) = 3#64) :
    1 ≤ (BitVec.setWidth 32
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat sid)).toNat := by
  by_cases hm0 : mode = 0#64
  · subst hm0; unfold RawNodeCtxUpToMode at hctx; simp only [↓reduceIte] at hctx
    exact rawNodeCtxUpTo_bv_width_pos hctx hsid hbv
  · unfold RawNodeCtxUpToMode at hctx; simp only [hm0, ↓reduceIte] at hctx
    rcases hctx with ⟨hdagm, hSortsP, _, hb⟩
    have hdag := hdagm.1
    have hpb := probLayout_bounds hdag.1
    dsimp only at hpb
    have hsrOk : RawOneSortOkMode mode
        (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid) sid := by
      by_cases hlt : sid < (probHdrAt in0).toWire.nSorts.toNat
      · have h1 := hSortsP sid hlt
        rw [hpb.1, Nat.zero_add] at h1
        simpa [rawSortRec, hlt] using h1
      · have hisC : isCert = true := by
          cases isCert with
          | true => rfl
          | false =>
            simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte] at hsid
            exact absurd hsid hlt
        subst hisC
        simp only [↓reduceIte] at hb hdag
        have hcb := certLayout_bounds hdag.2.2.1
        dsimp only at hcb
        simp only [rawSortBound, ↓reduceIte] at hsid
        have h1 := hb.2.2.2.1 (sid - (probHdrAt in0).toWire.nSorts.toNat) (by omega)
        rw [hcb.1, show (probHdrAt in0).toWire.nSorts.toNat +
            (sid - (probHdrAt in0).toWire.nSorts.toNat) = sid by omega] at h1
        simpa [rawSortRec, hlt] using h1
    unfold rawSortPack at hbv ⊢
    dsimp only at hbv ⊢
    rw [bv64_pack_hi32] at hbv
    rw [bv64_pack_lo32]
    have hkind3 : (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).kind = 3#32 := by
      have h1 := congrArg BitVec.toNat hbv
      rw [bv32_setWidth64_toNat] at h1
      exact BitVec.eq_of_toNat_eq h1
    unfold RawOneSortOkMode at hsrOk
    cases hsub : modeAllowSubExt mode
    · rw [hsub] at hsrOk; simp only [Bool.false_eq_true, ↓reduceIte] at hsrOk
      rcases hsrOk.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h1, _⟩ | h | ⟨h, _⟩
      · rw [hkind3] at h; exact absurd h (by decide)
      · rw [hkind3] at h; exact absurd h (by decide)
      · rw [hkind3] at h; exact absurd h (by decide)
      · exact h1
      · rw [hkind3] at h; exact absurd h (by decide)
      · rw [hkind3] at h; exact absurd h (by decide)
    · rw [hsub] at hsrOk; simp only [↓reduceIte] at hsrOk
      rcases hsrOk.2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h1, _⟩ | h | ⟨h, _⟩⟩ | ⟨h, _, _⟩
      · rw [hkind3] at h; exact absurd h (by decide)
      · rw [hkind3] at h; exact absurd h (by decide)
      · rw [hkind3] at h; exact absurd h (by decide)
      · exact h1
      · rw [hkind3] at h; exact absurd h (by decide)
      · rw [hkind3] at h; exact absurd h (by decide)
      · rw [hkind3] at h; exact absurd h (by decide)

private theorem rawOneNodeOkMode_props {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {k : Nat}
    (hok : RawOneNodeOkMode mode isCert in0 cert k) :
    let nr := rawNodeRec in0 cert k
    let (_, _, _, _, nLit) := rawLocalPoolLit isCert in0 cert
    nr.sort_id.toNat < rawSortBound isCert in0 cert ∧
    ((nr.op_ar >>> 16) = 4#32 → (nr.op_ar &&& 0xFFFF#32) = 0x0004#32 →
      nr.a1 = 1#32 → nr.a0.toNat + 1 ≤ nLit) ∧
    (nr.op_ar = 0x00050000#32 → nr.a0.toNat < rawSymBound isCert in0 cert) := by
  by_cases hm0 : mode = 0#64
  · subst hm0
    unfold RawOneNodeOkMode at hok; simp only [↓reduceIte] at hok
    rcases hok with ⟨hsort, _, hbr⟩
    refine ⟨hsort, ?_, ?_⟩
    · intro har4 hop4 ha1_1
      rcases hbr with ⟨har56, _⟩ | ⟨_, hlit⟩ | ⟨har3, _⟩
      · rcases har56 with h | h <;> (rw [har4] at h; exact absurd h (by decide))
      · rcases hlit with ⟨hbnd, _⟩; rw [ha1_1] at hbnd; exact hbnd
      · rw [har4] at har3; exact absurd har3 (by decide)
    · intro hopar
      have har5 : ((rawNodeRec in0 cert k).op_ar >>> 16) = 5#32 := by rw [hopar]; decide
      rcases hbr with ⟨_, hsym⟩ | ⟨har4, _⟩ | ⟨har3, _⟩
      · rcases hsym with ⟨_, _, _, ha0Lt, _⟩ | ⟨hne5, _⟩
        · exact ha0Lt
        · exact absurd har5 hne5
      · rw [har5] at har4; exact absurd har4 (by decide)
      · rw [har5] at har3; exact absurd har3 (by decide)
  · unfold RawOneNodeOkMode at hok; simp only [hm0, ↓reduceIte] at hok
    rcases hok with ⟨hsort, _, hbr⟩
    refine ⟨hsort, ?_, ?_⟩
    · intro har4 hop4 ha1_1
      rcases hbr with ⟨har56, _⟩ | ⟨_, hreal | ⟨_, hlit⟩⟩ | ⟨har3, _⟩
      · rcases har56 with h | h <;> (rw [har4] at h; exact absurd h (by decide))
      · rw [hop4] at hreal; exact absurd hreal.1 (by decide)
      · rcases hlit with ⟨hbnd, _⟩; rw [ha1_1] at hbnd; exact hbnd
      · rw [har4] at har3; exact absurd har3 (by decide)
    · intro hopar
      have har5 : ((rawNodeRec in0 cert k).op_ar >>> 16) = 5#32 := by rw [hopar]; decide
      rcases hbr with ⟨_, hsym⟩ | ⟨har4, _⟩ | ⟨har3, _⟩
      · rcases hsym with ⟨_, _, _, ha0Lt, _⟩ | ⟨hne5, _⟩
        · exact ha0Lt
        · exact absurd har5 hne5
      · rw [har5] at har4; exact absurd har4 (by decide)
      · rw [har5] at har3; exact absurd har3 (by decide)

public theorem rawNodeCtxUpToMode_prev_props {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {selfId k : Nat}
    (hmodeNe0 : mode ≠ 0#64)
    (hctx : RawNodeCtxUpToMode mode isCert in0Ptr in0 certPtr cert selfId)
    (hk : k < selfId) :
    let nr := rawNodeRec in0 cert k
    let kCert := decide ((probHdrAt in0).toWire.nNodes.toNat ≤ k)
    let (_, _, _, _, nLit) := rawLocalPoolLit kCert in0 cert
    nr.sort_id.toNat < rawSortBound isCert in0 cert ∧
    ((nr.op_ar >>> 16) = 4#32 → (nr.op_ar &&& 0xFFFF#32) = 0x0004#32 →
      nr.a1 = 1#32 → nr.a0.toNat + 1 ≤ nLit) ∧
    (nr.op_ar = 0x00050000#32 → nr.a0.toNat < rawSymBound isCert in0 cert) := by
  unfold RawNodeCtxUpToMode at hctx; simp only [hmodeNe0, ↓reduceIte] at hctx
  rcases hctx with ⟨_, _, _, hb⟩
  cases isCert with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hltN : k < (probHdrAt in0).toWire.nNodes.toNat := Nat.lt_trans hk hb.1
    have hdecF : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ k) = false :=
      decide_eq_false (Nat.not_le.mpr hltN)
    have hok := hb.2 k hk
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hok
    have hp := rawOneNodeOkMode_props hok
    have hnr : rawNodeRec in0 [] k = rawNodeRec in0 cert k := by unfold rawNodeRec; simp [hltN]
    dsimp only; rw [hdecF]
    simpa only [hnr, rawLocalPoolLit, rawSortBound, rawSymBound, Bool.false_eq_true,
      ↓reduceIte] using hp
  | true =>
    simp only [↓reduceIte] at hb
    by_cases hltN : k < (probHdrAt in0).toWire.nNodes.toNat
    · have hdecF : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ k) = false :=
        decide_eq_false (Nat.not_le.mpr hltN)
      have hok := hb.2.2.1 k hltN
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hok
      have hp := rawOneNodeOkMode_props hok
      have hnr : rawNodeRec in0 [] k = rawNodeRec in0 cert k := by unfold rawNodeRec; simp [hltN]
      dsimp only; rw [hdecF]
      rw [hnr] at hp
      simp only [rawSortBound, rawSymBound, rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      exact ⟨by omega, hp.2.1, fun h => by have := hp.2.2 h; omega⟩
    · have hgeN : (probHdrAt in0).toWire.nNodes.toNat ≤ k := Nat.le_of_not_lt hltN
      have hdecT : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ k) = true := decide_eq_true hgeN
      have hok := hb.2.2.2.2.2 (k - (probHdrAt in0).toWire.nNodes.toNat) (by omega)
      simp only [↓reduceIte] at hok
      rw [show (probHdrAt in0).toWire.nNodes.toNat + (k - (probHdrAt in0).toWire.nNodes.toNat) =
          k by omega] at hok
      have hp := rawOneNodeOkMode_props hok
      dsimp only; rw [hdecT]
      exact hp

public theorem rawOpNodeCtx_of_rawNodeCtxUpToMode {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawNodeCtxUpToMode mode isCert in0Ptr in0 certPtr cert selfId) :
    RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId := by
  by_cases hm0 : mode = 0#64
  · subst hm0; unfold RawNodeCtxUpToMode at hctx; simp only [↓reduceIte] at hctx
    exact rawOpNodeCtx_of_rawNodeCtxUpTo hctx
  · have hctx' := hctx; unfold RawNodeCtxUpToMode at hctx'; simp only [hm0, ↓reduceIte] at hctx'
    exact ⟨hctx'.1.1, rawNodeCtxUpToMode_self_lt hctx,
      fun _ hs hbv => rawNodeCtxUpToMode_bv_width_pos hctx hs hbv,
      fun _ hk => let hp := rawNodeCtxUpToMode_prev_props hm0 hctx hk; ⟨hp.1, hp.2.1⟩⟩

private theorem rawLocalPoolLit_poolOff_lt' {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) :
    (rawLocalPoolLit isCert in0 cert).2.1 < 2 ^ 40 := by
  cases isCert with
  | false =>
    have hpb := probLayout_bounds hdag.1
    have h1 := (probHdrAt in0).n_sorts.isLt
    have h2 := (probHdrAt in0).n_syms.isLt
    have h3 := (probHdrAt in0).n_nodes.isLt
    simp only [rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte]
    have := hpb.2.2.2.1
    change (probHdrAt in0).toWire.layout.poolOff < 2 ^ 40
    have : (probHdrAt in0).toWire.nSorts.toNat < 2 ^ 32 := h1
    have : (probHdrAt in0).toWire.nSyms.toNat < 2 ^ 32 := h2
    have : (probHdrAt in0).toWire.nNodes.toNat < 2 ^ 32 := h3
    omega
  | true =>
    have hcb := certLayout_bounds hdag.2.2.1
    have h1 := (certHdrAt cert).n_sorts_x.isLt
    have h2 := (certHdrAt cert).n_syms_x.isLt
    have h3 := (certHdrAt cert).n_nodes_x.isLt
    simp only [rawLocalPoolLit, ↓reduceIte]
    have := hcb.2.2.2.1
    change (certHdrAt cert).toWire.layout.poolXOff < 2 ^ 40
    have : (certHdrAt cert).toWire.nSortsX.toNat < 2 ^ 32 := h1
    have : (certHdrAt cert).toWire.nSymsX.toNat < 2 ^ 32 := h2
    have : (certHdrAt cert).toWire.nNodesX.toNat < 2 ^ 32 := h3
    omega

public theorem rawNodeCtxUpTo_of_mode0 {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawNodeCtxUpToMode 0#64 isCert in0Ptr in0 certPtr cert selfId) :
    RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId := by
  unfold RawNodeCtxUpToMode at hctx; simp only [↓reduceIte] at hctx; exact hctx

/-! ## 2. `cpc_check_one_node_mode` WP Proof -/

private theorem rawNodeCtxUpToMode_sortRec_ok {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {selfId sid : Nat}
    (hmodeNe0 : mode ≠ 0#64)
    (hctx : RawNodeCtxUpToMode mode isCert in0Ptr in0 certPtr cert selfId)
    (hsid : sid < rawSortBound isCert in0 cert) :
    let sr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid
    sr.kind = 4#32 →
      sr.a.toNat < sid ∧ sr.b.toNat < sid ∧
      sr.a.toNat < rawSortBound isCert in0 cert ∧
      sr.b.toNat < rawSortBound isCert in0 cert := by
  unfold RawNodeCtxUpToMode at hctx; simp only [hmodeNe0, ↓reduceIte] at hctx
  rcases hctx with ⟨hdagm, hSortsP, _, hb⟩
  have hSortsC : isCert = true →
      let ch := (certHdrAt cert).toWire
      RawSortTableOkMode mode cert ch.layout.sortXOff ch.nSortsX.toNat
        (probHdrAt in0).toWire.nSorts.toNat := by
    intro hc; simp only [hc, ↓reduceIte] at hb; exact hb.2.2.2.1
  have h := (rawSortTableMode_sortRec_ok hdagm.1 hSortsP hSortsC hsid).2
  dsimp only; intro hk4; rcases h hk4 with ⟨ha, hb'⟩
  exact ⟨ha, hb', Nat.lt_trans ha hsid, Nat.lt_trans hb' hsid⟩

private theorem rawOneNodeOkMode_of_core {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {selfId : Nat}
    (hmodeNe0 : mode ≠ 0#64)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (hnotDtQ : ¬ (((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A1#32))
    (hg : ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x0090#32)
    (hok : RawOpCoreOk in0 cert
      (rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId))
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32)
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 cert selfId).sort_id.toNat))
    (hguard : RawOpCoreArrGuardOk in0 cert
      (rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId))
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32)
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 cert selfId).sort_id.toNat)
      (rawNodeRec in0 cert selfId).sort_id.toNat) :
    RawOneNodeOkMode mode isCert in0 cert selfId := by
  have harLe6 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 6 :=
    Nat.le_trans hfr.2.1 (by decide)
  unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
  cases isCert <;> (
    refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
    cases modeAllowSubExt mode
    · exact Or.inl ⟨hg, hok⟩
    · exact Or.inl ⟨hg, hok, hguard⟩)

private theorem rawOneNodeOkMode_of_array {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {selfId : Nat}
    (hmodeNe0 : mode ≠ 0#64)
    (hsub : modeAllowSubExt mode = true)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (hnotDtQ : ¬ (((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A1#32))
    (hg : (0x0080 ≤ ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32).toNat ∧
        ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32).toNat ≤ 0x0082) ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x0094#32)
    (hok : RawOpArrayOk in0 cert
      (rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId))
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32)
      (rawNodeRec in0 cert selfId).sort_id.toNat) :
    RawOneNodeOkMode mode isCert in0 cert selfId := by
  have harLe6 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 6 :=
    Nat.le_trans hfr.2.1 (by decide)
  unfold RawOneNodeOkMode; simp only [hmodeNe0, hsub, ↓reduceIte]
  cases isCert <;>
    exact ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hg, hok⟩))))⟩⟩)⟩

private theorem rawOpCoreOk_purify_props {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat} {declSp : BitVec 64}
    (hopCtx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (hopEq : ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x0090#32)
    (hok : RawOpCoreOk in0 cert
      (rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId))
      0x0090#32 declSp) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    rawOpChildren t.1 (t.2.1 / 4) nr = [nr.a0.toNat] ∧
    nr.a0.toNat < rawNodeBound isCert in0 cert := by
  let _ := hopEq
  have hcnt1 : rawOpCnt (rawNodeRec in0 cert selfId) = 1 := by
    rw [← rawOpChildren_length (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4)]
    rcases hok with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, c0, hch, _⟩
    · rcases h with h | h <;> exact absurd h (by decide)
    · exact absurd h (by decide)
    · rcases h with h | h | h <;> exact absurd h (by decide)
    · exact absurd h (by decide)
    · rcases h with h | h <;> exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [hch]; rfl
  rcases rawOpChildren_cnt1 hopCtx hfr hcnt1 with ⟨_, hch, ha0B, _⟩
  exact ⟨hch, ha0B⟩

private theorem rawOpCoreOk_ite_props {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat} {declSp : BitVec 64}
    (hopCtx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (hok : RawOpCoreOk in0 cert
      (rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId))
      0x000F#32 declSp) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    nr.a0.toNat + 3 ≤ t.2.2.1 ∧
    rawOpChildren t.1 (t.2.1 / 4) nr =
      [u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat),
       u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 1),
       u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 2)] ∧
    u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 1) < rawNodeBound isCert in0 cert ∧
    u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 2) < rawNodeBound isCert in0 cert := by
  dsimp only
  have hcnt3 : rawOpCnt (rawNodeRec in0 cert selfId) = 3 := by
    rw [← rawOpChildren_length (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4)]
    rcases hok with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, hch, _⟩ | ⟨h, _⟩
    · rcases h with h | h <;> exact absurd h (by decide)
    · exact absurd h (by decide)
    · rcases h with h | h | h <;> exact absurd h (by decide)
    · exact absurd h (by decide)
    · rcases h with h | h <;> exact absurd h (by decide)
    · rw [hch]; rfl
    · exact absurd h (by decide)
  have h3Eq := rawOpChildren_cnt3 (rawLocalPoolLit isCert in0 cert).1
    ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId) hcnt3
  unfold rawOpCnt at hcnt3
  rcases hfr.2.2 with ⟨har, _⟩ | ⟨har, _⟩ | ⟨har, _⟩ | ⟨har, _, ha01, hplt⟩
  · rw [har] at hcnt3; simp at hcnt3
  · rw [har] at hcnt3; simp at hcnt3
  · rw [har] at hcnt3; simp at hcnt3
  · rw [har] at hcnt3; simp only [↓reduceIte] at hcnt3
    have ha01' : (rawNodeRec in0 cert selfId).a0.toNat +
        (rawNodeRec in0 cert selfId).a1.toNat ≤
        (rawLocalPoolLit isCert in0 cert).2.2.1 := by cases isCert <;> exact ha01
    have hplt' : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (rawNodeRec in0 cert selfId).a0.toNat)
        (rawNodeRec in0 cert selfId).a1.toNat selfId := by
      cases isCert <;> exact hplt
    have hc1Lt := Nat.lt_trans (hplt' 1 (by omega)) hopCtx.2.1
    have hc2Lt := Nat.lt_trans (hplt' 2 (by omega)) hopCtx.2.1
    refine ⟨by omega, ?_, hc1Lt, hc2Lt⟩
    dsimp only at h3Eq; rw [h3Eq]
    simp only [rawOpChildAt, har, show (3#32 : BitVec 32) ≠ 1#32 by decide,
      show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u32AtBytes_lt _ _), Nat.add_zero]

private theorem rawOpCoreOk_eq_dist_props {isCert : Bool} {in0 cert : List UInt8}
    {selfId : Nat} {op : BitVec 32} {declSp : BitVec 64}
    (hopED : op = 0x000D#32 ∨ op = 0x000E#32)
    (hok : RawOpCoreOk in0 cert
      (rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId))
      op declSp) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    2 ≤ rawOpCnt nr ∧
    ∀ c0 rest, rawOpChildren t.1 (t.2.1 / 4) nr = c0 :: rest →
      c0 = (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0).toNat ∧
      ∀ c ∈ rest, ∃ k, 1 ≤ k ∧ k < rawOpCnt nr ∧
        c = (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 k).toNat := by
  dsimp only
  let nr := rawNodeRec in0 cert selfId
  let t := rawLocalPoolLit isCert in0 cert
  have hge2 : 2 ≤ rawOpCnt nr := by
    rw [← rawOpChildren_length t.1 (t.2.1 / 4)]
    rcases hopED with rfl | rfl <;> (
      rcases hok with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rcases h with h | h <;> exact absurd h (by decide)
      · exact absurd h (by decide)
      · rcases h with h | h | h <;> exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h2
      · exact absurd h (by decide)
      · exact absurd h (by decide))
  refine ⟨hge2, fun c0 rest hcons => ?_⟩
  have hpos : 1 ≤ rawOpCnt nr := by omega
  obtain ⟨m, hm⟩ : ∃ m, rawOpCnt nr = m + 1 := ⟨rawOpCnt nr - 1, by omega⟩
  have hmap : rawOpChildren t.1 (t.2.1 / 4) nr =
      (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0).toNat ::
      (((List.range m).map (· + 1)).map fun j =>
        (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 j).toNat) := by
    unfold rawOpChildren; dsimp only
    change (List.range (rawOpCnt nr)).map _ = _
    rw [hm, List.range_succ_eq_map, List.map_cons]
  rw [hcons] at hmap
  injection hmap with hc0Eq hrestEq
  refine ⟨hc0Eq, fun c hc => ?_⟩
  rw [hrestEq, List.mem_map] at hc
  rcases hc with ⟨k, hkM, hck⟩
  rw [List.mem_map] at hkM
  rcases hkM with ⟨i, hiR, rfl⟩
  rw [List.mem_range] at hiR
  exact ⟨i + 1, by omega, by dsimp only [nr] at hm; omega, hck.symm⟩

private theorem rawOpFramedAt_ar2_children {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hopCtx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (har2 : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 2#32) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    rawOpChildren t.1 (t.2.1 / 4) nr = [nr.a0.toNat, nr.a1.toNat] ∧
    nr.a0.toNat < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert nr.a0.toNat).sort_id.toNat < rawSortBound isCert in0 cert ∧
    nr.a1.toNat < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert nr.a1.toNat).sort_id.toNat < rawSortBound isCert in0 cert := by
  have hc2 : rawOpCnt (rawNodeRec in0 cert selfId) = 2 := by
    unfold rawOpCnt; simp [har2]
  rcases rawOpChildren_cnt2 hopCtx hfr hc2 with ⟨_, h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem rawOpFramedAt_ar1_child {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hopCtx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (har1 : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 1#32) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    rawOpChildren t.1 (t.2.1 / 4) nr = [nr.a0.toNat] ∧
    nr.a0.toNat < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert nr.a0.toNat).sort_id.toNat < rawSortBound isCert in0 cert := by
  have hc1 : rawOpCnt (rawNodeRec in0 cert selfId) = 1 := by
    unfold rawOpCnt; simp [har1]
  rcases rawOpChildren_cnt1 hopCtx hfr hc1 with ⟨_, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

private theorem rawOpFramedAt_ar3_cnt3_children {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hopCtx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (har3 : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 3#32)
    (ha1_3 : (rawNodeRec in0 cert selfId).a1 = 3#32) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    let c0 := u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat)
    let c1 := u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 1)
    let c2 := u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 2)
    nr.a0.toNat + 3 ≤ t.2.2.1 ∧
    rawOpChildren t.1 (t.2.1 / 4) nr = [c0, c1, c2] ∧
    c0 < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert c0).sort_id.toNat < rawSortBound isCert in0 cert ∧
    c1 < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert c1).sort_id.toNat < rawSortBound isCert in0 cert ∧
    c2 < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert c2).sort_id.toNat < rawSortBound isCert in0 cert := by
  dsimp only
  have hc3 : rawOpCnt (rawNodeRec in0 cert selfId) = 3 := by
    unfold rawOpCnt; simp [har3, ha1_3]
  have h3Eq := rawOpChildren_cnt3 (rawLocalPoolLit isCert in0 cert).1
    ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId) hc3
  rcases hfr.2.2 with ⟨har, _⟩ | ⟨har, _⟩ | ⟨har, _⟩ | ⟨_, _, ha01, hplt⟩
  · rw [har3] at har; exact absurd har (by decide)
  · rw [har3] at har; exact absurd har (by decide)
  · rw [har3] at har; exact absurd har (by decide)
  · have ha1N : (rawNodeRec in0 cert selfId).a1.toNat = 3 := by rw [ha1_3]; rfl
    have ha01' : (rawNodeRec in0 cert selfId).a0.toNat + 3 ≤
        (rawLocalPoolLit isCert in0 cert).2.2.1 := by
      have h : (rawNodeRec in0 cert selfId).a0.toNat +
          (rawNodeRec in0 cert selfId).a1.toNat ≤
          (rawLocalPoolLit isCert in0 cert).2.2.1 := by cases isCert <;> exact ha01
      omega
    have hplt' : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (rawNodeRec in0 cert selfId).a0.toNat)
        (rawNodeRec in0 cert selfId).a1.toNat selfId := by
      cases isCert <;> exact hplt
    have h0L := hplt' 0 (by omega); rw [Nat.add_zero] at h0L
    have h1L := hplt' 1 (by omega)
    have h2L := hplt' 2 (by omega)
    refine ⟨ha01', ?_, Nat.lt_trans h0L hopCtx.2.1, (hopCtx.2.2.2 _ h0L).1,
      Nat.lt_trans h1L hopCtx.2.1, (hopCtx.2.2.2 _ h1L).1,
      Nat.lt_trans h2L hopCtx.2.1, (hopCtx.2.2.2 _ h2L).1⟩
    dsimp only at h3Eq; rw [h3Eq]
    simp only [rawOpChildAt, har3, show (3#32 : BitVec 32) ≠ 1#32 by decide,
      show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u32AtBytes_lt _ _), Nat.add_zero]

private theorem cpc_check_one_node_mode_op_dispatch_wp (Γ : Env)
    (hInt : Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec)
    (hReal : Γ.Has "cpc_check_op_real" cpcCheckOpRealSpec)
    (hBvIdx : Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec)
    (hBvSimp : Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec)
    {in0Ptr certPtr : Val i64} {isCertW selfId op : Val i32} {declSp mode : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hmodeNe0 : mode ≠ 0#64)
    (hctx : RawNodeCtxUpToMode mode (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hfr : RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
    (hnotDtQ : ¬ (op = 0x00A3#32 ∨ op = 0x00A4#32 ∨ op = 0x00A0#32 ∨ op = 0x00A1#32))
    (hopEq : op = (rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32)
    (hdeclEq : declSp = rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
      (rawNodeRec in0 cert selfId.toNat).sort_id.toNat)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (hQ : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOneNodeOkMode mode (isCertW != 0#32) in0 cert selfId.toNat) → Q (r, ()) m) :
    (((0x0020 ≤ op.toNat ∧ op.toNat ≤ 0x002F) ∨ op = 0x0091#32 ∨ op = 0x0092#32) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_int"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) ∧
    ((((0x0030 ≤ op.toNat ∧ op.toNat ≤ 0x003D) ∨ op = 0x0093#32) ∧
        modeAllowReal mode = true) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_real"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) ∧
    (((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_bv_idx"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) ∧
    ((0x0040 ≤ op.toNat ∧ op.toNat ≤ 0x006E ∧
        ¬ ((0x0056 ≤ op.toNat ∧ op.toNat ≤ 0x005B) ∨ op = 0x006B#32)) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_bv_simple"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) := by
  have hopCtx := rawOpNodeCtx_of_rawNodeCtxUpToMode hctx
  have harLe6 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat ≤ 6 :=
    Nat.le_trans hfr.2.1 (by decide)
  rw [hopEq] at hnotDtQ
  refine ⟨fun hg => ?_, fun ⟨hg, hmr⟩ => ?_, fun hg => ?_, fun hg => ?_⟩
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hInt
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (
      rw [hisC] at hfr hok
      refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
      cases modeAllowSubExt mode <;> exact Or.inr (Or.inl ⟨hg, hok⟩))
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReal
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (
      rw [hisC] at hfr hok
      refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
      cases modeAllowSubExt mode <;> exact Or.inr (Or.inr (Or.inl ⟨hg, hmr, hok⟩)))
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvIdx
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (
      rw [hisC] at hfr hok
      refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
      cases modeAllowSubExt mode <;> exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, hok⟩))))
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvSimp
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (
      rw [hisC] at hfr hok
      refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
      cases modeAllowSubExt mode <;> exact Or.inr (Or.inr (Or.inr (Or.inr (by
        first | exact ⟨hg, hok⟩ | exact Or.inl ⟨hg, hok⟩)))))

private theorem bv32_eq3_of_le_ne {x : BitVec 32} (hle : x.toNat ≤ 3)
    (h0 : x ≠ 0#32) (h1 : x ≠ 1#32) (h2 : x ≠ 2#32) : x = 3#32 := by
  apply BitVec.eq_of_toNat_eq
  have : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have : x.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have : x.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
  change x.toNat = 3; omega

private theorem bv32_add_toNat_lt {a b : BitVec 32} (h : a.toNat + b.toNat < 4294967295) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

private theorem bv32_ofNat_u32_toNat' (bs : List UInt8) (w : Nat) :
    (BitVec.ofNat 32 (u32AtBytes bs w)).toNat = u32AtBytes bs w := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs w)]

private theorem bv64_sw32_add_c_toNat' (a : BitVec 32) {c : Nat} (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have ha := a.isLt
  rw [bv64_add_const_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]

private theorem r01_eq1_of_nz' {r : BitVec 64} (hr01 : r = 0#64 ∨ r = 1#64)
    (hB : (Arg.var (t := .bool) ((r == 0#64), ()).fst).val = false) : r = 1#64 := by
  rcases hr01 with rfl | rfl
  · exact False.elim (by simp [Arg.val] at hB)
  · rfl

private theorem sep_flip2 {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (Q ⋆ (P ⋆ R)) m := by
  framecalc using h

private theorem sep_assoc_r {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (P ⋆ (Q ⋆ R)) m := by
  framecalc using h

private theorem bv64_sw32_add_toNat' (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]

private theorem ptr_sub_add_cancel (base : BitVec 64) (off : Nat) :
    base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv32_ule_true {a b : BitVec 32} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  simpa [BitVec.ule] using h

private theorem op16_le_of_ule {x : BitVec 32} {c : Nat} (hc : c < 65536)
    (h : (x &&& (65535 : Val i32)).ule (OfNat.ofNat c) = true) :
    (x &&& 0xFFFF#32).toNat ≤ c := by
  have h1 : (x &&& 0xFFFF#32).toNat ≤ (BitVec.ofNat 32 c).toNat := bv32_ule_true h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1

private theorem op16_lt_of_uge_false {x : BitVec 32} {c : Nat} (hc : c < 65536)
    (h : ((OfNat.ofNat c : Val i32)).ule (x &&& (65535 : Val i32)) = false) :
    (x &&& 0xFFFF#32).toNat < c := by
  have h1 : (x &&& 0xFFFF#32).toNat < (BitVec.ofNat 32 c).toNat := bv32_ule_false h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1

private theorem op16_gt_of_ule_false {x : BitVec 32} {c : Nat} (hc : c < 65536)
    (h : (x &&& (65535 : Val i32)).ule (OfNat.ofNat c) = false) :
    c < (x &&& 0xFFFF#32).toNat := by
  have h1 : (BitVec.ofNat 32 c).toNat < (x &&& 0xFFFF#32).toNat := bv32_ule_false h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1

local macro "ld_nr_opar_e" nr:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_bytes_off 8 rfl (by decide) $hm rfl
    (by rw [CpcNodeRec.toBytes_length $nr]; decide)
    (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_op_ar $nr) ?_))

local macro "ld_ph_e" off:num sl:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_hdr64_u32 $off $hm (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length _)
    (by decide) ($sl _) ?_))

local macro "ld_ch_e" off:num sl:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_hdr64_u32 $off $hm (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length _)
    (by decide) ($sl _) ?_))

local macro "ld_nr_a0_e" nr:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_bytes_zero rfl (by decide) $hm rfl
    (by rw [CpcNodeRec.toBytes_length $nr]; decide)
    (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_a0 $nr) ?_))

local macro "ld_nr_a1_e" nr:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) $hm rfl
    (by rw [CpcNodeRec.toBytes_length $nr]; decide)
    (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_a1 $nr) ?_))

local macro "ld_nr_sid_e" nr:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_bytes_off 12 rfl (by decide) $hm rfl
    (by rw [CpcNodeRec.toBytes_length $nr]; decide)
    (by rw [CpcNodeRec.toBytes_length $nr]; decide) (CpcNodeRec.slice_sort_id $nr) ?_))

local macro "ld_sr_kind_e" sr:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) $hm rfl
    (by rw [CpcSortRec.toBytes_length $sr]; decide)
    (by rw [CpcSortRec.toBytes_length $sr]; decide) (CpcSortRec.slice_kind $sr) ?_))

local macro "ld_sr_a_e" sr:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_bytes_off 8 rfl (by decide) $hm rfl
    (by rw [CpcSortRec.toBytes_length $sr]; decide)
    (by rw [CpcSortRec.toBytes_length $sr]; decide) (CpcSortRec.slice_a $sr) ?_))

local macro "ld_sr_b_e" sr:ident hm:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_bytes_off 12 rfl (by decide) $hm rfl
    (by rw [CpcSortRec.toBytes_length $sr]; decide)
    (by rw [CpcSortRec.toBytes_length $sr]; decide) (CpcSortRec.slice_b $sr) ?_))

local macro "ld_ph_nsorts_e" hmPh:ident : tactic => `(tactic| (
  (try c0_hstraight)
  refine wp_load_hdr64_u32 8 $hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length _)
    (by decide) (CpcProbHdr.slice_n_sorts _) ?_))

local macro "join_sort_addr_e" in0Ptr:ident certPtr:ident in0:ident m:ident
    hmPh:ident holder:ident hJS:ident : tactic => `(tactic| (
  ld_ph_nsorts_e $hmPh; c0_hstraight
  refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hltP : ($holder).sort_id.toNat < (probHdrAt $in0).toWire.nSorts.toNat :=
      bv32_ult_true (by dsimp only [Arg.val] at hltB; exact hltB)
    c0_hfast_nogrp_nobound
    exact $hJS _ $m ⟨rfl, prob_sort_addr_eq $in0Ptr $certPtr hltP⟩
  · have hgeP : (probHdrAt $in0).toWire.nSorts.toNat ≤ ($holder).sort_id.toNat :=
      bv32_ult_false (by dsimp only [Arg.val] at hgeB; exact hgeB)
    ld_ph_nsorts_e $hmPh; c0_hfast_nogrp_nobound
    exact $hJS _ $m ⟨rfl, cert_sort_addr_eq $in0Ptr $certPtr hgeP⟩))

local macro "step_arity_framing_e" isCertW:ident in0Ptr:ident certPtr:ident in0:ident cert:ident
    selfId:ident _nr:ident _t:ident hdag:ident hselfLt:ident hsortLt:ident harLe3:ident
    hlocNP:ident hlpB:ident hPoolLt:ident hhm:ident herr0:ident hJFr:ident : tactic => `(tactic| (
  obtain ⟨RnF, hmNF⟩ := focus_rawNodeRec $hdag $hselfLt ($hhm).elim
  let nrF := rawNodeRec $in0 $cert ($selfId).toNat
  c0_hstraight
  refine wp_jnz_split' (fun har0Raw => ?_) (fun hNotAr0Raw => ?_)
  · have har0 : (nrF.op_ar >>> 16) = 0#32 := beq_iff_eq.mp har0Raw
    ld_nr_a0_e nrF hmNF; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun ha0B => ?_)
    have ha0z : nrF.a0 = 0#32 := bne_eq_false_iff_eq.mp ha0B
    ld_nr_a1_e nrF hmNF; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun ha1B => ?_)
    have ha1z : nrF.a1 = 0#32 := bne_eq_false_iff_eq.mp ha1B
    c0_hfast_nogrp_nobound
    apply $hJFr (); have hsLt := $hsortLt
    cases hisC : ($isCertW != 0#32) <;>
      (rw [hisC] at hsLt; exact ⟨hsLt, $harLe3, Or.inl ⟨har0, ha0z, ha1z⟩⟩)
  · have harNe0 : (nrF.op_ar >>> 16) ≠ 0#32 := beq_eq_false_iff_ne.mp hNotAr0Raw
    (try dsimp only [Blocks.get])
    refine wp_join_same (ts := [])
      (fun () => RawOpFramedAt ($isCertW != 0#32) $in0 $cert ($selfId).toNat)
      (fun _ () h => $hJFr () h) (fun _ hJFr1 => ?_)
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun har1Raw => ?_) (fun hNotAr1Raw => ?_)
    · have har1 : (nrF.op_ar >>> 16) = 1#32 := beq_iff_eq.mp har1Raw
      ld_nr_a0_e nrF hmNF; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun ha0B => ?_)
      have ha0Lt : nrF.a0.toNat < ($selfId).toNat := bv32_ule_false ha0B
      ld_nr_a1_e nrF hmNF; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun ha1B => ?_)
      have ha1z : nrF.a1 = 0#32 := bne_eq_false_iff_eq.mp ha1B
      c0_hfast_nogrp_nobound
      apply hJFr1 (); have hsLt := $hsortLt
      cases hisC : ($isCertW != 0#32) <;>
        (rw [hisC] at hsLt; exact ⟨hsLt, $harLe3, Or.inr (Or.inl ⟨har1, ha0Lt, ha1z⟩)⟩)
    · have harNe1 : (nrF.op_ar >>> 16) ≠ 1#32 := beq_eq_false_iff_ne.mp hNotAr1Raw
      (try dsimp only [Blocks.get])
      refine wp_join_same (ts := [])
        (fun () => RawOpFramedAt ($isCertW != 0#32) $in0 $cert ($selfId).toNat)
        (fun _ () h => hJFr1 () h) (fun _ hJFr2 => ?_)
      (try dsimp only [Blocks.get]); c0_hstraight
      refine wp_jnz_split' (fun har2Raw => ?_) (fun hNotAr2Raw => ?_)
      · have har2 : (nrF.op_ar >>> 16) = 2#32 := beq_iff_eq.mp har2Raw
        ld_nr_a0_e nrF hmNF; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun ha0B => ?_)
        have ha0Lt : nrF.a0.toNat < ($selfId).toNat := bv32_ule_false ha0B
        ld_nr_a1_e nrF hmNF; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun ha1B => ?_)
        have ha1Lt : nrF.a1.toNat < ($selfId).toNat := bv32_ule_false ha1B
        c0_hfast_nogrp_nobound
        apply hJFr2 (); have hsLt := $hsortLt
        cases hisC : ($isCertW != 0#32) <;>
          (rw [hisC] at hsLt
           exact ⟨hsLt, $harLe3, Or.inr (Or.inr (Or.inl ⟨har2, ha0Lt, ha1Lt⟩))⟩)
      · have harNe2 : (nrF.op_ar >>> 16) ≠ 2#32 := beq_eq_false_iff_ne.mp hNotAr2Raw
        have har3 : (nrF.op_ar >>> 16) = 3#32 :=
          bv32_eq3_of_le_ne $harLe3 harNe0 harNe1 harNe2
        ld_nr_a1_e nrF hmNF; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun ha1B => ?_)
        have ha1Ge3 : 3 ≤ nrF.a1.toNat := bv32_ult_false ha1B
        ld_nr_a0_e nrF hmNF; ld_nr_a1_e nrF hmNF; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hpbB => ?_)
        have hlocNP' : _ = (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).2.2.1 := $hlocNP
        have ha01Le : nrF.a0.toNat + nrF.a1.toNat ≤
            (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).2.2.1 := by
          have h1 := bv64_ult_sw32_rhs_false hpbB
          rwa [bv64_sw32_add_toNat', hlocNP'] at h1
        obtain ⟨Rbuf, hmBuf⟩ := ($hlpB).2.2.2.2.2.2 ($hhm).elim
        ld_nr_a0_e nrF hmNF; ld_nr_a1_e nrF hmNF
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hPoolLt
        refine ⟨if ($isCertW != 0#32) then $certPtr else $in0Ptr,
          (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).1,
          (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).2.1 / 4,
          Rbuf, ($hlpB).2.2.1, ($hlpB).1,
          by have := nrF.a1.isLt; change nrF.a1.toNat ≤ 4294967295; omega,
          by have := ($hlpB).2.2.2.1; omega,
          hmBuf, fun rp hrp01 hrp1 => ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hrpB => ?_)
        c0_hfast_nogrp_nobound
        apply hJFr2 (); have hplt := hrp1 (r01_eq1_of_nz' hrp01 hrpB)
        have hsLt := $hsortLt
        cases hisC : ($isCertW != 0#32) <;>
          (rw [hisC] at hsLt ha01Le hplt
           exact ⟨hsLt, $harLe3, Or.inr (Or.inr (Or.inr ⟨har3, ha1Ge3, ha01Le, hplt⟩))⟩)))

local macro "step_op_core_pur_ite_e" in0Ptr:ident certPtr:ident isCertW:ident selfId:ident
    in0:ident cert:ident R:ident nr:ident t:ident hmodeNe0:ident hctx:ident hdag:ident
    hselfLt:ident hfr:ident hnotDtQ:ident hlpB:ident hhm:ident herr0:ident hQ:ident
    hCore:ident hAddr:ident hRd32:ident hg:ident hopPI:ident : tactic =>
  `(tactic| (
  (try dsimp only [Blocks.get])
  have hopCtx := rawOpNodeCtx_of_rawNodeCtxUpToMode $hctx
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hCore
  refine ⟨$in0, $cert, $R, hopCtx, $hfr, ($hhm).elim, fun rC hrC01 hrC1 => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hrCB => ?_)
  have hokCore := hrC1 (r01_eq1_of_nz' hrC01 hrCB)
  let declSp := rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat ($nr).sort_id.toNat
  c0_hstraight
  refine wp_join0_same
    (RawOpCoreArrGuardOk $in0 $cert (rawOpChildren ($t).1 (($t).2.1 / 4) $nr)
      (($nr).op_ar &&& 0xFFFF#32) declSp ($nr).sort_id.toNat)
    (fun _ hguard => ?_) (fun _ hJOut => ?_)
  { c0_hfast_nogrp_nobound
    exact $hQ 1#64 (Or.inr rfl) fun _ =>
      rawOneNodeOkMode_of_core $hmodeNe0 $hfr $hnotDtQ $hg hokCore hguard }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hPurB => ?_) (fun hnPurB => ?_)
  · have hopPur : (($nr).op_ar &&& 0xFFFF#32) = 0x0090#32 := beq_iff_eq.mp hPurB
    refine wp_join0_same
      ((declSp >>> 32) = 4#64 →
        (rawNodeRec $in0 $cert ($nr).a0.toNat).sort_id.toNat = ($nr).sort_id.toNat)
      (fun _ hp => ?_) (fun _ hJP => ?_)
    { c0_hfast_nogrp_nobound
      apply hJOut; dsimp only [RawOpCoreArrGuardOk]
      refine ⟨fun _ h4 c hc => ?_, fun h => absurd (hopPur.symm.trans h) (by decide),
        fun h => by rcases h with h | h <;> exact absurd (hopPur.symm.trans h) (by decide)⟩
      have hokP : RawOpCoreOk $in0 $cert
          (rawOpChildren (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).1
            ((rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).2.1 / 4)
            (rawNodeRec $in0 $cert ($selfId).toNat))
          0x0090#32 declSp := by rw [← hopPur]; exact hokCore
      rcases rawOpCoreOk_purify_props hopCtx $hfr hopPur hokP with ⟨hch, _⟩
      have hc' : c ∈ [($nr).a0.toNat] := by rwa [← hch]
      rw [List.mem_singleton.mp hc']; exact hp h4 }
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun hn4B => ?_)
    rotate_left
    { have hn4 : (declSp >>> 32) ≠ 4#64 :=
        of_decide_eq_false
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
      c0_hfast_nogrp_nobound; apply hJP; exact fun h4 => absurd h4 hn4 }
    have hokP : RawOpCoreOk $in0 $cert
        (rawOpChildren (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).1
          ((rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).2.1 / 4)
          (rawNodeRec $in0 $cert ($selfId).toNat))
        0x0090#32 declSp := by rw [← hopPur]; exact hokCore
    rcases rawOpCoreOk_purify_props hopCtx $hfr hopPur hokP with ⟨_, ha0B⟩
    obtain ⟨RnS, hmNS⟩ := focus_rawNodeRec $hdag $hselfLt ($hhm).elim
    ld_nr_a0_e $nr hmNS
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
    refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, ha0B, ($hhm).elim, ?_⟩
    obtain ⟨Rc0, hmC0⟩ := focus_rawNodeRec $hdag ha0B ($hhm).elim
    let c0r := rawNodeRec $in0 $cert ($nr).a0.toNat
    ld_nr_sid_e c0r hmC0; ld_nr_sid_e $nr hmNS; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun heqB => ?_)
    have heq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heqB)
    c0_hfast_nogrp_nobound; apply hJP; exact fun _ => heq
  · have hopNePur : (($nr).op_ar &&& 0xFFFF#32) ≠ 0x0090#32 := beq_eq_false_iff_ne.mp hnPurB
    refine wp_join0_same
      (RawOpCoreArrGuardOk $in0 $cert (rawOpChildren ($t).1 (($t).2.1 / 4) $nr)
        (($nr).op_ar &&& 0xFFFF#32) declSp ($nr).sort_id.toNat)
      (fun _ hg2 => ?_) (fun _ hJOut2 => ?_)
    { c0_hfast_nogrp_nobound; apply hJOut; exact hg2 }
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun hIteB => ?_) (fun hnIteB => ?_)
    rotate_left
    { exact False.elim (($hopPI).elim hopNePur (beq_eq_false_iff_ne.mp hnIteB)) }
    have hopIte : (($nr).op_ar &&& 0xFFFF#32) = 0x000F#32 := beq_iff_eq.mp hIteB
    have hokI : RawOpCoreOk $in0 $cert
        (rawOpChildren (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).1
          ((rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).2.1 / 4)
          (rawNodeRec $in0 $cert ($selfId).toNat))
        0x000F#32 declSp := by rw [← hopIte]; exact hokCore
    rcases rawOpCoreOk_ite_props hopCtx $hfr hokI with ⟨ha03Le, hch3, hc1B, hc2B⟩
    let c1 := u32AtBytes ($t).1 (($t).2.1 / 4 + ($nr).a0.toNat + 1)
    let c2 := u32AtBytes ($t).1 (($t).2.1 / 4 + ($nr).a0.toNat + 2)
    refine wp_join0_same
      ((declSp >>> 32) = 4#64 →
        (rawNodeRec $in0 $cert c1).sort_id.toNat = ($nr).sort_id.toNat ∧
        (rawNodeRec $in0 $cert c2).sort_id.toNat = ($nr).sort_id.toNat)
      (fun _ hite => ?_) (fun _ hJI => ?_)
    { c0_hfast_nogrp_nobound
      apply hJOut2; dsimp only [RawOpCoreArrGuardOk]
      refine ⟨fun h => absurd h hopNePur, fun _ h4 a0 a1 a2 hEq => ?_,
        fun h => by rcases h with h | h <;> exact absurd (hopIte.symm.trans h) (by decide)⟩
      rw [hch3] at hEq; injection hEq with _ htl; injection htl with h1 htl2
      injection htl2 with h2 _; subst h1; subst h2; exact hite h4 }
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun hn4B => ?_)
    rotate_left
    { have hn4 : (declSp >>> 32) ≠ 4#64 :=
        of_decide_eq_false
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
      c0_hfast_nogrp_nobound; apply hJI; exact fun h4 => absurd h4 hn4 }
    obtain ⟨RnS, hmNS⟩ := focus_rawNodeRec $hdag $hselfLt ($hhm).elim
    obtain ⟨Rbuf, hmBuf⟩ := ($hlpB).2.2.2.2.2.2 ($hhm).elim
    have ha0p1 : (BitVec.setWidth 64 ($nr).a0 + (1 : Val i64)).toNat = ($nr).a0.toNat + 1 :=
      bv64_sw32_add_c_toNat' ($nr).a0 (by decide)
    have ha0p2 : (BitVec.setWidth 64 ($nr).a0 + (2 : Val i64)).toNat = ($nr).a0.toNat + 2 :=
      bv64_sw32_add_c_toNat' ($nr).a0 (by decide)
    ld_nr_a0_e $nr hmNS
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hRd32
    refine ⟨if ($isCertW != 0#32) then $certPtr else $in0Ptr, ($t).1, ($t).2.1 / 4, Rbuf,
      ($hlpB).2.2.1, ($hlpB).1,
      by rw [ha0p1]; have : ($nr).a0.toNat + 3 ≤ ($t).2.2.1 := ha03Le
         have : 4 * (($t).2.1 / 4 + ($t).2.2.1) ≤ ($t).1.length := ($hlpB).2.2.2.1; omega,
      hmBuf, ?_⟩
    ld_nr_a0_e $nr hmNS
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hRd32
    refine ⟨if ($isCertW != 0#32) then $certPtr else $in0Ptr, ($t).1, ($t).2.1 / 4, Rbuf,
      ($hlpB).2.2.1, ($hlpB).1,
      by rw [ha0p2]; have : ($nr).a0.toNat + 3 ≤ ($t).2.2.1 := ha03Le
         have : 4 * (($t).2.1 / 4 + ($t).2.2.1) ≤ ($t).1.length := ($hlpB).2.2.2.1; omega,
      hmBuf, ?_⟩
    rw [ha0p1, ha0p2, ← Nat.add_assoc, ← Nat.add_assoc]
    have hc1Mod : (BitVec.ofNat 32 c1).toNat = c1 := bv32_ofNat_u32_toNat' _ _
    have hc2Mod : (BitVec.ofNat 32 c2).toNat = c2 := bv32_ofNat_u32_toNat' _ _
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
    refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, by rw [hc1Mod]; exact hc1B, ($hhm).elim, ?_⟩
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
    refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, by rw [hc2Mod]; exact hc2B, ($hhm).elim, ?_⟩
    rw [hc1Mod, hc2Mod]
    obtain ⟨Rc1, hmC1⟩ := focus_rawNodeRec $hdag hc1B ($hhm).elim
    obtain ⟨Rc2, hmC2⟩ := focus_rawNodeRec $hdag hc2B ($hhm).elim
    let c1r := rawNodeRec $in0 $cert c1
    let c2r := rawNodeRec $in0 $cert c2
    ld_nr_sid_e c1r hmC1; ld_nr_sid_e $nr hmNS; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun he1B => ?_)
    have he1 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp he1B)
    ld_nr_sid_e c2r hmC2; ld_nr_sid_e $nr hmNS; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun he2B => ?_)
    have he2 := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp he2B)
    c0_hfast_nogrp_nobound; apply hJI; exact fun _ => ⟨he1, he2⟩))

local macro "step_op_array_arms_e" in0Ptr:ident certPtr:ident isCertW:ident _selfId:ident
    mode:ident m:ident in0:ident cert:ident R:ident nr:ident t:ident hmodeNe0:ident hctx:ident
    hdag:ident hselfLt:ident hsortLt:ident hfr:ident hnotDtQ:ident hlpB:ident hhm:ident
    herr0:ident hQ:ident hAddr:ident hSortPk:ident hRd32:ident hg:ident : tactic => `(tactic| (
  (try dsimp only [Blocks.get])
  have hopCtx := rawOpNodeCtx_of_rawNodeCtxUpToMode $hctx
  obtain ⟨RbothA, hmBothA⟩ := focus_probHdr_and_rawNodeRec $hdag $hselfLt ($hhm).elim
  have hmPhA := sep_assoc_r hmBothA
  have hmNSA := sep_flip2 hmBothA
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hsubB => ?_)
  have hsub : modeAllowSubExt $mode = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hsubB)
  c0_hstraight
  refine wp_jnz_split' (fun hSelB => ?_) (fun hnSelB => ?_)
  · -- Arm 1: `ARRAY_SELECT (0x0080)`
    have hopSel : (($nr).op_ar &&& 0xFFFF#32) = 0x0080#32 := beq_iff_eq.mp hSelB
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun har2B => ?_)
    have har2 : (($nr).op_ar >>> 16) = 2#32 := bne_eq_false_iff_eq.mp har2B
    rcases rawOpFramedAt_ar2_children hopCtx $hfr har2 with ⟨hch2, ha0B, ha0S, ha1B, ha1S⟩
    ld_nr_a0_e $nr hmNSA
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
    refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, ha0B, ($hhm).elim, ?_⟩
    ld_nr_a1_e $nr hmNSA
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
    refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, ha1B, ($hhm).elim, ?_⟩
    obtain ⟨Ra0, hmA0⟩ := focus_rawNodeRec $hdag ha0B ($hhm).elim
    obtain ⟨Ra1, hmA1⟩ := focus_rawNodeRec $hdag ha1B ($hhm).elim
    let arrNr := rawNodeRec $in0 $cert ($nr).a0.toNat
    let idxNr := rawNodeRec $in0 $cert ($nr).a1.toNat
    ld_nr_sid_e arrNr hmA0
    obtain ⟨Rsort, hmSort0⟩ := rawDag_focus_sort $hdag ha0S ($hhm).elim
    have hmAsr := sep_flip2 hmSort0
    refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
      (fun sa m' => m' = $m ∧ sa = rawSortAddr $in0Ptr $certPtr $in0 arrNr.sort_id.toNat)
      (fun _ sa m' ⟨hm', hsa⟩ => ?_) (fun _ hJS => ?_)
    rotate_left
    { join_sort_addr_e $in0Ptr $certPtr $in0 $m hmPhA arrNr hJS }
    subst hm'; subst hsa
    let asr := rawSortRec $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat arrNr.sort_id.toNat
    ld_sr_kind_e asr hmAsr; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hk4B => ?_)
    have hk4 : asr.kind = 4#32 := bne_eq_false_iff_eq.mp hk4B
    rcases rawNodeCtxUpToMode_sortRec_ok $hmodeNe0 $hctx ha0S hk4 with ⟨_, _, hasrAB, hasrBB⟩
    ld_ph_nsorts_e hmPhA; ld_nr_sid_e idxNr hmA1
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
    refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, ha1S, ($hhm).elim, ?_⟩
    ld_ph_nsorts_e hmPhA; ld_sr_a_e asr hmAsr
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
    refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, hasrAB, ($hhm).elim, ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hidxSpB => ?_)
    have hidxSp : rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat idxNr.sort_id.toNat =
        rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat asr.a.toNat :=
      bne_eq_false_iff_eq.mp hidxSpB
    c0_hstraight
    refine wp_join0_same
      ((rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat idxNr.sort_id.toNat >>> 32) =
          4#64 → idxNr.sort_id.toNat = asr.a.toNat)
      (fun _ hidxArr => ?_) (fun _ hJIdx => ?_)
    rotate_left
    { refine wp_jnz_split' (fun _ => ?_) (fun hn4B => by
        have hn4 := of_decide_eq_false
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
        c0_hfast_nogrp_nobound; exact hJIdx (fun h4 => absurd h4 hn4))
      ld_nr_sid_e idxNr hmA1; ld_sr_a_e asr hmAsr; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun heqB => by
        have heq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heqB)
        c0_hfast_nogrp_nobound; exact hJIdx (fun _ => heq)) }
    ld_ph_nsorts_e hmPhA; ld_sr_b_e asr hmAsr
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
    refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, hasrBB, ($hhm).elim, ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hretSpB => ?_)
    have hretSp : rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat ($nr).sort_id.toNat =
        rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat asr.b.toNat :=
      bne_eq_false_iff_eq.mp hretSpB
    c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun hn4B => by
      have hn4 := of_decide_eq_false
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
      c0_hfast_nogrp_nobound
      exact $hQ 1#64 (Or.inr rfl) fun _ =>
        rawOneNodeOkMode_of_array $hmodeNe0 hsub $hfr $hnotDtQ $hg
          (Or.inl ⟨hopSel, ($nr).a0.toNat, ($nr).a1.toNat, hch2, hk4, ⟨hidxSp, hidxArr⟩,
            ⟨hretSp, fun h4 => absurd h4 hn4⟩⟩))
    ld_nr_sid_e $nr hmNSA; ld_sr_b_e asr hmAsr; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun heqB => by
      have heq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heqB)
      c0_hfast_nogrp_nobound
      exact $hQ 1#64 (Or.inr rfl) fun _ =>
        rawOneNodeOkMode_of_array $hmodeNe0 hsub $hfr $hnotDtQ $hg
          (Or.inl ⟨hopSel, ($nr).a0.toNat, ($nr).a1.toNat, hch2, hk4, ⟨hidxSp, hidxArr⟩,
            ⟨hretSp, fun _ => heq⟩⟩))
  · have hopNeSel : (($nr).op_ar &&& 0xFFFF#32) ≠ 0x0080#32 := beq_eq_false_iff_ne.mp hnSelB
    c0_hstraight
    refine wp_jnz_split' (fun hStoB => ?_) (fun hnStoB => ?_)
    · -- Arm 2: `ARRAY_STORE (0x0081)`
      have hopSto : (($nr).op_ar &&& 0xFFFF#32) = 0x0081#32 := beq_iff_eq.mp hStoB
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun har3B => ?_)
      have har3 : (($nr).op_ar >>> 16) = 3#32 := bne_eq_false_iff_eq.mp har3B
      ld_nr_a1_e $nr hmNSA; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun ha13B => ?_)
      have ha1_3 : ($nr).a1 = 3#32 := bne_eq_false_iff_eq.mp ha13B
      rcases rawOpFramedAt_ar3_cnt3_children hopCtx $hfr har3 ha1_3 with
        ⟨ha03Le, hch3, hc0B, hc0S, hc1B, hc1S, hc2B, hc2S⟩
      obtain ⟨Rbuf, hmBuf⟩ := ($hlpB).2.2.2.2.2.2 ($hhm).elim
      have ha0p1 : (BitVec.setWidth 64 ($nr).a0 + (1 : Val i64)).toNat = ($nr).a0.toNat + 1 :=
        bv64_sw32_add_c_toNat' ($nr).a0 (by decide)
      have ha0p2 : (BitVec.setWidth 64 ($nr).a0 + (2 : Val i64)).toNat = ($nr).a0.toNat + 2 :=
        bv64_sw32_add_c_toNat' ($nr).a0 (by decide)
      ld_nr_a0_e $nr hmNSA
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hRd32
      refine ⟨if ($isCertW != 0#32) then $certPtr else $in0Ptr, ($t).1, ($t).2.1 / 4, Rbuf,
        ($hlpB).2.2.1, ($hlpB).1,
        by rw [bv32_setWidth64_toNat]; have : ($nr).a0.toNat + 3 ≤ ($t).2.2.1 := ha03Le
           have : 4 * (($t).2.1 / 4 + ($t).2.2.1) ≤ ($t).1.length := ($hlpB).2.2.2.1; omega,
        hmBuf, ?_⟩
      ld_nr_a0_e $nr hmNSA
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hRd32
      refine ⟨if ($isCertW != 0#32) then $certPtr else $in0Ptr, ($t).1, ($t).2.1 / 4, Rbuf,
        ($hlpB).2.2.1, ($hlpB).1,
        by rw [ha0p1]; have : ($nr).a0.toNat + 3 ≤ ($t).2.2.1 := ha03Le
           have : 4 * (($t).2.1 / 4 + ($t).2.2.1) ≤ ($t).1.length := ($hlpB).2.2.2.1; omega,
        hmBuf, ?_⟩
      ld_nr_a0_e $nr hmNSA
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hRd32
      refine ⟨if ($isCertW != 0#32) then $certPtr else $in0Ptr, ($t).1, ($t).2.1 / 4, Rbuf,
        ($hlpB).2.2.1, ($hlpB).1,
        by rw [ha0p2]; have : ($nr).a0.toNat + 3 ≤ ($t).2.2.1 := ha03Le
           have : 4 * (($t).2.1 / 4 + ($t).2.2.1) ≤ ($t).1.length := ($hlpB).2.2.2.1; omega,
        hmBuf, ?_⟩
      rw [bv32_setWidth64_toNat, ha0p1, ha0p2, ← Nat.add_assoc, ← Nat.add_assoc]
      let arrC := u32AtBytes ($t).1 (($t).2.1 / 4 + ($nr).a0.toNat)
      let idxC := u32AtBytes ($t).1 (($t).2.1 / 4 + ($nr).a0.toNat + 1)
      let valC := u32AtBytes ($t).1 (($t).2.1 / 4 + ($nr).a0.toNat + 2)
      have hc0Mod : (BitVec.ofNat 32 arrC).toNat = arrC := bv32_ofNat_u32_toNat' _ _
      have hc1Mod : (BitVec.ofNat 32 idxC).toNat = idxC := bv32_ofNat_u32_toNat' _ _
      have hc2Mod : (BitVec.ofNat 32 valC).toNat = valC := bv32_ofNat_u32_toNat' _ _
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
      refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, by rw [hc0Mod]; exact hc0B, ($hhm).elim, ?_⟩
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
      refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, by rw [hc1Mod]; exact hc1B, ($hhm).elim, ?_⟩
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
      refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, by rw [hc2Mod]; exact hc2B, ($hhm).elim, ?_⟩
      rw [hc0Mod, hc1Mod, hc2Mod]
      obtain ⟨Ra0, hmA0⟩ := focus_rawNodeRec $hdag hc0B ($hhm).elim
      obtain ⟨Ra1, hmA1⟩ := focus_rawNodeRec $hdag hc1B ($hhm).elim
      obtain ⟨Ra2, hmA2⟩ := focus_rawNodeRec $hdag hc2B ($hhm).elim
      let arrNr := rawNodeRec $in0 $cert arrC
      let idxNr := rawNodeRec $in0 $cert idxC
      let valNr := rawNodeRec $in0 $cert valC
      ld_nr_sid_e arrNr hmA0; ld_nr_sid_e $nr hmNSA; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hselfEqB => ?_)
      have hselfEq : ($nr).sort_id.toNat = arrNr.sort_id.toNat :=
        congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hselfEqB)
      obtain ⟨Rsort, hmSort0⟩ := rawDag_focus_sort $hdag hc0S ($hhm).elim
      have hmAsr := sep_flip2 hmSort0
      refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
        (fun sa m' => m' = $m ∧ sa = rawSortAddr $in0Ptr $certPtr $in0 arrNr.sort_id.toNat)
        (fun _ sa m' ⟨hm', hsa⟩ => ?_) (fun _ hJS => ?_)
      rotate_left
      { join_sort_addr_e $in0Ptr $certPtr $in0 $m hmPhA arrNr hJS }
      subst hm'; subst hsa
      let asr := rawSortRec $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat arrNr.sort_id.toNat
      ld_sr_kind_e asr hmAsr; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hk4B => ?_)
      have hk4 : asr.kind = 4#32 := bne_eq_false_iff_eq.mp hk4B
      rcases rawNodeCtxUpToMode_sortRec_ok $hmodeNe0 $hctx hc0S hk4 with ⟨_, _, hasrAB, hasrBB⟩
      ld_ph_nsorts_e hmPhA; ld_nr_sid_e idxNr hmA1
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
      refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, hc1S, ($hhm).elim, ?_⟩
      ld_ph_nsorts_e hmPhA; ld_sr_a_e asr hmAsr
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
      refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, hasrAB, ($hhm).elim, ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hidxSpB => ?_)
      have hidxSp :
          rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat idxNr.sort_id.toNat =
          rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat asr.a.toNat :=
        bne_eq_false_iff_eq.mp hidxSpB
      c0_hstraight
      refine wp_join0_same
        ((rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat idxNr.sort_id.toNat >>> 32) =
            4#64 → idxNr.sort_id.toNat = asr.a.toNat)
        (fun _ hidxArr => ?_) (fun _ hJIdx => ?_)
      rotate_left
      { refine wp_jnz_split' (fun _ => ?_) (fun hn4B => by
          have hn4 := of_decide_eq_false
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
          c0_hfast_nogrp_nobound; exact hJIdx (fun h4 => absurd h4 hn4))
        ld_nr_sid_e idxNr hmA1; ld_sr_a_e asr hmAsr; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun heqB => by
          have heq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heqB)
          c0_hfast_nogrp_nobound; exact hJIdx (fun _ => heq)) }
      ld_ph_nsorts_e hmPhA; ld_nr_sid_e valNr hmA2
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
      refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, hc2S, ($hhm).elim, ?_⟩
      ld_ph_nsorts_e hmPhA; ld_sr_b_e asr hmAsr
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
      refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, hasrBB, ($hhm).elim, ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hvalSpB => ?_)
      have hvalSp :
          rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat valNr.sort_id.toNat =
          rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat asr.b.toNat :=
        bne_eq_false_iff_eq.mp hvalSpB
      c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun hn4B => by
        have hn4 := of_decide_eq_false
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
        c0_hfast_nogrp_nobound
        exact $hQ 1#64 (Or.inr rfl) fun _ =>
          rawOneNodeOkMode_of_array $hmodeNe0 hsub $hfr $hnotDtQ $hg
            (Or.inr (Or.inl ⟨hopSto, arrC, idxC, valC, hch3, hselfEq, hk4, ⟨hidxSp, hidxArr⟩,
              ⟨hvalSp, fun h4 => absurd h4 hn4⟩⟩)))
      ld_nr_sid_e valNr hmA2; ld_sr_b_e asr hmAsr; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun heqB => by
        have heq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heqB)
        c0_hfast_nogrp_nobound
        exact $hQ 1#64 (Or.inr rfl) fun _ =>
          rawOneNodeOkMode_of_array $hmodeNe0 hsub $hfr $hnotDtQ $hg
            (Or.inr (Or.inl ⟨hopSto, arrC, idxC, valC, hch3, hselfEq, hk4, ⟨hidxSp, hidxArr⟩,
              ⟨hvalSp, fun _ => heq⟩⟩)))
    · have hopNeSto : (($nr).op_ar &&& 0xFFFF#32) ≠ 0x0081#32 := beq_eq_false_iff_ne.mp hnStoB
      c0_hstraight
      refine wp_jnz_split' (fun hCstB => ?_) (fun hnCstB => ?_)
      · -- Arm 3: `ARRAY_CONST (0x0082)`
        have hopCst : (($nr).op_ar &&& 0xFFFF#32) = 0x0082#32 := beq_iff_eq.mp hCstB
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun har1B => ?_)
        have har1 : (($nr).op_ar >>> 16) = 1#32 := bne_eq_false_iff_eq.mp har1B
        rcases rawOpFramedAt_ar1_child hopCtx $hfr har1 with ⟨hch1, ha0B, ha0S⟩
        ld_nr_a0_e $nr hmNSA
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
        refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, ha0B, ($hhm).elim, ?_⟩
        obtain ⟨Ra0, hmA0⟩ := focus_rawNodeRec $hdag ha0B ($hhm).elim
        let valNr := rawNodeRec $in0 $cert ($nr).a0.toNat
        ld_nr_sid_e $nr hmNSA
        obtain ⟨Rsort, hmSort0⟩ := rawDag_focus_sort $hdag $hsortLt ($hhm).elim
        have hmSsr := sep_flip2 hmSort0
        refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
          (fun sa m' => m' = $m ∧ sa = rawSortAddr $in0Ptr $certPtr $in0 ($nr).sort_id.toNat)
          (fun _ sa m' ⟨hm', hsa⟩ => ?_) (fun _ hJS => ?_)
        rotate_left
        { join_sort_addr_e $in0Ptr $certPtr $in0 $m hmPhA $nr hJS }
        subst hm'; subst hsa
        let ssr := rawSortRec $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat ($nr).sort_id.toNat
        ld_sr_kind_e ssr hmSsr; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hk4B => ?_)
        have hk4 : ssr.kind = 4#32 := bne_eq_false_iff_eq.mp hk4B
        rcases rawNodeCtxUpToMode_sortRec_ok $hmodeNe0 $hctx $hsortLt hk4 with ⟨_, _, _, hssrBB⟩
        ld_ph_nsorts_e hmPhA; ld_nr_sid_e valNr hmA0
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
        refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, ha0S, ($hhm).elim, ?_⟩
        ld_ph_nsorts_e hmPhA; ld_sr_b_e ssr hmSsr
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
        refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, hssrBB, ($hhm).elim, ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hvalSpB => ?_)
        have hvalSp :
            rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat valNr.sort_id.toNat =
            rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat ssr.b.toNat :=
          bne_eq_false_iff_eq.mp hvalSpB
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_) (fun hn4B => by
          have hn4 := of_decide_eq_false
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
          c0_hfast_nogrp_nobound
          exact $hQ 1#64 (Or.inr rfl) fun _ =>
            rawOneNodeOkMode_of_array $hmodeNe0 hsub $hfr $hnotDtQ $hg
              (Or.inr (Or.inr (Or.inl ⟨hopCst, ($nr).a0.toNat, hch1, hk4,
                ⟨hvalSp, fun h4 => absurd h4 hn4⟩⟩))))
        ld_nr_sid_e valNr hmA0; ld_sr_b_e ssr hmSsr; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun heqB => by
          have heq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heqB)
          c0_hfast_nogrp_nobound
          exact $hQ 1#64 (Or.inr rfl) fun _ =>
            rawOneNodeOkMode_of_array $hmodeNe0 hsub $hfr $hnotDtQ $hg
              (Or.inr (Or.inr (Or.inl ⟨hopCst, ($nr).a0.toNat, hch1, hk4,
                ⟨hvalSp, fun _ => heq⟩⟩))))
      · -- Arm 4: `ARRAY_DEQ_DIFF (0x0094)`
        have hopNeCst : (($nr).op_ar &&& 0xFFFF#32) ≠ 0x0082#32 := beq_eq_false_iff_ne.mp hnCstB
        have hopDeq : (($nr).op_ar &&& 0xFFFF#32) = 0x0094#32 := by
          have hg' := $hg
          rcases hg' with ⟨hlo, hhi⟩ | h94
          · exfalso
            dsimp only [$nr:ident] at hopNeSel hopNeSto hopNeCst
            have : (($nr).op_ar &&& 0xFFFF#32).toNat ≠ 0x80 := fun h =>
              hopNeSel (BitVec.eq_of_toNat_eq h)
            have : (($nr).op_ar &&& 0xFFFF#32).toNat ≠ 0x81 := fun h =>
              hopNeSto (BitVec.eq_of_toNat_eq h)
            have : (($nr).op_ar &&& 0xFFFF#32).toNat ≠ 0x82 := fun h =>
              hopNeCst (BitVec.eq_of_toNat_eq h)
            dsimp only [$nr:ident] at *; omega
          · exact h94
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun har2B => ?_)
        have har2 : (($nr).op_ar >>> 16) = 2#32 := bne_eq_false_iff_eq.mp har2B
        rcases rawOpFramedAt_ar2_children hopCtx $hfr har2 with ⟨hch2, ha0B, ha0S, ha1B, _⟩
        ld_nr_a0_e $nr hmNSA
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
        refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, ha0B, ($hhm).elim, ?_⟩
        ld_nr_a1_e $nr hmNSA
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
        refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, ha1B, ($hhm).elim, ?_⟩
        obtain ⟨Ra0, hmA0⟩ := focus_rawNodeRec $hdag ha0B ($hhm).elim
        obtain ⟨Ra1, hmA1⟩ := focus_rawNodeRec $hdag ha1B ($hhm).elim
        let aNr := rawNodeRec $in0 $cert ($nr).a0.toNat
        let bNr := rawNodeRec $in0 $cert ($nr).a1.toNat
        ld_nr_sid_e aNr hmA0; ld_nr_sid_e bNr hmA1; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun habB => ?_)
        have habEq : aNr.sort_id.toNat = bNr.sort_id.toNat :=
          congrArg BitVec.toNat (bne_eq_false_iff_eq.mp habB)
        obtain ⟨Rsort, hmSort0⟩ := rawDag_focus_sort $hdag ha0S ($hhm).elim
        have hmAsr := sep_flip2 hmSort0
        refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
          (fun sa m' => m' = $m ∧ sa = rawSortAddr $in0Ptr $certPtr $in0 aNr.sort_id.toNat)
          (fun _ sa m' ⟨hm', hsa⟩ => ?_) (fun _ hJS => ?_)
        rotate_left
        { join_sort_addr_e $in0Ptr $certPtr $in0 $m hmPhA aNr hJS }
        subst hm'; subst hsa
        let asr := rawSortRec $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat aNr.sort_id.toNat
        ld_sr_kind_e asr hmAsr; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hk4B => ?_)
        have hk4 : asr.kind = 4#32 := bne_eq_false_iff_eq.mp hk4B
        rcases rawNodeCtxUpToMode_sortRec_ok $hmodeNe0 $hctx ha0S hk4 with ⟨_, _, hasrAB, _⟩
        ld_ph_nsorts_e hmPhA; ld_sr_a_e asr hmAsr
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
        refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, hasrAB, ($hhm).elim, ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hretSpB => ?_)
        have hretSp :
            rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat ($nr).sort_id.toNat =
            rawSortPack $in0 $cert (probHdrAt $in0).toWire.nSorts.toNat asr.a.toNat :=
          bne_eq_false_iff_eq.mp hretSpB
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_) (fun hn4B => by
          have hn4 := of_decide_eq_false
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
          c0_hfast_nogrp_nobound
          exact $hQ 1#64 (Or.inr rfl) fun _ =>
            rawOneNodeOkMode_of_array $hmodeNe0 hsub $hfr $hnotDtQ $hg
              (Or.inr (Or.inr (Or.inr ⟨hopDeq, ($nr).a0.toNat, ($nr).a1.toNat, hch2, habEq, hk4,
                ⟨hretSp, fun h4 => absurd h4 hn4⟩⟩))))
        ld_nr_sid_e $nr hmNSA; ld_sr_a_e asr hmAsr; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun heqB => by
          have heq := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heqB)
          c0_hfast_nogrp_nobound
          exact $hQ 1#64 (Or.inr rfl) fun _ =>
            rawOneNodeOkMode_of_array $hmodeNe0 hsub $hfr $hnotDtQ $hg
              (Or.inr (Or.inr (Or.inr ⟨hopDeq, ($nr).a0.toNat, ($nr).a1.toNat, hch2, habEq, hk4,
                ⟨hretSp, fun _ => heq⟩⟩))))))

local macro "step_one_node_ar3_prefix_e" in0Ptr:ident certPtr:ident isCertW:ident selfId:ident
    in0:ident cert:ident R:ident nr:ident t:ident hmodeNe0:ident harLe3:ident hnotDtQ:ident
    _hctx:ident hdag:ident hselfLt:ident hsortLt:ident hfr:ident hlpB:ident hhm:ident herr0:ident
    hAddr:ident hSortPk:ident hPoolBase:ident hPoolLt:ident : tactic => `(tactic| (
  c0_hstraight
  refine wp_jnz_split' (fun hm0B =>
    absurd
      (of_decide_eq_true (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hm0B; exact hm0B))
      $hmodeNe0) (fun _ => ?_)
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hAddr
  refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, $hselfLt, ($hhm).elim, ?_⟩
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec $hdag $hselfLt ($hhm).elim
  have hmPh := sep_assoc_r hmBoth
  have hmNode := sep_flip2 hmBoth
  ld_ph_e 8 CpcProbHdr.slice_n_sorts hmPh
  ld_ph_e 20 CpcProbHdr.slice_n_pool hmPh
  ld_ph_e 24 CpcProbHdr.slice_n_lit hmPh
  c0_hstraight
  refine wp_join_same (ts := [i32, i32, i32])
    (fun (sortB, locNP, locNL, ()) =>
      sortB.toNat = rawSortBound ($isCertW != 0#32) $in0 $cert ∧
      locNP.toNat = (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).2.2.1 ∧
      locNL.toNat = (rawLocalPoolLit ($isCertW != 0#32) $in0 $cert).2.2.2.2)
    (fun _ (sortB, locNP, _locNL, ()) ⟨hsortB, hlocNP, _hlocNL⟩ => ?_) (fun _ hJH => ?_)
  rotate_left
  { refine wp_jnz_split' (fun hcB => ?_) (fun h0B => ?_)
    · have hisC : ($isCertW != 0#32) = true := bne_iff_ne.mpr (of_decide_eq_true hcB)
      have hcBnd := ($hdag).2.2; simp only [hisC, ↓reduceIte] at hcBnd
      have hmCh := bytes_focus_certHdr hcBnd.1.1 (by have := hcBnd.2.1; omega)
        (cpcBufs_cert hisC ($hhm).elim)
      ld_ph_e 8 CpcProbHdr.slice_n_sorts hmPh
      ld_ch_e 8 CpcCertHdr.slice_n_sorts_x hmCh
      ld_ch_e 20 CpcCertHdr.slice_n_pool_x hmCh
      ld_ch_e 24 CpcCertHdr.slice_n_lit_x hmCh
      c0_hfast_nogrp_nobound
      have hsum := bv32_add_toNat_lt (a := (probHdrAt $in0).n_sorts)
        (b := (certHdrAt $cert).n_sorts_x)
        (by change (probHdrAt $in0).toWire.nSorts.toNat +
              (certHdrAt $cert).toWire.nSortsX.toNat < 4294967295
            simpa [noneId] using hcBnd.2.2.1)
      apply hJH; simp only [rawSortBound, rawLocalPoolLit, hisC, ↓reduceIte]
      exact ⟨hsum, rfl, rfl⟩
    · have hw0 : $isCertW = 0#32 := bne_eq_false_iff_eq.mp h0B
      c0_hfast_nogrp_nobound; apply hJH
      simp only [hw0, bne_self_eq_false, rawSortBound, rawLocalPoolLit,
        Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩ }
  (try dsimp only [Blocks.get])
  ld_nr_sid_e $nr hmNode; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun hsbB => ?_)
  have $hsortLt : ($nr).sort_id.toNat < rawSortBound ($isCertW != 0#32) $in0 $cert := by
    rw [← hsortB]; exact bv32_ule_false hsbB
  ld_nr_opar_e $nr hmNode; ld_nr_opar_e $nr hmNode; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $herr0) (fun _ => ?_)
  refine wp_join_same (ts := [])
    (fun () => (($nr).op_ar >>> 16) = 5#32 ∨ (($nr).op_ar >>> 16) = 6#32)
    (fun _ () har56 => ?_) (fun _ hJSym => ?_)
  { exact False.elim (by
      have : (($nr).op_ar >>> 16).toNat ≤ 3 := $harLe3
      rcases har56 with h | h <;> (rw [h] at this; exact absurd this (by decide))) }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun h5B => by
    c0_hfast_nogrp_nobound; exact hJSym () (Or.inl (beq_iff_eq.mp h5B))) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun h6B => by
    c0_hfast_nogrp_nobound; exact hJSym () (Or.inr (beq_iff_eq.mp h6B))) (fun _ => ?_)
  ld_ph_nsorts_e hmPh; ld_nr_sid_e $nr hmNode
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hSortPk
  refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, rfl, $hsortLt, ($hhm).elim, ?_⟩
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hPoolBase
  refine ⟨$isCertW != 0#32, $in0, $cert, $R, $hdag, fun hne => bne_iff_ne.mpr hne, ($hhm).elim, ?_⟩
  dsimp only; c0_hstraight
  refine wp_jnz_split (fun har4Raw => False.elim (by
    have : (($nr).op_ar >>> 16).toNat ≤ 3 := $harLe3
    rw [beq_iff_eq.mp har4Raw] at this; exact absurd this (by decide))) (fun _ => ?_)
  c0_hstraight
  refine wp_join0_same ((($nr).op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
      (($nr).op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
      (($nr).op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
      (($nr).op_ar &&& 0xFFFF#32) = 0x00A1#32)
    (fun _ hdtOp => ?_) (fun _ hJDt => ?_)
  { exact False.elim ($hnotDtQ hdtOp) }
  (try dsimp only [Blocks.get])
  refine wp_jnz_split' (fun hB => by
    c0_hfast_nogrp_nobound; exact hJDt (Or.inl (beq_iff_eq.mp hB))) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun hB => by
    c0_hfast_nogrp_nobound; exact hJDt (Or.inr (Or.inl (beq_iff_eq.mp hB)))) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun hB => by
    c0_hfast_nogrp_nobound; exact hJDt (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp hB))))) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun hB => by
    c0_hfast_nogrp_nobound; exact hJDt (Or.inr (Or.inr (Or.inr (beq_iff_eq.mp hB))))) (fun _ => ?_)
  clear hmBoth hmPh hmNode Rboth
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := [])
    (fun () => RawOpFramedAt ($isCertW != 0#32) $in0 $cert ($selfId).toNat)
    (fun _ () $hfr => ?_) (fun _ hJFr => ?_)
  rotate_left
  { (try dsimp only [Blocks.get])
    step_arity_framing_e $isCertW $in0Ptr $certPtr $in0 $cert $selfId $nr $t
      $hdag $hselfLt $hsortLt $harLe3 hlocNP $hlpB $hPoolLt $hhm $herr0 hJFr }))

private theorem cpc_check_one_node_mode_wp_core_pur_ite (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    {in0Ptr certPtr : Val i64} {isCertW selfId : Val i32} {mode : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hmodeNe0 : mode ≠ 0#64)
    (harLe3 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat ≤ 3)
    (hopPI : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x0090#32 ∨
      ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x000F#32)
    (hctx : RawNodeCtxUpToMode mode (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (hQ : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOneNodeOkMode mode (isCertW != 0#32) in0 cert selfId.toNat) → Q (r, ()) m) :
    Func.wp Γ cpc_check_one_node_mode_body (in0Ptr, certPtr, isCertW, selfId, mode, ()) m Q X := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hg : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
      ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x0090#32 :=
    hopPI.elim Or.inr fun h0f => Or.inl (by rw [h0f]; decide)
  have hctxUnf := hctx; unfold RawNodeCtxUpToMode at hctxUnf
  simp only [hmodeNe0, ↓reduceIte] at hctxUnf
  have hdag := hctxUnf.1.1
  have hselfLt := rawNodeCtxUpToMode_self_lt hctx
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hnotDtQ : ¬ ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32) := by
    rintro (h | h | h | h) <;> rcases hopPI with h1 | h1 <;>
      exact absurd (h1.symm.trans h) (by decide)
  unfold Func.wp cpc_check_one_node_mode_body
  step_one_node_ar3_prefix_e in0Ptr certPtr isCertW selfId in0 cert R nr t
    hmodeNe0 harLe3 hnotDtQ hctx hdag hselfLt _hsortLt hfr hlpB hhm herr0
    hAddr hSortPk hPoolBase hPoolLt
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC1 => ?_)
  · step_op_core_pur_ite_e in0Ptr certPtr isCertW selfId in0 cert R nr t
      hmodeNe0 hctx hdag hselfLt hfr hnotDtQ hlpB hhm herr0 hQ
      hCore hAddr hRd32 hg hopPI
  · (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJC1 () trivial)
      (fun hn0FB => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJC1 () trivial)
      (fun hn90B => ?_)
    exfalso
    · rcases hopPI with h90 | h0f
      · exact beq_eq_false_iff_ne.mp hn90B h90
      · have h := op16_gt_of_ule_false (by decide) hn0FB; dsimp only [nr] at h
        have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x0F :=
          (congrArg BitVec.toNat h0f).trans rfl
        omega

private theorem cpc_check_one_node_mode_wp_core_le0e (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    {in0Ptr certPtr : Val i64} {isCertW selfId : Val i32} {mode : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hmodeNe0 : mode ≠ 0#64)
    (harLe3 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat ≤ 3)
    (hopLe0E : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x000E)
    (hctx : RawNodeCtxUpToMode mode (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (hQ : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOneNodeOkMode mode (isCertW != 0#32) in0 cert selfId.toNat) → Q (r, ()) m) :
    Func.wp Γ cpc_check_one_node_mode_body (in0Ptr, certPtr, isCertW, selfId, mode, ()) m Q X := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hg : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
      ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x0090#32 :=
    Or.inl (Nat.le_trans hopLe0E (by decide))
  have hctxUnf := hctx; unfold RawNodeCtxUpToMode at hctxUnf
  simp only [hmodeNe0, ↓reduceIte] at hctxUnf
  have hdag := hctxUnf.1.1
  have hselfLt := rawNodeCtxUpToMode_self_lt hctx
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hnotDtQ : ¬ ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32) := by
    rintro (h | h | h | h)
    · have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0xA3 :=
        (congrArg BitVec.toNat h).trans rfl; omega
    · have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0xA4 :=
        (congrArg BitVec.toNat h).trans rfl; omega
    · have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0xA0 :=
        (congrArg BitVec.toNat h).trans rfl; omega
    · have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0xA1 :=
        (congrArg BitVec.toNat h).trans rfl; omega
  unfold Func.wp cpc_check_one_node_mode_body
  step_one_node_ar3_prefix_e in0Ptr certPtr isCertW selfId in0 cert R nr t
    hmodeNe0 harLe3 hnotDtQ hctx hdag hselfLt _hsortLt hfr hlpB hhm herr0
    hAddr hSortPk hPoolBase hPoolLt
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC1 => ?_)
  rotate_left
  { (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJC1 () trivial)
      (fun hn0FB => ?_)
    exfalso
    have h := op16_gt_of_ule_false (by decide) hn0FB; dsimp only [nr] at h; omega }
  (try dsimp only [Blocks.get])
  have hopCtx := rawOpNodeCtx_of_rawNodeCtxUpToMode hctx
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCore
  refine ⟨in0, cert, R, hopCtx, hfr, hhm.elim, fun rC hrC01 hrC1 => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrCB => ?_)
  have hokCore := hrC1 (r01_eq1_of_nz' hrC01 hrCB)
  let declSp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat
  c0_hstraight
  refine wp_join0_same
    (RawOpCoreArrGuardOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr)
      (nr.op_ar &&& 0xFFFF#32) declSp nr.sort_id.toNat)
    (fun _ hguard => ?_) (fun _ hJOut => ?_)
  { c0_hfast_nogrp_nobound
    exact hQ 1#64 (Or.inr rfl) fun _ =>
      rawOneNodeOkMode_of_core hmodeNe0 hfr hnotDtQ hg hokCore hguard }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hPurB => ?_) (fun hnPurB => ?_)
  { have h1 : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x0090 :=
      (congrArg BitVec.toNat (beq_iff_eq.mp hPurB)).trans rfl
    omega }
  have hopNePur : (nr.op_ar &&& 0xFFFF#32) ≠ 0x0090#32 := beq_eq_false_iff_ne.mp hnPurB
  refine wp_join0_same
    (RawOpCoreArrGuardOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr)
      (nr.op_ar &&& 0xFFFF#32) declSp nr.sort_id.toNat)
    (fun _ hg2 => ?_) (fun _ hJOut2 => ?_)
  { c0_hfast_nogrp_nobound; apply hJOut; exact hg2 }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hIteB => ?_) (fun hnIteB => ?_)
  { have h1 : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x000F :=
      (congrArg BitVec.toNat (beq_iff_eq.mp hIteB)).trans rfl
    omega }
  have hopNeIte : (nr.op_ar &&& 0xFFFF#32) ≠ 0x000F#32 := beq_eq_false_iff_ne.mp hnIteB
  refine wp_join0_same
    (RawOpCoreArrGuardOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr)
      (nr.op_ar &&& 0xFFFF#32) declSp nr.sort_id.toNat)
    (fun _ hg3 => ?_) (fun _ hJOut3 => ?_)
  { (try dsimp only [Blocks.get]); c0_hfast_nogrp_nobound; apply hJOut2; exact hg3 }
  (try dsimp only [Blocks.get])
  refine wp_join0_same
    ((nr.op_ar &&& 0xFFFF#32) = 0x000D#32 ∨ (nr.op_ar &&& 0xFFFF#32) = 0x000E#32)
    (fun _ hopED => ?_) (fun _ hJED => ?_)
  rotate_left
  { (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun hDB => ?_) (fun hnDB => ?_)
    · c0_hfast_nogrp_nobound; apply hJED; exact Or.inl (beq_iff_eq.mp hDB)
    · c0_hstraight
      refine wp_jnz_split' (fun hEB => ?_) (fun hnEB => ?_)
      · c0_hfast_nogrp_nobound; apply hJED; exact Or.inr (beq_iff_eq.mp hEB)
      · c0_hfast_nogrp_nobound; apply hJOut3
        exact ⟨fun h => absurd h hopNePur, fun h => absurd h hopNeIte,
          fun h => False.elim (h.elim (beq_eq_false_iff_ne.mp hnDB)
            (beq_eq_false_iff_ne.mp hnEB))⟩ }
  (try dsimp only [Blocks.get])
  rcases rawOpCoreOk_eq_dist_props hopED hokCore with ⟨hcntGe2, hconsProp⟩
  obtain ⟨RnS, hmNS⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
  obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
  refine wp_join_same (ts := [i32])
    (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
    (fun _ (cnt, ()) hcntEq => ?_) (fun _ hJCnt => ?_)
  rotate_left
  { (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun h3B => ?_) (fun hn3B => ?_)
    rotate_left
    { have hn3 : (nr.op_ar >>> 16) ≠ 3#32 := beq_eq_false_iff_ne.mp hn3B
      c0_hfast_nogrp_nobound; apply hJCnt; exact rawOpCnt_of_shiftr16_ne3 hn3 }
    have h3 : (nr.op_ar >>> 16) = 3#32 := beq_iff_eq.mp h3B
    ld_nr_a1_e nr hmNS; c0_hfast_nogrp_nobound
    apply hJCnt; exact rawOpCnt_of_shiftr16_eq3 h3 }
  (try dsimp only [Blocks.get])
  rcases rawOpFramed_child_k hopCtx hfr (k := 0) (Nat.lt_of_lt_of_le (by decide) hcntGe2) with
    ⟨har1, har3, h3Imp0, _, hc0B, hc0S⟩
  ld_nr_a0_e nr hmNS; ld_nr_a1_e nr hmNS
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
  refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr, t.1, t.2.1 / 4, Rbuf,
    hlpB.2.2.1, hlpB.1, har1, har3, fun h3 => h3Imp0 h3, hmBuf, ?_⟩
  let c0W := rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0
  refine wp_join0_same
    ((rawNodeSpack in0 cert c0W.toNat >>> 32) = 4#64 →
      ∀ k, 1 ≤ k → k < rawOpCnt nr →
        (rawNodeRec in0 cert
          (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16)
            nr.a0 nr.a1 k).toNat).sort_id.toNat =
        (rawNodeRec in0 cert c0W.toNat).sort_id.toNat)
    (fun _ hallEq => ?_) (fun _ hJLoop => ?_)
  { c0_hfast_nogrp_nobound
    apply hJOut3; dsimp only [RawOpCoreArrGuardOk]
    refine ⟨fun h => absurd h hopNePur, fun h => absurd h hopNeIte,
      fun _ c0 rest hcons h4 c hc => ?_⟩
    rcases hconsProp c0 rest hcons with ⟨hc0Eq, hmemR⟩
    rcases hmemR c hc with ⟨k, hk1, hkLt, hcEq⟩
    rw [hc0Eq] at h4 ⊢; rw [hcEq]
    exact hallEq h4 k hk1 hkLt }
  (try dsimp only [Blocks.get])
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, hc0B, hc0S, hhm.elim, ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => ?_) (fun hn4B => ?_)
  rotate_left
  { have hn4 : (rawNodeSpack in0 cert c0W.toNat >>> 32) ≠ 4#64 :=
      of_decide_eq_false
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hn4B; exact hn4B)
    c0_hfast_nogrp_nobound; apply hJLoop; exact fun h4 => absurd h4 hn4 }
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, hc0B, hhm.elim, ?_⟩
  obtain ⟨Rc0, hmC0⟩ := focus_rawNodeRec hdag hc0B hhm.elim
  let c0r := rawNodeRec in0 cert c0W.toNat
  ld_nr_sid_e c0r hmC0; c0_hstraight
  refine wp_loop_inv_same (ts := [i32])
    (fun (j, ()) => 1 ≤ j.toNat ∧ j.toNat ≤ cnt.toNat ∧
      ∀ k, 1 ≤ k → k < j.toNat →
        (rawNodeRec in0 cert
          (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16)
            nr.a0 nr.a1 k).toNat).sort_id.toNat = c0r.sort_id.toNat)
    (fun (j, ()) => cnt.toNat - j.toNat)
    (fun _ hJ0 => ?_)
    (fun _ (j, ()) ⟨hj1, hjLe, hpre⟩ ih => ?_)
  { c0_hfast_nogrp_nobound
    exact hJ0 (1#32, ()) ⟨by decide,
      by rw [hcntEq]; exact Nat.le_trans (by decide : 1 ≤ 2) hcntGe2,
      fun k hk1 hkLt => by change k < 1 at hkLt; omega⟩ }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : j.toNat < cnt.toNat := bv32_ult_true hjLtB
    have hjLtC : j.toNat < rawOpCnt nr := by rwa [← hcntEq]
    rcases rawOpFramed_child_k hopCtx hfr hjLtC with ⟨_, _, h3ImpJ, _, hcjB, _⟩
    ld_nr_a0_e nr hmNS; ld_nr_a1_e nr hmNS
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
    refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr, t.1, t.2.1 / 4, Rbuf,
      hlpB.2.2.1, hlpB.1, har1, har3, h3ImpJ, hmBuf, ?_⟩
    let cjW := rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 j.toNat
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    refine ⟨isCertW != 0#32, in0, cert, R, hdag, hcjB, hhm.elim, ?_⟩
    obtain ⟨Rcj, hmCj⟩ := focus_rawNodeRec hdag hcjB hhm.elim
    let cjr := rawNodeRec in0 cert cjW.toNat
    ld_nr_sid_e cjr hmCj; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun heqB => ?_)
    have heqJ := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp heqB)
    have hjNext : (j + 1#32).toNat = j.toNat + 1 := by
      have := cnt.isLt
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    c0_hfast_nogrp_nobound
    refine ih (j + 1#32, ()) (by dsimp only; rw [hjNext]; omega)
      ⟨by rw [hjNext]; omega, by rw [hjNext]; omega, fun k hk1 hkLt => ?_⟩
    rw [hjNext] at hkLt
    by_cases hkj : k = j.toNat
    · subst hkj; exact heqJ
    · exact hpre k hk1 (by omega)
  · have hjGe : cnt.toNat ≤ j.toNat := bv32_ult_false hjGeB
    have hjEq : j.toNat = cnt.toNat := Nat.le_antisymm hjLe hjGe
    c0_hfast_nogrp_nobound
    exact hJLoop (fun _ k hk1 hkLt => hpre k hk1 (by rw [hjEq, hcntEq]; exact hkLt))

private theorem cpc_check_one_node_mode_wp_array (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {in0Ptr certPtr : Val i64} {isCertW selfId : Val i32} {mode : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hmodeNe0 : mode ≠ 0#64)
    (harLe3 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat ≤ 3)
    (hgArr : (0x0080 ≤ ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ∧
        ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x0082) ∨
      ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x0094#32)
    (hctx : RawNodeCtxUpToMode mode (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (hQ : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOneNodeOkMode mode (isCertW != 0#32) in0 cert selfId.toNat) → Q (r, ()) m) :
    Func.wp Γ cpc_check_one_node_mode_body (in0Ptr, certPtr, isCertW, selfId, mode, ()) m Q X := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hctxUnf := hctx; unfold RawNodeCtxUpToMode at hctxUnf
  simp only [hmodeNe0, ↓reduceIte] at hctxUnf
  have hdag := hctxUnf.1.1
  have hselfLt := rawNodeCtxUpToMode_self_lt hctx
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hopBnd : (0x0080 ≤ ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ∧
      ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x0082) ∨
      ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x0094 := by
    rcases hgArr with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; rfl)
  have hnotDtQ : ¬ ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32) := by
    rintro (h | h | h | h)
    · have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0xA3 :=
        (congrArg BitVec.toNat h).trans rfl; omega
    · have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0xA4 :=
        (congrArg BitVec.toNat h).trans rfl; omega
    · have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0xA0 :=
        (congrArg BitVec.toNat h).trans rfl; omega
    · have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0xA1 :=
        (congrArg BitVec.toNat h).trans rfl; omega
  unfold Func.wp cpc_check_one_node_mode_body
  step_one_node_ar3_prefix_e in0Ptr certPtr isCertW selfId in0 cert R nr t
    hmodeNe0 harLe3 hnotDtQ hctx hdag hselfLt hsortLt hfr hlpB hhm herr0
    hAddr hSortPk hPoolBase hPoolLt
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => False) (fun _ () hF => ?_) (fun _ _ => ?_)
  { exact False.elim hF }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hB => False.elim (by
    have := op16_le_of_ule (by decide) hB; dsimp only [nr] at this; omega)) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun hB => False.elim (by
    have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x90 :=
      (congrArg BitVec.toNat (beq_iff_eq.mp hB)).trans rfl
    omega)) (fun _ => ?_)
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => False) (fun _ () hF => ?_) (fun _ _ => ?_)
  { exact False.elim hF }
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC2a => ?_)
  rotate_left
  { (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJC2a () trivial)
    c0_hstraight
    refine wp_jnz_split' (fun hhiB => False.elim (by
      have := op16_le_of_ule (by decide) hhiB; dsimp only [nr] at this; omega))
      (fun _ => by c0_hfast_nogrp_nobound; exact hJC2a () trivial) }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hB => False.elim (by
    have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x91 :=
      (congrArg BitVec.toNat (beq_iff_eq.mp hB)).trans rfl
    omega)) (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun hB => False.elim (by
    have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x92 :=
      (congrArg BitVec.toNat (beq_iff_eq.mp hB)).trans rfl
    omega)) (fun _ => ?_)
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => False) (fun _ () hF => ?_) (fun _ _ => ?_)
  { exact False.elim hF }
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC2ra => ?_)
  rotate_left
  { (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJC2ra () trivial)
    c0_hstraight
    refine wp_jnz_split' (fun hhiB => False.elim (by
      have := op16_le_of_ule (by decide) hhiB; dsimp only [nr] at this; omega))
      (fun _ => by c0_hfast_nogrp_nobound; exact hJC2ra () trivial) }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hB => False.elim (by
    have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x93 :=
      (congrArg BitVec.toNat (beq_iff_eq.mp hB)).trans rfl
    omega)) (fun _ => ?_)
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => False) (fun _ () hF => ?_) (fun _ _ => ?_)
  { exact False.elim hF }
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC3a => ?_)
  rotate_left
  { (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJC3a () trivial)
    c0_hstraight
    refine wp_jnz_split' (fun hhiB => False.elim (by
      have := op16_le_of_ule (by decide) hhiB; dsimp only [nr] at this; omega))
      (fun _ => by c0_hfast_nogrp_nobound; exact hJC3a () trivial) }
  (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hB => False.elim (by
    have : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat = 0x6B :=
      (congrArg BitVec.toNat (beq_iff_eq.mp hB)).trans rfl
    omega)) (fun _ => ?_)
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC4 => ?_)
  rotate_left
  { (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJC4 () trivial)
    c0_hstraight
    refine wp_jnz_split' (fun hhiB => False.elim (by
      have := op16_le_of_ule (by decide) hhiB; dsimp only [nr] at this; omega))
      (fun _ => by c0_hfast_nogrp_nobound; exact hJC4 () trivial) }
  (try dsimp only [Blocks.get])
  refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC5 => ?_)
  · step_op_array_arms_e in0Ptr certPtr isCertW selfId mode m
      in0 cert R nr t hmodeNe0 hctx hdag hselfLt hsortLt hfr
      hnotDtQ hlpB hhm herr0 hQ hAddr hSortPk hRd32 hgArr
  · (try dsimp only [Blocks.get])
    refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC5a => ?_)
    rotate_left
    { (try dsimp only [Blocks.get]); c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun _ => by
        c0_hfast_nogrp_nobound; exact hJC5a () trivial)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJC5 () trivial)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJC5a () trivial) }
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJC5 () trivial)
      (fun _ => by c0_hfast_nogrp_nobound; exact herr0)

public theorem cpc_check_one_node_mode_wp (Γ : Env)
    (hBaseOne : Γ.Has "cpc_check_one_node" cpcCheckOneNodeSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hNodeSymM : Γ.Has "cpc_check_node_sym_mode" cpcCheckNodeSymModeSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hRealLit : Γ.Has "cpc_check_real_lit" cpcCheckRealLitSpec)
    (hNodeLit : Γ.Has "cpc_check_node_lit" cpcCheckNodeLitSpec)
    (hDtQuant : Γ.Has "cpc_check_node_dt_quant" cpcCheckNodeDtQuantSpec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    (hInt : Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec)
    (hReal : Γ.Has "cpc_check_op_real" cpcCheckOpRealSpec)
    (hBvIdx : Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec)
    (hBvSimp : Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec) :
    ∀ xs m Q X, cpcCheckOneNodeModeSpec xs m Q X →
      Func.wp Γ cpc_check_one_node_mode_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, mode, ⟨⟩⟩ m Q X ⟨in0, cert, R, hctx, hm, hQ⟩
  by_cases hCoreCase : mode ≠ 0#64 ∧
      ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat ≤ 3 ∧
      (((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
       ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x0090#32)
  · by_cases hLe0E : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x000E
    · exact cpc_check_one_node_mode_wp_core_le0e Γ hAddr hSortPk hPoolBase hPoolLt hChildAt
        hNodeSp hCore hCoreCase.1 hCoreCase.2.1 hLe0E hctx hm hQ
    · have hopPI : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x0090#32 ∨
          ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x000F#32 := by
        rcases hCoreCase.2.2 with hle | h90
        · exact Or.inr (BitVec.eq_of_toNat_eq (by change _ = 15; omega))
        · exact Or.inl h90
      exact cpc_check_one_node_mode_wp_core_pur_ite Γ hAddr hSortPk hPoolBase hPoolLt hRd32
        hCore hCoreCase.1 hCoreCase.2.1 hopPI hctx hm hQ
  by_cases hArrCase : mode ≠ 0#64 ∧
      ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat ≤ 3 ∧
      ((0x0080 ≤ ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ∧
        ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32).toNat ≤ 0x0082) ∨
       ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0x0094#32)
  · exact cpc_check_one_node_mode_wp_array Γ hAddr hSortPk hPoolBase hPoolLt hRd32
      hArrCase.1 hArrCase.2.1 hArrCase.2.2 hctx hm hQ
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_check_one_node_mode_body
  c0_hstraight
  refine wp_jnz_split' (fun hm0B => ?_) (fun hmNe0B => ?_)
  · have hm0 : mode = 0#64 :=
      of_decide_eq_true (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hm0B; exact hm0B)
    subst hm0
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBaseOne
    refine ⟨in0, cert, R, rawNodeCtxUpTo_of_mode0 hctx, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight
    exact hQ r hr01 fun h1 => by unfold RawOneNodeOkMode; simp only [↓reduceIte]; exact hr1 h1
  · have hmodeNe0 : mode ≠ 0#64 :=
      of_decide_eq_false (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hmNe0B; exact hmNe0B)
    have hctxUnf := hctx; unfold RawNodeCtxUpToMode at hctxUnf;
    simp only [hmodeNe0, ↓reduceIte] at hctxUnf
    have hdagm := hctxUnf.1
    have hdag := hdagm.1
    have hselfLt := rawNodeCtxUpToMode_self_lt hctx
    have hlpB := rawLocalPoolLit_bounds_proj hdag
    dsimp only at hlpB
    have hpoolOffLt := rawLocalPoolLit_poolOff_lt' hdag
    have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
    clear hm
    let nr := rawNodeRec in0 cert selfId.toNat
    let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
    obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
    have hmPh := sep_assoc_r hmBoth
    have hmNode := sep_flip2 hmBoth
    ld_ph_e 8 CpcProbHdr.slice_n_sorts hmPh
    ld_ph_e 20 CpcProbHdr.slice_n_pool hmPh
    ld_ph_e 24 CpcProbHdr.slice_n_lit hmPh
    c0_hstraight
    refine wp_join_same (ts := [i32, i32, i32])
      (fun (sortB, locNP, locNL, ()) =>
        sortB.toNat = rawSortBound (isCertW != 0#32) in0 cert ∧
        locNP.toNat = t.2.2.1 ∧ locNL.toNat = t.2.2.2.2)
      (fun _ (sortB, locNP, locNL, ()) ⟨hsortB, hlocNP, hlocNL⟩ => ?_) (fun _ hJH => ?_)
    rotate_left
    { refine wp_jnz_split' (fun hcB => ?_) (fun h0B => ?_)
      · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr (of_decide_eq_true hcB)
        have hcBnd := hdag.2.2; simp only [hisC, ↓reduceIte] at hcBnd
        have hmCh := bytes_focus_certHdr hcBnd.1.1 (by have := hcBnd.2.1; omega)
          (cpcBufs_cert hisC hhm.elim)
        ld_ph_e 8 CpcProbHdr.slice_n_sorts hmPh
        ld_ch_e 8 CpcCertHdr.slice_n_sorts_x hmCh
        ld_ch_e 20 CpcCertHdr.slice_n_pool_x hmCh
        ld_ch_e 24 CpcCertHdr.slice_n_lit_x hmCh
        c0_hfast_nogrp_nobound
        have hsum := bv32_add_toNat_lt (a := (probHdrAt in0).n_sorts)
          (b := (certHdrAt cert).n_sorts_x)
          (by change (probHdrAt in0).toWire.nSorts.toNat +
                (certHdrAt cert).toWire.nSortsX.toNat < 4294967295
              simpa [noneId] using hcBnd.2.2.1)
        apply hJH; dsimp only [t]; simp only [rawSortBound, rawLocalPoolLit, hisC, ↓reduceIte]
        exact ⟨hsum, rfl, rfl⟩
      · have hw0 : isCertW = 0#32 := bne_eq_false_iff_eq.mp h0B
        c0_hfast_nogrp_nobound; apply hJH
        dsimp only [t]; simp only [hw0, bne_self_eq_false, rawSortBound, rawLocalPoolLit,
          Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩ }
    (try dsimp only [Blocks.get])
    ld_nr_sid_e nr hmNode; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hsbB => ?_)
    have hsortLt : nr.sort_id.toNat < rawSortBound (isCertW != 0#32) in0 cert := by
      rw [← hsortB]; exact bv32_ule_false hsbB
    ld_nr_opar_e nr hmNode; ld_nr_opar_e nr hmNode; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun har6B => ?_)
    have harLe6 : (nr.op_ar >>> 16).toNat ≤ 6 := bv32_ult_false har6B
    have hSymsC : (isCertW != 0#32) = true →
        let ch := (certHdrAt cert).toWire
        RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat
          (probHdrAt in0).toWire.nSyms.toNat
          ((probHdrAt in0).toWire.nSorts.toNat + ch.nSortsX.toNat)
          (ch.layout.poolXOff / 4) ch.nPoolX.toNat := by
      intro hc; have hb := hctxUnf.2.2.2; simp only [hc, ↓reduceIte] at hb
      exact hb.2.2.2.2.1
    refine wp_join_same (ts := [])
      (fun () => (nr.op_ar >>> 16) = 5#32 ∨ (nr.op_ar >>> 16) = 6#32)
      (fun _ () har56 => ?_) (fun _ hJSym => ?_)
    · (try dsimp only [Blocks.get])
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSymM
      refine ⟨in0, cert, R, hdagm, hctxUnf.2.2.1, hSymsC, hselfLt, hsortLt,
        fun k hk => (rawNodeCtxUpToMode_prev_props hmodeNe0 hctx hk).1, hhm.elim,
        fun r hr01 hr1 => ?_⟩
      c0_hstraight; apply hQ r hr01; intro h1
      unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
      have hsymOk := hr1 h1
      cases hisC : (isCertW != 0#32) <;>
        (rw [hisC] at hsortLt hsymOk; exact ⟨hsortLt, harLe6, Or.inl ⟨har56, hsymOk⟩⟩)
    · c0_hstraight
      refine wp_jnz_split' (fun h5B => by
        c0_hfast_nogrp_nobound; exact hJSym () (Or.inl (beq_iff_eq.mp h5B))) (fun hn5B => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun h6B => by
        c0_hfast_nogrp_nobound; exact hJSym () (Or.inr (beq_iff_eq.mp h6B))) (fun hn6B => ?_)
      have harLe4 : (nr.op_ar >>> 16).toNat ≤ 4 := by
        have h5 := beq_eq_false_iff_ne.mp hn5B
        have h6 := beq_eq_false_iff_ne.mp hn6B
        have : (nr.op_ar >>> 16).toNat ≠ 5 := fun h => h5 (BitVec.eq_of_toNat_eq h)
        have : (nr.op_ar >>> 16).toNat ≠ 6 := fun h => h6 (BitVec.eq_of_toNat_eq h)
        omega
      ld_ph_nsorts_e hmPh; ld_nr_sid_e nr hmNode
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPk
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne, hhm.elim, ?_⟩
      dsimp only; c0_hstraight
      refine wp_jnz_split (fun har4Raw => ?_) (fun hNotAr4Raw => ?_)
      · -- `ar == CPC_AR_LITERAL (4)`
        have har4 : (nr.op_ar >>> 16) = 4#32 := beq_iff_eq.mp har4Raw
        clear har4Raw; c0_hstraight
        refine wp_join_same (ts := [i64])
          (fun (bp, ()) => bp = if (isCertW != 0#32) then certPtr else in0Ptr)
          (fun _ (bp, ()) hbpEq => ?_) (fun _ hJBp => ?_)
        rotate_left
        { refine wp_jnz_split' (fun h0B => ?_) (fun hn0B => ?_)
          · have h0 : isCertW = 0#32 := beq_iff_eq.mp h0B
            c0_hfast_nogrp_nobound; apply hJBp; simp [h0]
          · have hne : (isCertW != 0#32) = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hn0B)
            c0_hfast_nogrp_nobound; apply hJBp; simp [hne] }
        (try dsimp only [Blocks.get])
        subst hbpEq
        have hpbSub : rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert -
            (if (isCertW != 0#32) then certPtr else in0Ptr) = BitVec.ofNat 64 t.2.1 := by
          rw [hlpB.2.2.1, show 4 * (t.2.1 / 4) = t.2.1 by
            have := hlpB.2.1; dsimp only [t]; omega, ptr_sub_add_cancel]
        have hlitOffEq :
            (((rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert -
              (if (isCertW != 0#32) then certPtr else in0Ptr)) +
              (BitVec.setWidth 64 locNP <<< (2 : Val i64))) +
              (7 : Val i64)) &&& (0xFFFFFFFFFFFFFFF8 : Val i64) =
            BitVec.ofNat 64 t.2.2.2.1 := by
          rw [hpbSub, bv64_align8_add_shl2 hpoolOffLt, hlocNP, ← hlpB.2.2.2.2.1]
        c0_hstraight
        refine wp_jnz_split' (fun hrlB => ?_) (fun hnotRlB => ?_)
        · have hopRl : (nr.op_ar &&& 0xFFFF#32) = 0x003E#32 := beq_iff_eq.mp hrlB
          c0_hstraight
          refine wp_jnz_split' (fun _ => by
            c0_hfast_nogrp_nobound; exact herr0) (fun hmrB => ?_)
          have hmr : modeAllowReal mode = true :=
            bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hmrB)
          c0_hstraight
          refine wp_jnz_split' (fun _ => by
            c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
          have hdsp : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
              nr.sort_id.toNat = 0x0000000200000000#64 := bne_eq_false_iff_eq.mp hspB
          ld_nr_a0_e nr hmNode; ld_nr_a1_e nr hmNode
          obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRealLit
          refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
            t.1, t.2.2.2.1, Rbuf, congrArg (_ + ·) hlitOffEq, hlpB.1,
            by rw [hlocNL]; exact hlpB.2.2.2.2.2.1, hmBuf, fun r hr01 hr1 => ?_⟩
          c0_hstraight; apply hQ r hr01; intro h1
          unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
          have hrok := hr1 h1; rw [hlocNL] at hrok
          cases hisC : (isCertW != 0#32) <;>
            (dsimp only [t] at hrok; rw [hisC] at hsortLt hrok
             exact ⟨hsortLt, harLe6, Or.inr (Or.inl ⟨har4, Or.inl ⟨hopRl, hmr,
               hdsp, hrok⟩⟩)⟩)
        · have hopNeRl : (nr.op_ar &&& 0xFFFF#32) ≠ 0x003E#32 := beq_eq_false_iff_ne.mp hnotRlB
          ld_nr_a0_e nr hmNode; ld_nr_a1_e nr hmNode
          obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeLit
          refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
            t.1, t.2.2.2.1, Rbuf, congrArg (_ + ·) hlitOffEq, hlpB.1,
            by rw [hlocNL]; exact hlpB.2.2.2.2.2.1,
            rawNodeCtxUpToMode_bv_width_pos hctx hsortLt, hmBuf,
            fun r hr01 hr1 => ?_⟩
          c0_hstraight; apply hQ r hr01; intro h1
          unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
          have hlitOk := hr1 h1; rw [hlocNL] at hlitOk
          cases hisC : (isCertW != 0#32) <;>
            (dsimp only [t] at hlitOk; rw [hisC] at hsortLt hlitOk
             exact ⟨hsortLt, harLe6, Or.inr (Or.inl ⟨har4, Or.inr ⟨hopNeRl, hlitOk⟩⟩)⟩)
      · -- `ar ≤ 3`:
        have harNe4 : (nr.op_ar >>> 16) ≠ 4#32 := beq_eq_false_iff_ne.mp hNotAr4Raw
        clear hNotAr4Raw
        have harLe3 : (nr.op_ar >>> 16).toNat ≤ 3 := by
          have : (nr.op_ar >>> 16).toNat ≠ 4 := fun h => harNe4 (BitVec.eq_of_toNat_eq h)
          omega
        c0_hstraight
        refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32)
          (fun _ hdtOp => ?_) (fun _ hJDt => ?_)
        { c0_hstraight
          refine wp_jnz_split' (fun _ => by
            c0_hfast_nogrp_nobound; exact herr0) (fun hdtB => ?_)
          have hdtM : modeAllowDtQuant mode = true :=
            bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hdtB)
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtQuant
          refine ⟨mode, in0, cert, R, hdagm, hctxUnf.2.2.1, hSymsC, hselfLt, hsortLt,
            fun k hk => let hp := rawNodeCtxUpToMode_prev_props hmodeNe0 hctx hk; ⟨hp.1, hp.2.2⟩,
            hhm.elim, fun r hr01 hr1 => ?_⟩
          c0_hstraight; apply hQ r hr01; intro h1
          unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
          have hok := hr1 h1
          cases hisC : (isCertW != 0#32) <;>
            (rw [hisC] at hsortLt hok
             exact ⟨hsortLt, harLe6, Or.inr (Or.inr ⟨harLe3, Or.inl ⟨hdtM, hdtOp, hok⟩⟩)⟩) }
        refine wp_jnz_split' (fun hB => by
          c0_hfast_nogrp_nobound; exact hJDt (Or.inl (beq_iff_eq.mp hB))) (fun hnA3 => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun hB => by
          c0_hfast_nogrp_nobound; exact hJDt (Or.inr (Or.inl (beq_iff_eq.mp hB)))) (fun hnA4 => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun hB => by
          c0_hfast_nogrp_nobound
          exact hJDt (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp hB))))) (fun hnA0 => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun hB => by
          c0_hfast_nogrp_nobound
          exact hJDt (Or.inr (Or.inr (Or.inr (beq_iff_eq.mp hB))))) (fun hnA1 => ?_)
        have hnotDtQ : ¬ ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32) := by
          rintro (h | h | h | h)
          · exact beq_eq_false_iff_ne.mp hnA3 h
          · exact beq_eq_false_iff_ne.mp hnA4 h
          · exact beq_eq_false_iff_ne.mp hnA0 h
          · exact beq_eq_false_iff_ne.mp hnA1 h
        clear hmBoth hmPh hmNode Rboth
        (try dsimp only [Blocks.get])
        refine wp_join_same (ts := [])
          (fun () => RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
          (fun _ () hfr => ?_) (fun _ hJFr => ?_)
        · -- 6-way operator dispatch (`core`/`int`/`real`/`bv`/`array`)
          (try dsimp only [Blocks.get])
          have hdisp := cpc_check_one_node_mode_op_dispatch_wp (X := X) Γ
            hInt hReal hBvIdx hBvSimp hmodeNe0 hctx hfr hnotDtQ rfl rfl hhm.elim hQ
          rcases hdisp with ⟨hdInt, hdReal, hdBvIdx, hdBvSimp⟩
          refine wp_join_same (ts := [])
            (fun () => (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
              (nr.op_ar &&& 0xFFFF#32) = 0x0090#32)
            (fun _ () hg => ?_) (fun _ hJC1 => ?_)
          · exact False.elim (hCoreCase ⟨hmodeNe0, harLe3, hg⟩)
          · (try dsimp only [Blocks.get]); c0_hstraight
            refine wp_jnz_split' (fun hB => by
              c0_hfast_nogrp_nobound; exact hJC1 () (Or.inl (bv32_ule_true hB))) (fun _ => ?_)
            c0_hstraight
            refine wp_jnz_split' (fun hB => by
              c0_hfast_nogrp_nobound; exact hJC1 () (Or.inr (beq_iff_eq.mp hB))) (fun _ => ?_)
            (try dsimp only [Blocks.get])
            refine wp_join_same (ts := [])
              (fun () =>
                (0x0020 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                  (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x002F) ∨
                (nr.op_ar &&& 0xFFFF#32) = 0x0091#32 ∨
                (nr.op_ar &&& 0xFFFF#32) = 0x0092#32)
              (fun _ () hg => ?_) (fun _ hJC2 => ?_)
            · (try dsimp only [Blocks.get]); exact hdInt hg
            · (try dsimp only [Blocks.get])
              refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_) (fun _ hJC2a => ?_)
              rotate_left
              { (try dsimp only [Blocks.get]); c0_hstraight
                refine wp_jnz_split' (fun hloB => ?_) (fun _ => by
                  c0_hfast_nogrp_nobound; exact hJC2a () trivial)
                c0_hstraight
                refine wp_jnz_split' (fun hhiB => by
                  c0_hfast_nogrp_nobound
                  exact hJC2 () (Or.inl ⟨bv32_ule_true hloB, bv32_ule_true hhiB⟩))
                  (fun _ => by c0_hfast_nogrp_nobound; exact hJC2a () trivial) }
              (try dsimp only [Blocks.get]); c0_hstraight
              refine wp_jnz_split' (fun hB => by
                c0_hfast_nogrp_nobound; exact hJC2 () (Or.inr (Or.inl (beq_iff_eq.mp hB))))
                (fun _ => ?_)
              c0_hstraight
              refine wp_jnz_split' (fun hB => by
                c0_hfast_nogrp_nobound; exact hJC2 () (Or.inr (Or.inr (beq_iff_eq.mp hB))))
                (fun _ => ?_)
              (try dsimp only [Blocks.get])
              refine wp_join_same (ts := [])
                (fun () =>
                  (0x0030 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                    (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x003D) ∨
                  (nr.op_ar &&& 0xFFFF#32) = 0x0093#32)
                (fun _ () hg => ?_) (fun _ hJC2r => ?_)
              · (try dsimp only [Blocks.get]); c0_hstraight
                refine wp_jnz_split' (fun _ => by
                  c0_hfast_nogrp_nobound; exact herr0) (fun hmrB => ?_)
                have hmr : modeAllowReal mode = true :=
                  bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hmrB)
                exact hdReal ⟨hg, hmr⟩
              · (try dsimp only [Blocks.get])
                refine wp_join_same (ts := []) (fun () => True)
                  (fun _ () _ => ?_) (fun _ hJC2ra => ?_)
                rotate_left
                { (try dsimp only [Blocks.get]); c0_hstraight
                  refine wp_jnz_split' (fun hloB => ?_) (fun _ => by
                    c0_hfast_nogrp_nobound; exact hJC2ra () trivial)
                  c0_hstraight
                  refine wp_jnz_split' (fun hhiB => by
                    c0_hfast_nogrp_nobound
                    exact hJC2r () (Or.inl ⟨bv32_ule_true hloB, bv32_ule_true hhiB⟩))
                    (fun _ => by c0_hfast_nogrp_nobound; exact hJC2ra () trivial) }
                (try dsimp only [Blocks.get]); c0_hstraight
                refine wp_jnz_split' (fun hB => by
                  c0_hfast_nogrp_nobound; exact hJC2r () (Or.inr (beq_iff_eq.mp hB))) (fun _ => ?_)
                (try dsimp only [Blocks.get])
                refine wp_join_same (ts := [])
                  (fun () =>
                    (0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B) ∨
                    (nr.op_ar &&& 0xFFFF#32) = 0x006B#32)
                  (fun _ () hg => ?_) (fun _ hJC3 => ?_)
                · (try dsimp only [Blocks.get]); exact hdBvIdx hg
                · (try dsimp only [Blocks.get])
                  refine wp_join_same (ts := [])
                    (fun () => ¬ (0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B))
                    (fun _ () hNot56_5B => ?_) (fun _ hJC3a => ?_)
                  rotate_left
                  { (try dsimp only [Blocks.get]); c0_hstraight
                    refine wp_jnz_split' (fun hloB => ?_) (fun hnloB => by
                      have hn := op16_lt_of_uge_false (by decide) hnloB
                      c0_hfast_nogrp_nobound
                      exact hJC3a () (fun h => by dsimp only [nr] at h hn; have := h.1; omega))
                    c0_hstraight
                    refine wp_jnz_split' (fun hhiB => by
                      c0_hfast_nogrp_nobound
                      exact hJC3 () (Or.inl ⟨bv32_ule_true hloB, bv32_ule_true hhiB⟩))
                      (fun hnhiB => by
                        have hn := op16_gt_of_ule_false (by decide) hnhiB
                        c0_hfast_nogrp_nobound
                        exact hJC3a () (fun h => by dsimp only [nr] at h hn; have := h.2; omega)) }
                  (try dsimp only [Blocks.get]); c0_hstraight
                  refine wp_jnz_split' (fun h6bB => by
                    c0_hfast_nogrp_nobound; exact hJC3 () (Or.inr (beq_iff_eq.mp h6bB)))
                    (fun hn6bB => ?_)
                  have hNot6B : (nr.op_ar &&& 0xFFFF#32) ≠ 0x006B#32 := beq_eq_false_iff_ne.mp hn6bB
                  (try dsimp only [Blocks.get])
                  refine wp_join_same (ts := []) (fun () => True)
                    (fun _ () _ => ?_) (fun _ hJC4 => ?_)
                  rotate_left
                  { (try dsimp only [Blocks.get]); c0_hstraight
                    refine wp_jnz_split' (fun hloB => ?_) (fun _ => by
                      c0_hfast_nogrp_nobound; exact hJC4 () trivial)
                    c0_hstraight
                    refine wp_jnz_split' (fun hhiB => by
                      exact hdBvSimp ⟨bv32_ule_true hloB, bv32_ule_true hhiB,
                        fun h => h.elim hNot56_5B hNot6B⟩)
                      (fun _ => by c0_hfast_nogrp_nobound; exact hJC4 () trivial) }
                  (try dsimp only [Blocks.get])
                  refine wp_join_same (ts := [])
                    (fun () =>
                      (0x0080 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                        (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x0082) ∨
                      (nr.op_ar &&& 0xFFFF#32) = 0x0094#32)
                    (fun _ () hgArr => ?_) (fun _ hJC5 => ?_)
                  · exact False.elim (hArrCase ⟨hmodeNe0, harLe3, hgArr⟩)
                  · (try dsimp only [Blocks.get])
                    refine wp_join_same (ts := []) (fun () => True)
                      (fun _ () _ => ?_) (fun _ hJC5a => ?_)
                    rotate_left
                    { (try dsimp only [Blocks.get]); c0_hstraight
                      refine wp_jnz_split' (fun hloB => ?_) (fun _ => by
                        c0_hfast_nogrp_nobound; exact hJC5a () trivial)
                      c0_hstraight
                      refine wp_jnz_split' (fun hhiB => by
                        c0_hfast_nogrp_nobound
                        exact hJC5 () (Or.inl ⟨bv32_ule_true hloB, bv32_ule_true hhiB⟩))
                        (fun _ => by c0_hfast_nogrp_nobound; exact hJC5a () trivial) }
                    (try dsimp only [Blocks.get]); c0_hstraight
                    refine wp_jnz_split' (fun hB => by
                      c0_hfast_nogrp_nobound; exact hJC5 () (Or.inr (beq_iff_eq.mp hB)))
                      (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
        · -- 4-way arity framing check establishing `RawOpFramedAt`:
          (try dsimp only [Blocks.get])
          step_arity_framing_e isCertW in0Ptr certPtr in0 cert selfId nr t
            hdag hselfLt hsortLt harLe3 hlocNP hlpB hPoolLt hhm herr0 hJFr

/-! ## 3. `cpc_check_node_table_mode` WP Proof -/

public theorem cpc_check_node_table_mode_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_node_mode" cpcCheckOneNodeModeSpec) :
    ∀ xs m Q X, cpcCheckNodeTableModeSpec xs m Q X →
      Func.wp Γ cpc_check_node_table_mode_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, count, mode, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hmodeNe0, hdagm, hSortsP, hSymsP, hBranch, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  have hmPh := bytes_focus_probHdr hdag.1.1 (by have := hdag.2.1; omega) (cpcBufs_in0 hhm.elim)
  let wantBase := if (isCertW != 0#32) then (probHdrAt in0).toWire.nNodes.toNat else 0
  have htotBound : wantBase + count.toNat < 4294967295 := by
    cases hisC : (isCertW != 0#32)
    · rw [hisC] at hBranch
      simp only [wantBase, hisC, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hBranch ⊢
      rw [hBranch]; simpa [noneId] using hdag.1.2.2.2.2.2.1
    · rw [hisC] at hBranch hdag
      have hcB := hdag.2.2; simp only [↓reduceIte] at hBranch hcB
      simp only [wantBase, hisC, ↓reduceIte]
      rw [hBranch.1]; simpa [noneId] using hcB.2.2.2.2
  unfold Func.wp cpc_check_node_table_mode_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [i32])
        (fun (baseId, ()) => baseId.toNat = wantBase)
        (fun _ (baseId, ()) hbaseEq => ?_) (fun _ _hJB => ?_)
      · clear hmPh
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv_same (ts := [i32])
              (fun (k, ()) =>
                k.toNat ≤ count.toNat ∧
                RawNodePrefixOkMode mode (isCertW != 0#32) in0 cert k.toNat)
              (fun (k, ()) => count.toNat - k.toNat)
              (fun _ hJ0 => by
                c0_hfast_nobound; apply hJ0
                exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
              (fun _ (k, ()) ⟨hkLe, hpref⟩ ih => ?_)
            c0_hfast_nogrp_nobound
            · have hkLt : k.toNat < count.toNat := by bv_omega
              have hsumNat : (baseId + k).toNat = wantBase + k.toNat := by
                rw [BitVec.toNat_add, hbaseEq, Nat.mod_eq_of_lt (by omega)]
              have hctxK :
                  RawNodeCtxUpToMode mode (isCertW != 0#32) in0Ptr in0 certPtr cert
                    (baseId + k).toNat := by
                unfold RawNodeCtxUpToMode; simp only [hmodeNe0, ↓reduceIte]
                refine ⟨hdagm, hSortsP, hSymsP, ?_⟩
                cases hisC : (isCertW != 0#32)
                · have hcertNil : cert = [] := by
                    have hdF := hdag.2.2; rw [hisC] at hdF
                    simp only [Bool.false_eq_true, ↓reduceIte] at hdF; exact hdF.2
                  rw [hisC] at hBranch hpref; rw [hcertNil] at hpref
                  simp only [wantBase, hisC, Bool.false_eq_true, ↓reduceIte,
                    Nat.zero_add] at hBranch hsumNat ⊢
                  rw [hsumNat]; exact ⟨by omega, hpref⟩
                · rw [hisC] at hBranch hpref
                  simp only [wantBase, hisC, ↓reduceIte] at hBranch hsumNat ⊢
                  rcases hBranch with ⟨hcntEq, hNodesP, hSortsC, hSymsC⟩
                  rw [hsumNat]
                  refine ⟨by omega, by omega, hNodesP, hSortsC, hSymsC, ?_⟩
                  have hsub : (probHdrAt in0).toWire.nNodes.toNat + k.toNat -
                      (probHdrAt in0).toWire.nNodes.toNat = k.toNat := by omega
                  rwa [hsub]
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOne
              refine ⟨in0, cert, R, hctxK, hhm.elim, fun r hr01 hr1 => ?_⟩
              c0_hfast_nobound
              · exact herr0
              · apply ih <;> dsimp only
                · have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
                    change (k + 1#32).toNat = k.toNat + 1
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  rw [hk1]; omega
                · have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
                    change (k + 1#32).toNat = k.toNat + 1
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have honeOk := hr1 (by bv_omega)
                  rw [hsumNat] at honeOk; rw [hk1]
                  refine ⟨by omega, fun i hi => ?_⟩
                  by_cases hik : i = k.toNat
                  · subst hik; exact honeOk
                  · exact hpref i (by omega)
            · have hkEq : k.toNat = count.toNat := by bv_omega
              exact hQ 1#64 (Or.inr rfl) (fun _ => hkEq ▸ hpref)
      · by_cases hw0 : isCertW = 0#32
        · subst hw0; sym => fsteps; tactic => simp [wantBase]
        · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hw0
          sym => fsteps; tactic => simp only [wantBase, hisC, ↓reduceIte]; rfl

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
