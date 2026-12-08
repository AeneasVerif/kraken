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
    rcases hsrOk with ⟨_, _, hbr⟩
    rcases hbr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h1, _⟩ | h | ⟨h, _⟩
    · rw [hkind3] at h; exact absurd h (by decide)
    · rw [hkind3] at h; exact absurd h (by decide)
    · rw [hkind3] at h; exact absurd h (by decide)
    · exact h1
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

private theorem cpc_check_one_node_mode_op_dispatch_wp (Γ : Env)
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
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
    ((op.toNat ≤ 0x000F ∨ op = 0x0090#32) →
      wp Γ Q X (Expr.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64])
        "cpc_check_op_core"
        (Arg.var in0Ptr, Arg.var certPtr, Arg.var isCertW,
         Arg.var selfId, Arg.var op, Arg.var declSp, ())
        fun r => Expr.ret (Arg.var r.1, ())) m) ∧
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
  refine ⟨fun hg => ?_, fun hg => ?_, fun ⟨hg, hmr⟩ => ?_, fun hg => ?_, fun hg => ?_⟩
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCore
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (rw [hisC] at hfr hok; exact
      ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, Or.inl ⟨hg, hok⟩⟩⟩)⟩)
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hInt
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (rw [hisC] at hfr hok; exact
      ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2,
        Or.inr (Or.inl ⟨hg, hok⟩)⟩⟩)⟩)
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReal
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (rw [hisC] at hfr hok; exact
      ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2,
        Or.inr (Or.inr (Or.inl ⟨hg, hmr, hok⟩))⟩⟩)⟩)
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvIdx
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (rw [hisC] at hfr hok; exact
      ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, hok⟩)))⟩⟩)⟩)
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvSimp
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => ?_⟩
    c0_hstraight; apply hQ r hr01; intro h1
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (rw [hisC] at hfr hok; exact
      ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨hg, hok⟩)))⟩⟩)⟩)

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
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    (hInt : Γ.Has "cpc_check_op_int" cpcCheckOpIntSpec)
    (hReal : Γ.Has "cpc_check_op_real" cpcCheckOpRealSpec)
    (hBvIdx : Γ.Has "cpc_check_op_bv_idx" cpcCheckOpBvIdxSpec)
    (hBvSimp : Γ.Has "cpc_check_op_bv_simple" cpcCheckOpBvSimpleSpec) :
    ∀ xs m Q X, cpcCheckOneNodeModeSpec xs m Q X →
      Func.wp Γ cpc_check_one_node_mode_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, mode, ⟨⟩⟩ m Q X ⟨in0, cert, R, hctx, hm, hQ⟩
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
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_same (ts := [i32, i32, i32])
          (fun (sortB, locNP, locNL, ()) =>
            sortB.toNat = rawSortBound (isCertW != 0#32) in0 cert ∧
            locNP.toNat = t.2.2.1 ∧ locNL.toNat = t.2.2.2.2)
          (fun _ (sortB, locNP, locNL, ()) ⟨hsortB, hlocNP, hlocNL⟩ => ?_)
          (fun _ _hJH => ?_)
        · sym =>
            fsteps_nogrp
            all_goals ftactic => try exact herr0
            ftactic =>
              clear hmBoth Rboth
              have hsortLt : nr.sort_id.toNat < rawSortBound (isCertW != 0#32) in0 cert := by
                dsimp only [nr]; rw [← hsortB]; bv_omega
              have harLe6 : (nr.op_ar >>> 16).toNat ≤ 6 := Nat.not_lt.mp (by assumption)
              have hSymsC : (isCertW != 0#32) = true →
                  let ch := (certHdrAt cert).toWire
                  RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat
                    (probHdrAt in0).toWire.nSyms.toNat
                    ((probHdrAt in0).toWire.nSorts.toNat + ch.nSortsX.toNat)
                    (ch.layout.poolXOff / 4) ch.nPoolX.toNat := by
                intro hc; have hb := hctxUnf.2.2.2; simp only [hc, ↓reduceIte] at hb;
                exact hb.2.2.2.2.1
              refine wp_join_same (ts := [])
                (fun () => (nr.op_ar >>> 16) = 5#32 ∨ (nr.op_ar >>> 16) = 6#32)
                (fun _ () har56 => ?_) (fun _ hJSym => ?_)
              · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSymM
                refine ⟨in0, cert, R, hdagm, hctxUnf.2.2.1, hSymsC, hselfLt, hsortLt,
                  fun k hk => (rawNodeCtxUpToMode_prev_props hmodeNe0 hctx hk).1, hhm.elim,
                  fun r hr01 hr1 => ?_⟩
                c0_hstraight; apply hQ r hr01; intro h1
                unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
                have hsymOk := hr1 h1
                cases hisC : (isCertW != 0#32) <;>
                  (rw [hisC] at hsortLt hsymOk; exact ⟨hsortLt, harLe6, Or.inl ⟨har56, hsymOk⟩⟩)
              · c0_hfast_nogrp_nobound
                · apply hJSym; exact Or.inl (by dsimp only [nr]; bv_omega)
                · apply hJSym; exact Or.inr (by dsimp only [nr]; bv_omega)
                · have harLe4 : (nr.op_ar >>> 16).toNat ≤ 4 := by
                    have h5 : (nr.op_ar >>> 16) ≠ 5#32 := by assumption
                    have h6 : (nr.op_ar >>> 16) ≠ 6#32 := by assumption
                    have : (nr.op_ar >>> 16).toNat ≠ 5 := fun h => h5 (BitVec.eq_of_toNat_eq h)
                    have : (nr.op_ar >>> 16).toNat ≠ 6 := fun h => h6 (BitVec.eq_of_toNat_eq h)
                    omega
                  obtain ⟨Rboth2, hmBoth2⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      clear hmBoth2 Rboth2
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPk
                      refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
                      try c0_hstraight
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
                      refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne,
                        hhm.elim, ?_⟩
                      dsimp only; c0_hstraight
                      refine wp_jnz_split (fun har4Raw => ?_) (fun hNotAr4Raw => ?_)
                      · -- `ar == CPC_AR_LITERAL (4)`
                        have har4 : (nr.op_ar >>> 16) = 4#32 := beq_iff_eq.mp har4Raw
                        clear har4Raw; c0_hstraight
                        refine wp_join_same (ts := [i64])
                          (fun (bp, ()) => bp = if (isCertW != 0#32) then certPtr else in0Ptr)
                          (fun _ (bp, ()) hbpEq => ?_)
                          (fun _ hJBp => by
                            c0_hfast_nobound
                            · apply hJBp
                              have h0 : isCertW = 0#32 := by bv_omega
                              simp [h0]
                            · apply hJBp
                              have hne : (isCertW != 0#32) = true := bne_iff_ne.mpr (by bv_omega)
                              simp [hne])
                        subst hbpEq
                        have hpbSub : rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert -
                            (if (isCertW != 0#32) then certPtr else in0Ptr) =
                              BitVec.ofNat 64 t.2.1 := by
                          rw [hlpB.2.2.1, show 4 * (t.2.1 / 4) = t.2.1 by
                            have := hlpB.2.1; dsimp only [t]; omega]; bv_omega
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
                              nr.sort_id.toNat = 0x0000000200000000#64 :=
                            bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hspB; exact hspB)
                          obtain ⟨RnL, hmNL⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hmNL RnL
                              obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRealLit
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
                        · have hopNeRl : (nr.op_ar &&& 0xFFFF#32) ≠ 0x003E#32 :=
                            beq_eq_false_iff_ne.mp hnotRlB
                          obtain ⟨RnL, hmNL⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hmNL RnL
                              obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeLit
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
                                 exact ⟨hsortLt, harLe6, Or.inr (Or.inl ⟨har4, Or.inr ⟨hopNeRl,
                                   hlitOk⟩⟩)⟩)
                      · -- `ar ≤ 3`:
                        have harNe4 : (nr.op_ar >>> 16) ≠ 4#32 := beq_eq_false_iff_ne.mp hNotAr4Raw
                        clear hNotAr4Raw
                        have harLe3 : (nr.op_ar >>> 16).toNat ≤ 3 := by
                          have : (nr.op_ar >>> 16).toNat ≠ 4 :=
                            fun h => harNe4 (BitVec.eq_of_toNat_eq h)
                          omega
                        -- Check `DT_TESTER || DT_UPDATER || FORALL || EXISTS`:
                        c0_hstraight
                        refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
                            (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
                            (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
                            (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32)
                          (fun _ hdtOp => by
                            c0_hstraight
                            refine wp_jnz_split' (fun _ => by
                              c0_hfast_nogrp_nobound; exact herr0) (fun hdtB => ?_)
                            have hdtM : modeAllowDtQuant mode = true :=
                              bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hdtB)
                            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val];
                            apply hDtQuant
                            refine ⟨mode, in0, cert, R, hdagm, hctxUnf.2.2.1, hSymsC, hselfLt,
                              hsortLt,
                              fun k hk => let hp := rawNodeCtxUpToMode_prev_props hmodeNe0 hctx hk;
                              ⟨hp.1, hp.2.2⟩,
                              hhm.elim, fun r hr01 hr1 => ?_⟩
                            c0_hstraight; apply hQ r hr01; intro h1
                            unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
                            have hok := hr1 h1
                            cases hisC : (isCertW != 0#32) <;>
                              (rw [hisC] at hsortLt hok
                               exact ⟨hsortLt, harLe6, Or.inr (Or.inr ⟨harLe3, Or.inl ⟨hdtM, hdtOp,
                                 hok⟩⟩)⟩))
                          (fun _ hJDt => ?_)
                        refine wp_jnz_split' (fun hB => by
                          c0_hfast_nogrp_nobound; exact hJDt (Or.inl (beq_iff_eq.mp hB)))
                          (fun hnA3 => ?_)
                        c0_hstraight
                        refine wp_jnz_split' (fun hB => by
                          c0_hfast_nogrp_nobound; exact hJDt (Or.inr (Or.inl (beq_iff_eq.mp hB))))
                          (fun hnA4 => ?_)
                        c0_hstraight
                        refine wp_jnz_split' (fun hB => by
                          c0_hfast_nogrp_nobound
                          exact hJDt (Or.inr (Or.inr (Or.inl (beq_iff_eq.mp hB)))))
                          (fun hnA0 => ?_)
                        c0_hstraight
                        refine wp_jnz_split' (fun hB => by
                          c0_hfast_nogrp_nobound
                          exact hJDt (Or.inr (Or.inr (Or.inr (beq_iff_eq.mp hB)))))
                          (fun hnA1 => ?_)
                        have hnotDtQ : ¬ ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
                            (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
                            (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
                            (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32) := by
                          rintro (h | h | h | h)
                          · exact beq_eq_false_iff_ne.mp hnA3 h
                          · exact beq_eq_false_iff_ne.mp hnA4 h
                          · exact beq_eq_false_iff_ne.mp hnA0 h
                          · exact beq_eq_false_iff_ne.mp hnA1 h
                        -- Join across 4-way arity framing check into `RawOpFramedAt`:
                        refine wp_join_same (ts := [])
                          (fun () => RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
                          (fun _ () hfr => ?_) (fun _ hJFr => ?_)
                        · -- 5-way operator dispatch (`core`/`int`/`real`/`bv_idx`/`bv_simple`)
                          have hdisp := cpc_check_one_node_mode_op_dispatch_wp (X := X) Γ
                            hCore hInt hReal hBvIdx hBvSimp hmodeNe0 hctx hfr hnotDtQ rfl rfl
                              hhm.elim hQ
                          rcases hdisp with ⟨hdCore, hdInt, hdReal, hdBvIdx, hdBvSimp⟩
                          refine wp_join_same (ts := [])
                            (fun () => (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
                              (nr.op_ar &&& 0xFFFF#32) = 0x0090#32)
                            (fun _ () hg => hdCore hg) (fun _ hJC1 => ?_)
                          c0_hfast_nogrp_nobound
                          · apply hJC1; exact Or.inl (by bv_omega)
                          · apply hJC1; exact Or.inr (by bv_omega)
                          · refine wp_join_same (ts := [])
                              (fun () =>
                                (0x0020 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                                  (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x002F) ∨
                                (nr.op_ar &&& 0xFFFF#32) = 0x0091#32 ∨
                                (nr.op_ar &&& 0xFFFF#32) = 0x0092#32)
                              (fun _ () hg => hdInt hg) (fun _ hJC2 => ?_)
                            dsimp only
                            refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_)
                              (fun _ hJC2a => by
                                c0_hfast_nogrp_nobound
                                · apply hJC2; exact Or.inl (by dsimp only [nr]; bv_omega)
                                · exact hJC2a () trivial
                                · exact hJC2a () trivial)
                            c0_hfast_nogrp_nobound
                            · apply hJC2; exact Or.inr (Or.inl (by bv_omega))
                            · apply hJC2; exact Or.inr (Or.inr (by bv_omega))
                            · refine wp_join_same (ts := [])
                                (fun () =>
                                  (0x0030 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                                    (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x003D) ∨
                                  (nr.op_ar &&& 0xFFFF#32) = 0x0093#32)
                                (fun _ () hg => by
                                  c0_hstraight
                                  refine wp_jnz_split' (fun _ => by
                                    c0_hfast_nogrp_nobound; exact herr0) (fun hmrB => ?_)
                                  have hmr : modeAllowReal mode = true :=
                                    bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hmrB)
                                  exact hdReal ⟨hg, hmr⟩)
                                (fun _ hJC2r => ?_)
                              dsimp only
                              refine wp_join_same (ts := []) (fun () => True) (fun _ () _ => ?_)
                                (fun _ hJC2ra => by
                                  c0_hfast_nogrp_nobound
                                  · apply hJC2r; exact Or.inl (by dsimp only [nr]; bv_omega)
                                  · exact hJC2ra () trivial
                                  · exact hJC2ra () trivial)
                              c0_hfast_nogrp_nobound
                              · apply hJC2r; exact Or.inr (by bv_omega)
                              · refine wp_join_same (ts := [])
                                  (fun () =>
                                    (0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                                      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B) ∨
                                    (nr.op_ar &&& 0xFFFF#32) = 0x006B#32)
                                  (fun _ () hg => hdBvIdx hg) (fun _ hJC3 => ?_)
                                dsimp only
                                refine wp_join_same (ts := [])
                                  (fun () => ¬ (0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
                                    (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B))
                                  (fun _ () hNot56_5B => ?_)
                                  (fun _ hJC3a => by
                                    c0_hfast_nogrp_nobound
                                    · apply hJC3; exact Or.inl (by dsimp only [nr]; bv_omega)
                                    · apply hJC3a; dsimp only [nr]; bv_omega
                                    · apply hJC3a; dsimp only [nr]; bv_omega)
                                c0_hfast_nogrp_nobound
                                · apply hJC3; exact Or.inr (by bv_omega)
                                · exact hdBvSimp ⟨by bv_omega, by bv_omega, fun h =>
                                    h.elim hNot56_5B (by bv_omega)⟩
                                · exact herr0
                                · exact herr0
                        · -- 4-way arity framing check establishing `RawOpFramedAt`:
                          obtain ⟨RnF, hmNF⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                          c0_hstraight
                          refine wp_jnz_split (fun har0Raw => ?_) (fun hNotAr0Raw => ?_)
                          · have har0 : (nr.op_ar >>> 16) = 0#32 := beq_iff_eq.mp har0Raw
                            sym =>
                              fsteps
                              all_goals ftactic => try exact herr0
                              tactic =>
                                clear hmNF RnF
                                have ha0z : nr.a0 = 0#32 := by dsimp only [nr]; bv_omega
                                have ha1z : nr.a1 = 0#32 := by dsimp only [nr]; bv_omega
                                cases hisC : (isCertW != 0#32) <;>
                                  (rw [hisC] at hsortLt; exact ⟨hsortLt, harLe3, Or.inl ⟨har0,
                                    ha0z, ha1z⟩⟩)
                          · have harNe0 : (nr.op_ar >>> 16) ≠ 0#32 :=
                            beq_eq_false_iff_ne.mp hNotAr0Raw
                            refine wp_join_same (ts := [])
                              (fun () => RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
                              (fun _ () h => hJFr () h) (fun _ hJFr1 => ?_)
                            dsimp only; c0_hstraight
                            refine wp_jnz_split (fun har1Raw => ?_) (fun hNotAr1Raw => ?_)
                            · have har1 : (nr.op_ar >>> 16) = 1#32 := beq_iff_eq.mp har1Raw
                              sym =>
                                fsteps
                                all_goals ftactic => try exact herr0
                                tactic =>
                                  clear hmNF RnF
                                  have ha0Lt : nr.a0.toNat < selfId.toNat :=
                                    by dsimp only [nr]; bv_omega
                                  have ha1z : nr.a1 = 0#32 := by dsimp only [nr]; bv_omega
                                  cases hisC : (isCertW != 0#32) <;>
                                    (rw [hisC] at hsortLt; exact ⟨hsortLt, harLe3,
                                      Or.inr (Or.inl ⟨har1, ha0Lt, ha1z⟩)⟩)
                            · have harNe1 : (nr.op_ar >>> 16) ≠ 1#32 :=
                              beq_eq_false_iff_ne.mp hNotAr1Raw
                              refine wp_join_same (ts := [])
                                (fun () => RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
                                (fun _ () h => hJFr1 () h) (fun _ hJFr2 => ?_)
                              dsimp only; c0_hstraight
                              refine wp_jnz_split (fun har2Raw => ?_) (fun hNotAr2Raw => ?_)
                              · have har2 : (nr.op_ar >>> 16) = 2#32 := beq_iff_eq.mp har2Raw
                                sym =>
                                  fsteps
                                  all_goals ftactic => try exact herr0
                                  tactic =>
                                    clear hmNF RnF
                                    have ha0Lt : nr.a0.toNat < selfId.toNat :=
                                      by dsimp only [nr]; bv_omega
                                    have ha1Lt : nr.a1.toNat < selfId.toNat :=
                                      by dsimp only [nr]; bv_omega
                                    cases hisC : (isCertW != 0#32) <;>
                                      (rw [hisC] at hsortLt; exact ⟨hsortLt, harLe3,
                                        Or.inr (Or.inr (Or.inl ⟨har2, ha0Lt, ha1Lt⟩))⟩)
                              · have harNe2 : (nr.op_ar >>> 16) ≠ 2#32 :=
                                beq_eq_false_iff_ne.mp hNotAr2Raw
                                have har3 : (nr.op_ar >>> 16) = 3#32 :=
                                  bv32_eq3_of_le_ne harLe3 harNe0 harNe1 harNe2
                                sym =>
                                  fsteps_nogrp
                                  all_goals ftactic => try exact herr0
                                  ftactic =>
                                    clear hmNF RnF
                                    have ha1Ge3 : 3 ≤ nr.a1.toNat := by dsimp only [nr]; bv_omega
                                    have ha01Le : nr.a0.toNat + nr.a1.toNat ≤ t.2.2.1 := by
                                      dsimp only [nr]; rw [← hlocNP]; bv_omega
                                    obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolLt
                                    refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                                      t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
                                      by have := nr.a1.isLt; change nr.a1.toNat ≤ 4294967295; omega,
                                      by have := hlpB.2.2.2.1; dsimp only [t, nr] at *; omega,
                                      hmBuf, fun rp hrp01 hrp1 => ?_⟩
                                    clear hmBuf Rbuf; c0_hfast_nobound
                                    · exact herr0
                                    · apply hJFr2; have hplt := hrp1 (by bv_omega)
                                      cases hisC : (isCertW != 0#32) <;>
                                        (dsimp only [t] at ha01Le hplt
                                         rw [hisC] at hsortLt ha01Le hplt
                                         exact ⟨hsortLt, harLe3, Or.inr (Or.inr (Or.inr ⟨har3,
                                           ha1Ge3, ha01Le, hplt⟩))⟩)
        · by_cases hw0 : isCertW = 0#32
          · subst hw0; sym => fsteps; tactic => exact ⟨rfl, rfl, rfl⟩
          · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hw0
            clear hmBoth Rboth
            have hdagT := hdag; rw [hisC] at hdagT
            have hctxB := hctxUnf.2.2.2; rw [hisC] at hctxB; simp only [↓reduceIte] at hctxB
            have hhmT := hhm.elim; rw [hisC] at hhmT
            obtain ⟨Rall, hmAll⟩ := focus_probHdr_certHdr_and_certNodeRec
              hdagT hctxB.1 (hisC ▸ hselfLt) hhmT
            have hcB := hdagT.2.2; simp only [↓reduceIte] at hcB
            sym =>
              fsteps
              tactic =>
                have hsum := bv32_add_toNat_lt (a := (probHdrAt in0).n_sorts)
                  (b := (certHdrAt cert).n_sorts_x)
                  (by change (probHdrAt in0).toWire.nSorts.toNat +
                        (certHdrAt cert).toWire.nSortsX.toNat < 4294967295
                      simpa [noneId] using hcB.2.2.1)
                dsimp only [t]; simp only [rawSortBound, rawLocalPoolLit, hisC, ↓reduceIte]
                exact ⟨hsum, rfl, rfl⟩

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
