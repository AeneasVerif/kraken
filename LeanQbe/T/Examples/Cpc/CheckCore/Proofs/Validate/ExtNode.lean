/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsBvTable
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeSymDt
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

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

/-! ## 1. `RawNodeCtxUpToMode` Projection, Arithmetic, & Conversion Lemmas -/

private theorem buf_len_le64 {base : BitVec 64} {bs : List UInt8}
    (h : base.toNat + bs.length < 2 ^ 64) : bs.length ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)

private theorem focus_certHdr_of_dag {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hc : isCert = true)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    (bytes certPtr (certHdrAt cert).toBytes ⋆
      (bytes (certPtr + 64#64) (cert.drop 64) ⋆ (bytes in0Ptr in0 ⋆ R))) m := by
  subst hc; exact bytes_focus_certHdr hdag.2.2.1.1 (buf_len_le64 hdag.2.2.2.1) (cpcBufs_cert rfl hm)

private theorem dag_cert_sort_lim {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hc : isCert = true) :
    (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat < 4294967295 := by
  subst hc; exact hdag.2.2.2.2.1

private theorem sep_assoc_r {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (P ⋆ (Q ⋆ R)) m := pred_cast (sep_assoc _ _ _) h

private theorem sep_flip2 {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (Q ⋆ (P ⋆ R)) m := pred_cast (sep_comm_l _ _ _) (pred_cast (sep_assoc _ _ _) h)

private theorem ptr_sub_add_cancel (base : BitVec 64) (off : Nat) :
    base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem pool_rd_bound {wOff idx nPool bufLen : Nat}
    (hidx : idx < nPool) (hlen : 4 * (wOff + nPool) ≤ bufLen) :
    4 * (wOff + idx) + 4 ≤ bufLen := by
  rw [← Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hidx wOff)) hlen

private theorem pool_span_bound {wOff a b nPool bufLen : Nat}
    (hab : a + b ≤ nPool) (hlen : 4 * (wOff + nPool) ≤ bufLen) :
    4 * (wOff + a + b) ≤ bufLen := by
  rw [Nat.add_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hab wOff)) hlen

private theorem pool3_rd_bound {wOff a0 k nPool bufLen : Nat}
    (hk : k < 3) (ha03 : a0 + 3 ≤ nPool) (hlen : 4 * (wOff + nPool) ≤ bufLen) :
    4 * (wOff + a0 + k) + 4 ≤ bufLen := by
  rw [Nat.add_assoc]
  exact pool_rd_bound (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a0) ha03) hlen

private theorem bv32_add1_toNat {j : BitVec 32} {n : Nat} (hj : j.toNat < n)
    (hn : n < 2 ^ 32) : (j + 1#32).toNat = j.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj hn)]

private theorem nat_lt_of_lt_succ_ne {k j : Nat} (hk : k < j + 1) (hne : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hne

private theorem nat_le_pred_of_ne {n m : Nat} (hle : n ≤ m + 1) (hne : n ≠ m + 1) : n ≤ m :=
  Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne)

private theorem bv32_eq3_of_le_ne {x : BitVec 32} (hle : x.toNat ≤ 3)
    (h0 : x ≠ 0#32) (h1 : x ≠ 1#32) (h2 : x ≠ 2#32) : x = 3#32 := by
  apply BitVec.eq_of_toNat_eq
  have hn0 : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have hn1 : x.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have hn2 : x.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
  have hge1 : 1 ≤ x.toNat := Nat.pos_of_ne_zero hn0
  have hge2 : 2 ≤ x.toNat := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge1 hn1.symm)
  exact Nat.le_antisymm hle (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge2 hn2.symm))

private theorem bv32_add_toNat_lt {a b : BitVec 32} (h : a.toNat + b.toNat < 4294967295) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem bv32_ofNat_u32_toNat' (bs : List UInt8) (w : Nat) :
    (BitVec.ofNat 32 (u32AtBytes bs w)).toNat = u32AtBytes bs w := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs w)]

private theorem poolOff_lt_2p40 {a b c : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    64 + 16 * (a + b + c) < 2 ^ 40 :=
  Nat.lt_trans (Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add (Nat.add_lt_add ha hb) hc) (by decide)) 64)
    (by decide)

private theorem rawNodeCtxUpToMode_self_lt {mode : BitVec 64} {isCert : Bool}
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

private theorem rawNodeCtxUpToMode_bv_width_pos {mode : BitVec 64} {isCert : Bool}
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
    have hpb := probLayout_bounds hdag.1; dsimp only at hpb
    have hsrOk : RawOneSortOkMode mode
        (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid) sid := by
      by_cases hlt : sid < (probHdrAt in0).toWire.nSorts.toNat
      · have h1 := hSortsP sid hlt; rw [hpb.1, Nat.zero_add] at h1
        simpa [rawSortRec, hlt] using h1
      · have hisC : isCert = true := by
          cases isCert with
          | true => rfl
          | false =>
            simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte] at hsid
            exact absurd hsid hlt
        subst hisC; simp only [↓reduceIte] at hb hdag
        have hcb := certLayout_bounds hdag.2.2.1; dsimp only at hcb
        simp only [rawSortBound, ↓reduceIte] at hsid
        have hge := Nat.le_of_not_lt hlt
        have h1 := hb.2.2.2.1 (sid - (probHdrAt in0).toWire.nSorts.toNat)
          (Nat.sub_lt_left_of_lt_add hge hsid)
        rw [hcb.1, Nat.add_sub_of_le hge] at h1
        simpa [rawSortRec, hlt] using h1
    unfold rawSortPack at hbv ⊢; dsimp only at hbv ⊢
    rw [bv64_pack_hi32] at hbv; rw [bv64_pack_lo32]
    have hkind3 : (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).kind = 3#32 := by
      have h1 := congrArg BitVec.toNat hbv
      rw [bv32_setWidth64_toNat] at h1
      exact BitVec.eq_of_toNat_eq h1
    unfold RawOneSortOkMode at hsrOk
    cases hsub : modeAllowSubExt mode
    · rw [hsub] at hsrOk; simp only [Bool.false_eq_true, ↓reduceIte] at hsrOk
      rcases hsrOk.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h1, _⟩ | h | ⟨h, _⟩ <;>
        first | exact h1 | (rw [hkind3] at h; exact absurd h (by decide))
    · rw [hsub] at hsrOk; simp only [↓reduceIte] at hsrOk
      rcases hsrOk.2 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, h1, _⟩ | h | ⟨h, _⟩⟩ | ⟨h, _, _⟩ <;>
        first | exact h1 | (rw [hkind3] at h; exact absurd h (by decide))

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
  · subst hm0; unfold RawOneNodeOkMode at hok; simp only [↓reduceIte] at hok
    rcases hok with ⟨hsort, _, hbr⟩
    refine ⟨hsort, ?_, ?_⟩
    · intro har4 _ ha1_1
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

private theorem rawNodeCtxUpToMode_prev_props {mode : BitVec 64} {isCert : Bool}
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
    have hnr : rawNodeRec in0 [] k = rawNodeRec in0 cert k := by
      simp only [rawNodeRec, hltN, ↓reduceIte]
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
      have hnr : rawNodeRec in0 [] k = rawNodeRec in0 cert k := by
        simp only [rawNodeRec, hltN, ↓reduceIte]
      dsimp only; rw [hdecF]; rw [hnr] at hp
      simp only [rawSortBound, rawSymBound, rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      exact ⟨Nat.lt_of_lt_of_le hp.1 (Nat.le_add_right _ _), hp.2.1,
        fun h => Nat.lt_of_lt_of_le (hp.2.2 h) (Nat.le_add_right _ _)⟩
    · have hgeN : (probHdrAt in0).toWire.nNodes.toNat ≤ k := Nat.le_of_not_lt hltN
      have hdecT : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ k) = true := decide_eq_true hgeN
      have hok := hb.2.2.2.2.2 (k - (probHdrAt in0).toWire.nNodes.toNat)
        (Nat.sub_lt_sub_right hgeN hk)
      simp only [↓reduceIte] at hok
      rw [Nat.add_sub_of_le hgeN] at hok
      have hp := rawOneNodeOkMode_props hok
      dsimp only; rw [hdecT]; exact hp

private theorem rawOpNodeCtx_of_rawNodeCtxUpToMode {mode : BitVec 64} {isCert : Bool}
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
    simp only [rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte]
    exact hpb.2.2.2.1 ▸ poolOff_lt_2p40 (probHdrAt in0).n_sorts.isLt
      (probHdrAt in0).n_syms.isLt (probHdrAt in0).n_nodes.isLt
  | true =>
    have hcb := certLayout_bounds hdag.2.2.1
    simp only [rawLocalPoolLit, ↓reduceIte]
    exact hcb.2.2.2.1 ▸ poolOff_lt_2p40 (certHdrAt cert).n_sorts_x.isLt
      (certHdrAt cert).n_syms_x.isLt (certHdrAt cert).n_nodes_x.isLt

private theorem rawNodeCtxUpTo_of_mode0 {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawNodeCtxUpToMode 0#64 isCert in0Ptr in0 certPtr cert selfId) :
    RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId := by
  unfold RawNodeCtxUpToMode at hctx; simp only [↓reduceIte] at hctx; exact hctx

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

private theorem rawNodeCtxUpToMode_symsC {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {selfId : Nat}
    (hmodeNe0 : mode ≠ 0#64)
    (hctx : RawNodeCtxUpToMode mode isCert in0Ptr in0 certPtr cert selfId) :
    isCert = true →
      let ch := (certHdrAt cert).toWire
      RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat
        (probHdrAt in0).toWire.nSyms.toNat
        ((probHdrAt in0).toWire.nSorts.toNat + ch.nSortsX.toNat)
        (ch.layout.poolXOff / 4) ch.nPoolX.toNat := by
  unfold RawNodeCtxUpToMode at hctx; simp only [hmodeNe0, ↓reduceIte] at hctx
  intro hc; have hb := hctx.2.2.2; simp only [hc, ↓reduceIte] at hb; exact hb.2.2.2.2.1

/-! ## 2. Op Framing, `RawOneNodeOkMode` Constructors, Load, & Call Helpers -/

private theorem rawOneNodeOkMode_of_sym {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {selfId : Nat} (hmodeNe0 : mode ≠ 0#64)
    (hsortLt : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (harLe6 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 6)
    (har56 : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 5#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 6#32)
    (hsymOk : RawNodeSymOkMode mode isCert in0 cert selfId) :
    RawOneNodeOkMode mode isCert in0 cert selfId := by
  unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
  cases isCert <;> exact ⟨hsortLt, harLe6, Or.inl ⟨har56, hsymOk⟩⟩

private theorem rawOneNodeOkMode_of_realLit {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {selfId : Nat} (hmodeNe0 : mode ≠ 0#64)
    (hsortLt : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (harLe6 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 6)
    (har4 : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 4#32)
    (hopRl : ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x003E#32)
    (hmr : modeAllowReal mode = true)
    (hdsp : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
      (rawNodeRec in0 cert selfId).sort_id.toNat = 0x0000000200000000#64)
    (hrok : RawRealLitOk (rawLocalPoolLit isCert in0 cert).1
      (rawLocalPoolLit isCert in0 cert).2.2.2.1 (rawLocalPoolLit isCert in0 cert).2.2.2.2
      (rawNodeRec in0 cert selfId).a0 (rawNodeRec in0 cert selfId).a1) :
    RawOneNodeOkMode mode isCert in0 cert selfId := by
  unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
  cases isCert <;>
    exact ⟨hsortLt, harLe6, Or.inr (Or.inl ⟨har4, Or.inl ⟨hopRl, hmr, hdsp, hrok⟩⟩)⟩

private theorem rawOneNodeOkMode_of_nodeLit {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {selfId : Nat} (hmodeNe0 : mode ≠ 0#64)
    (hsortLt : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (harLe6 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 6)
    (har4 : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 4#32)
    (hopNeRl : ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) ≠ 0x003E#32)
    (hlitOk : RawNodeLitOk (rawLocalPoolLit isCert in0 cert).1
      (rawLocalPoolLit isCert in0 cert).2.2.2.1 (rawLocalPoolLit isCert in0 cert).2.2.2.2
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32)
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
        (rawNodeRec in0 cert selfId).sort_id.toNat)
      (rawNodeRec in0 cert selfId).a0 (rawNodeRec in0 cert selfId).a1) :
    RawOneNodeOkMode mode isCert in0 cert selfId := by
  unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
  cases isCert <;>
    exact ⟨hsortLt, harLe6, Or.inr (Or.inl ⟨har4, Or.inr ⟨hopNeRl, hlitOk⟩⟩)⟩

private theorem rawOneNodeOkMode_of_dtq {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {selfId : Nat} (hmodeNe0 : mode ≠ 0#64)
    (hsortLt : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (harLe6 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 6)
    (harLe3 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 3)
    (hdtM : modeAllowDtQuant mode = true)
    (hdtOp : ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
      ((rawNodeRec in0 cert selfId).op_ar &&& 0xFFFF#32) = 0x00A1#32)
    (hok : RawNodeDtQuantOk isCert in0 cert selfId) :
    RawOneNodeOkMode mode isCert in0 cert selfId := by
  unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
  cases isCert <;>
    exact ⟨hsortLt, harLe6, Or.inr (Or.inr ⟨harLe3, Or.inl ⟨hdtM, hdtOp, hok⟩⟩)⟩

private theorem rawOneNodeOkMode_of_core {mode : BitVec 64} {isCert : Bool}
    {in0 cert : List UInt8} {selfId : Nat} (hmodeNe0 : mode ≠ 0#64)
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
    (hmodeNe0 : mode ≠ 0#64) (hsub : modeAllowSubExt mode = true)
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
    (hok : RawOpCoreOk in0 cert
      (rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId))
      0x0090#32 declSp) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    rawOpChildren t.1 (t.2.1 / 4) nr = [nr.a0.toNat] ∧
    nr.a0.toNat < rawNodeBound isCert in0 cert := by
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
  · rw [har] at hcnt3
    simp only [show (0#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte] at hcnt3
    exact absurd hcnt3 (by decide)
  · rw [har] at hcnt3
    simp only [show (1#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte] at hcnt3
    exact absurd hcnt3 (by decide)
  · rw [har] at hcnt3
    simp only [show (2#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte] at hcnt3
    exact absurd hcnt3 (by decide)
  · rw [har] at hcnt3; simp only [↓reduceIte] at hcnt3
    have ha01' : (rawNodeRec in0 cert selfId).a0.toNat + (rawNodeRec in0 cert selfId).a1.toNat ≤
        (rawLocalPoolLit isCert in0 cert).2.2.1 := by cases isCert <;> exact ha01
    have hplt' : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (rawNodeRec in0 cert selfId).a0.toNat)
        (rawNodeRec in0 cert selfId).a1.toNat selfId := by cases isCert <;> exact hplt
    refine ⟨hcnt3 ▸ ha01', ?_, Nat.lt_trans (hplt' 1 (hcnt3.symm ▸ by decide)) hopCtx.2.1,
      Nat.lt_trans (hplt' 2 (hcnt3.symm ▸ by decide)) hopCtx.2.1⟩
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
  dsimp only; let nr := rawNodeRec in0 cert selfId; let t := rawLocalPoolLit isCert in0 cert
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
  have hpos : 1 ≤ rawOpCnt nr := Nat.le_trans (by decide : 1 ≤ 2) hge2
  let m := rawOpCnt nr - 1
  have hm : rawOpCnt nr = m + 1 := (Nat.sub_add_cancel hpos).symm
  have hmap : rawOpChildren t.1 (t.2.1 / 4) nr =
      (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0).toNat ::
      (((List.range m).map (· + 1)).map fun j =>
        (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 j).toNat) := by
    unfold rawOpChildren; dsimp only; change (List.range (rawOpCnt nr)).map _ = _
    rw [hm, List.range_succ_eq_map, List.map_cons]
  rw [hcons] at hmap; injection hmap with hc0Eq hrestEq
  refine ⟨hc0Eq, fun c hc => ?_⟩
  rw [hrestEq, List.mem_map] at hc; rcases hc with ⟨k, hkM, hck⟩
  rw [List.mem_map] at hkM; rcases hkM with ⟨i, hiR, rfl⟩
  rw [List.mem_range] at hiR
  exact ⟨i + 1, Nat.succ_le_succ (Nat.zero_le i), hm.symm ▸ Nat.add_lt_add_right hiR 1, hck.symm⟩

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
    simp only [rawOpCnt, har2, show (2#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte]; rfl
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
    simp only [rawOpCnt, har1, show (1#32 : BitVec 32) ≠ 3#32 by decide, ↓reduceIte]; rfl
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
    simp only [rawOpCnt, har3, ha1_3, ↓reduceIte]; rfl
  have h3Eq := rawOpChildren_cnt3 (rawLocalPoolLit isCert in0 cert).1
    ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId) hc3
  rcases hfr.2.2 with ⟨har, _⟩ | ⟨har, _⟩ | ⟨har, _⟩ | ⟨_, _, ha01, hplt⟩
  · rw [har3] at har; exact absurd har (by decide)
  · rw [har3] at har; exact absurd har (by decide)
  · rw [har3] at har; exact absurd har (by decide)
  · have ha1N : (rawNodeRec in0 cert selfId).a1.toNat = 3 := congrArg BitVec.toNat ha1_3
    have ha01' : (rawNodeRec in0 cert selfId).a0.toNat + 3 ≤
        (rawLocalPoolLit isCert in0 cert).2.2.1 := ha1N ▸ (by cases isCert <;> exact ha01)
    have hplt' : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (rawNodeRec in0 cert selfId).a0.toNat)
        (rawNodeRec in0 cert selfId).a1.toNat selfId := by cases isCert <;> exact hplt
    have h0L := hplt' 0 (ha1N.symm ▸ by decide); rw [Nat.add_zero] at h0L
    have h1L := hplt' 1 (ha1N.symm ▸ by decide)
    have h2L := hplt' 2 (ha1N.symm ▸ by decide)
    refine ⟨ha01', ?_, Nat.lt_trans h0L hopCtx.2.1, (hopCtx.2.2.2 _ h0L).1,
      Nat.lt_trans h1L hopCtx.2.1, (hopCtx.2.2.2 _ h1L).1,
      Nat.lt_trans h2L hopCtx.2.1, (hopCtx.2.2.2 _ h2L).1⟩
    dsimp only at h3Eq; rw [h3Eq]
    simp only [rawOpChildAt, har3, show (3#32 : BitVec 32) ≠ 1#32 by decide,
      show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u32AtBytes_lt _ _), Nat.add_zero]

private theorem arr_op_eq_94_of_ne {x : BitVec 32}
    (hg : (0x0080 ≤ (x &&& 0xFFFF#32).toNat ∧ (x &&& 0xFFFF#32).toNat ≤ 0x0082) ∨
      (x &&& 0xFFFF#32) = 0x0094#32)
    (h80 : (x &&& 0xFFFF#32) ≠ 0x0080#32) (h81 : (x &&& 0xFFFF#32) ≠ 0x0081#32)
    (h82 : (x &&& 0xFFFF#32) ≠ 0x0082#32) : (x &&& 0xFFFF#32) = 0x0094#32 := by
  rcases hg with ⟨hlo, hhi⟩ | h94
  · exfalso
    have hn80 : (x &&& 0xFFFF#32).toNat ≠ 0x80 := fun h => h80 (BitVec.eq_of_toNat_eq h)
    have hn81 : (x &&& 0xFFFF#32).toNat ≠ 0x81 := fun h => h81 (BitVec.eq_of_toNat_eq h)
    have hn82 : (x &&& 0xFFFF#32).toNat ≠ 0x82 := fun h => h82 (BitVec.eq_of_toNat_eq h)
    have h1 : 0x81 ≤ (x &&& 0xFFFF#32).toNat := Nat.lt_of_le_of_ne hlo hn80.symm
    have h2 : 0x82 ≤ (x &&& 0xFFFF#32).toNat := Nat.lt_of_le_of_ne h1 hn81.symm
    exact hn82 (Nat.le_antisymm hhi h2)
  · exact h94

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
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => hQ r hr01 fun h1 => ?_⟩
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (
      rw [hisC] at hfr hok
      refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
      cases modeAllowSubExt mode <;> exact Or.inr (Or.inl ⟨hg, hok⟩))
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReal
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => hQ r hr01 fun h1 => ?_⟩
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (
      rw [hisC] at hfr hok
      refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
      cases modeAllowSubExt mode <;> exact Or.inr (Or.inr (Or.inl ⟨hg, hmr, hok⟩)))
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvIdx
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => hQ r hr01 fun h1 => ?_⟩
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (
      rw [hisC] at hfr hok
      refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
      cases modeAllowSubExt mode <;> exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, hok⟩))))
  · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBvSimp
    refine ⟨in0, cert, R, hopCtx, hfr, hm, fun r hr01 hr1 => hQ r hr01 fun h1 => ?_⟩
    have hok := hr1 h1; rw [hopEq] at hg; rw [hopEq, hdeclEq] at hok
    unfold RawOneNodeOkMode; simp only [hmodeNe0, ↓reduceIte]
    cases hisC : (isCertW != 0#32) <;> (
      rw [hisC] at hfr hok
      refine ⟨hfr.1, harLe6, Or.inr (Or.inr ⟨hfr.2.1, Or.inr ⟨hnotDtQ, hfr.2.2, ?_⟩⟩)⟩
      cases modeAllowSubExt mode
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hg, hok⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hg, hok⟩)))))

private theorem wp_join1_eq {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ (J : Cont [t]), wp Γ Q X ((bodies (J, ())).get Member.here (v, ())) m)
    (hentry : ∀ (J : Cont [t]), J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same (fun xs => xs = (v, ()))
    (fun J _ h => h ▸ hbody J) (fun J hJ => hentry J (hJ _ rfl))

private theorem ld_u32_16 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr bs ⋆ R) m)
    (hlen : bs.length = 16) (hs : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hb : off + 4 ≤ 16) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (addr + BitVec.ofNat 64 off)) k) m :=
  wp_load_bytes_off off rfl (by decide) hm rfl (by rw [hlen]; exact hb)
    (by rw [hlen]; decide) hs hk

private theorem ld_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a0) m) :
    wp Γ Q X (.load i32 (.var addr) k) m :=
  wp_load_bytes_zero rfl (by decide) hm rfl (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a0 hk
private theorem ld_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) :
    wp Γ Q X (.load i32 (.var (addr + 4#64)) k) m :=
  ld_u32_16 4 hm nr.toBytes_length nr.slice_a1 (by decide) hk
private theorem ld_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) :
    wp Γ Q X (.load i32 (.var (addr + 8#64)) k) m :=
  ld_u32_16 8 hm nr.toBytes_length nr.slice_op_ar (by decide) hk
private theorem ld_sid {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.sort_id) m) :
    wp Γ Q X (.load i32 (.var (addr + 12#64)) k) m :=
  ld_u32_16 12 hm nr.toBytes_length nr.slice_sort_id (by decide) hk
private theorem ld_skind {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (sr : CpcSortRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr sr.toBytes ⋆ R) m) (hk : wp Γ Q X (k sr.kind) m) :
    wp Γ Q X (.load i32 (.var (addr + 4#64)) k) m :=
  ld_u32_16 4 hm sr.toBytes_length sr.slice_kind (by decide) hk
private theorem ld_sa {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (sr : CpcSortRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr sr.toBytes ⋆ R) m) (hk : wp Γ Q X (k sr.a) m) :
    wp Γ Q X (.load i32 (.var (addr + 8#64)) k) m :=
  ld_u32_16 8 hm sr.toBytes_length sr.slice_a (by decide) hk
private theorem ld_sb {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (sr : CpcSortRec) {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr sr.toBytes ⋆ R) m) (hk : wp Γ Q X (k sr.b) m) :
    wp Γ Q X (.load i32 (.var (addr + 12#64)) k) m :=
  ld_u32_16 12 hm sr.toBytes_length sr.slice_b (by decide) hk
private theorem ld_pns {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hk : wp Γ Q X (k ph.n_sorts) m) :
    wp Γ Q X (.load i32 (.var (base + 8#64)) k) m :=
  wp_load_hdr64_u32 8 hm rfl ph.toBytes_length (by decide) ph.slice_n_sorts hk
private theorem ld_pnn {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hk : wp Γ Q X (k ph.n_nodes) m) :
    wp Γ Q X (.load i32 (.var (base + 16#64)) k) m :=
  wp_load_hdr64_u32 16 hm rfl ph.toBytes_length (by decide) ph.slice_n_nodes hk
private theorem ld_pnp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hk : wp Γ Q X (k ph.n_pool) m) :
    wp Γ Q X (.load i32 (.var (base + 20#64)) k) m :=
  wp_load_hdr64_u32 20 hm rfl ph.toBytes_length (by decide) ph.slice_n_pool hk
private theorem ld_pnl {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hk : wp Γ Q X (k ph.n_lit) m) :
    wp Γ Q X (.load i32 (.var (base + 24#64)) k) m :=
  wp_load_hdr64_u32 24 hm rfl ph.toBytes_length (by decide) ph.slice_n_lit hk
private theorem ld_cns {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (hk : wp Γ Q X (k ch.n_sorts_x) m) :
    wp Γ Q X (.load i32 (.var (base + 8#64)) k) m :=
  wp_load_hdr64_u32 8 hm rfl ch.toBytes_length (by decide) ch.slice_n_sorts_x hk
private theorem ld_cnp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (hk : wp Γ Q X (k ch.n_pool_x) m) :
    wp Γ Q X (.load i32 (.var (base + 20#64)) k) m :=
  wp_load_hdr64_u32 20 hm rfl ch.toBytes_length (by decide) ch.slice_n_pool_x hk
private theorem ld_cnl {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (hk : wp Γ Q X (k ch.n_lit_x) m) :
    wp Γ Q X (.load i32 (.var (base + 24#64)) k) m :=
  wp_load_hdr64_u32 24 hm rfl ch.toBytes_length (by decide) ch.slice_n_lit_x hk

private theorem call_addr_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (isCert : Bool) {in0Ptr certPtr : BitVec 64} {nidW : BitVec 32} {nid : Nat}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hnid : nidW.toNat = nid)
    (hlt : nid < rawNodeBound isCert in0 cert) (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawNodeAddr in0Ptr certPtr in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_addr"
      (.var in0Ptr, .var certPtr, .var nidW, ()) k) m := by
  apply wp_call_of_spec; apply hAddr
  exact ⟨isCert, in0, cert, R, hdag, hnid ▸ hlt, hm, hnid ▸ hk⟩

private theorem call_spack {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (isCert : Bool) {in0Ptr certPtr : BitVec 64} {nSorts sid : BitVec 32}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hns : nSorts.toNat = (probHdrAt in0).toWire.nSorts.toNat)
    (hlt : sid.toNat < rawSortBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawSortPack in0 cert nSorts.toNat sid.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_sort_pack"
      (.var in0Ptr, .var certPtr, .var nSorts, .var sid, ()) k) m := by
  apply wp_call_of_spec; apply hSortPk
  exact ⟨isCert, in0, cert, R, hdag, hns, hlt, hm, hk⟩

private theorem call_pool_base {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (isCert : Bool) {in0Ptr certPtr : BitVec 64} {flagW : BitVec 32}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hflag : flagW ≠ 0#32 → isCert = true) (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawLocalPoolBase (flagW != 0#32) in0Ptr certPtr in0 cert, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_local_pool_base"
      (.var in0Ptr, .var certPtr, .var flagW, ()) k) m := by
  apply wp_call_of_spec; apply hPoolBase
  exact ⟨isCert, in0, cert, R, hdag, hflag, hm, hk⟩

private theorem call_nodesp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (isCert : Bool) {in0Ptr certPtr : BitVec 64} {nidW : BitVec 32}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hlt : nidW.toNat < rawNodeBound isCert in0 cert)
    (hs : (rawNodeRec in0 cert nidW.toNat).sort_id.toNat < rawSortBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (rawNodeSpack in0 cert nidW.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
      (.var in0Ptr, .var certPtr, .var nidW, ()) k) m := by
  apply wp_call_of_spec; apply hNodeSp
  exact ⟨isCert, in0, cert, R, hdag, hlt, hs, hm, hk⟩

private theorem call_child_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    {poolBase base : BitVec 64} {ar a0 a1 : BitVec 32} {aj : Arg Val i32}
    {bs : List UInt8} {poolWordOff : Nat} {R : Mem 64 → Prop}
    {k : Val i32 × Unit → Expr Val Cont rs}
    (hsub : poolBase = base + BitVec.ofNat 64 (4 * poolWordOff))
    (hlen : base.toNat + bs.length < 2 ^ 64)
    (har1 : 1 ≤ ar.toNat) (har3 : ar.toNat ≤ 3)
    (h3 : ar = 3#32 → aj.val.toNat < a1.toNat ∧ 4 * (poolWordOff + a0.toNat + a1.toNat) ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m)
    (hk : wp Γ Q X (k (rawOpChildAt bs poolWordOff ar a0 a1 aj.val.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32, i32]) (bs := [i32]) "cpc_op_child_at"
      (.var poolBase, .var ar, .var a0, .var a1, aj, ()) k) m := by
  apply wp_call_of_spec; apply hChildAt
  exact ⟨base, bs, poolWordOff, R, hsub, hlen, har1, har3, h3, hm, hk⟩

private theorem call_rd32_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {subBase base wordIdx : BitVec 64} {bs : List UInt8} {baseWord wIdx : Nat}
    {R : Mem 64 → Prop} {k : Val i32 × Unit → Expr Val Cont rs}
    (hsub : subBase = base + BitVec.ofNat 64 (4 * baseWord))
    (hlen : base.toNat + bs.length < 2 ^ 64) (hw : baseWord + wordIdx.toNat = wIdx)
    (hbnd : 4 * wIdx + 4 ≤ bs.length) (hm : (bytes base bs ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes bs wIdx), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
      (.var subBase, .var wordIdx, ()) k) m := by
  apply wp_call_of_spec; apply hRd32
  exact ⟨base, bs, baseWord, R, hsub, hlen, hw ▸ hbnd, hm, hw ▸ hk⟩

private theorem call_pool_lt {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    {poolBase base : BitVec 64} {off count bound : BitVec 32}
    {bs : List UInt8} {poolWordOff nPool : Nat} {R : Mem 64 → Prop}
    {k : Val i64 × Unit → Expr Val Cont rs}
    (hsub : poolBase = base + BitVec.ofNat 64 (4 * poolWordOff))
    (hlen : base.toNat + bs.length < 2 ^ 64)
    (ha01 : off.toNat + count.toNat ≤ nPool)
    (hplen : 4 * (poolWordOff + nPool) ≤ bs.length) (hm : (bytes base bs ⋆ R) m)
    (hk : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawPoolLt bs (poolWordOff + off.toNat) count.toNat bound.toNat) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32]) (bs := [i64]) "cpc_check_pool_lt"
      (.var poolBase, .var off, .var count, .var bound, ()) k) m := by
  apply wp_call_of_spec; apply hPoolLt
  exact ⟨base, bs, poolWordOff, R, hsub, hlen, Nat.le_of_lt_succ count.isLt,
    pool_span_bound ha01 hplen, hm, hk⟩

private theorem call_core {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCore : Γ.Has "cpc_check_op_core" cpcCheckOpCoreSpec)
    {in0Ptr certPtr declSp : BitVec 64} {isCertW selfId op : BitVec 32}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {k : Val i64 × Unit → Expr Val Cont rs}
    (hopCtx : RawOpNodeCtx (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hfr : RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (hk : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpCoreOk in0 cert
        (rawOpChildren (rawLocalPoolLit (isCertW != 0#32) in0 cert).1
          ((rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4)
          (rawNodeRec in0 cert selfId.toNat)) op declSp) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32, i64]) (bs := [i64]) "cpc_check_op_core"
      (.var in0Ptr, .var certPtr, .var isCertW, .var selfId, .var op, .var declSp, ()) k) m := by
  apply wp_call_of_spec; apply hCore; exact ⟨in0, cert, R, hopCtx, hfr, hm, hk⟩

private theorem framed_ar0 {isCert : Bool} {in0 cert : List UInt8} {selfId : Nat}
    (hs : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (hle : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 3)
    (har : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 0#32)
    (ha0 : (rawNodeRec in0 cert selfId).a0 = 0#32)
    (ha1 : (rawNodeRec in0 cert selfId).a1 = 0#32) :
    RawOpFramedAt isCert in0 cert selfId := by
  cases isCert <;> exact ⟨hs, hle, Or.inl ⟨har, ha0, ha1⟩⟩

private theorem framed_ar1 {isCert : Bool} {in0 cert : List UInt8} {selfId : Nat}
    (hs : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (hle : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 3)
    (har : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 1#32)
    (ha0 : (rawNodeRec in0 cert selfId).a0.toNat < selfId)
    (ha1 : (rawNodeRec in0 cert selfId).a1 = 0#32) :
    RawOpFramedAt isCert in0 cert selfId := by
  cases isCert <;> exact ⟨hs, hle, Or.inr (Or.inl ⟨har, ha0, ha1⟩)⟩

private theorem framed_ar2 {isCert : Bool} {in0 cert : List UInt8} {selfId : Nat}
    (hs : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (hle : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 3)
    (har : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 2#32)
    (ha0 : (rawNodeRec in0 cert selfId).a0.toNat < selfId)
    (ha1 : (rawNodeRec in0 cert selfId).a1.toNat < selfId) :
    RawOpFramedAt isCert in0 cert selfId := by
  cases isCert <;> exact ⟨hs, hle, Or.inr (Or.inr (Or.inl ⟨har, ha0, ha1⟩))⟩

private theorem framed_ar3 {isCert : Bool} {in0 cert : List UInt8} {selfId : Nat}
    (hs : (rawNodeRec in0 cert selfId).sort_id.toNat < rawSortBound isCert in0 cert)
    (hle : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 3)
    (har : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 3#32)
    (ha1 : 3 ≤ (rawNodeRec in0 cert selfId).a1.toNat)
    (ha01 : (rawNodeRec in0 cert selfId).a0.toNat + (rawNodeRec in0 cert selfId).a1.toNat ≤
      (rawLocalPoolLit isCert in0 cert).2.2.1)
    (hplt : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (rawNodeRec in0 cert selfId).a0.toNat)
      (rawNodeRec in0 cert selfId).a1.toNat selfId) :
    RawOpFramedAt isCert in0 cert selfId := by
  cases isCert <;> exact ⟨hs, hle, Or.inr (Or.inr (Or.inr ⟨har, ha1, ha01, hplt⟩))⟩

private theorem cert_hdr_bounds_eq {isCertW : BitVec 32} {in0 cert : List UInt8}
    (hisC : (isCertW != 0#32) = true)
    (hlim : (probHdrAt in0).toWire.nSorts.toNat +
      (certHdrAt cert).toWire.nSortsX.toNat < 4294967295) :
    ((probHdrAt in0).n_sorts + (certHdrAt cert).n_sorts_x).toNat =
      rawSortBound (isCertW != 0#32) in0 cert ∧
    (certHdrAt cert).n_pool_x.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 ∧
    (certHdrAt cert).n_lit_x.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.2.2 := by
  have hsum := bv32_add_toNat_lt (a := (probHdrAt in0).n_sorts)
    (b := (certHdrAt cert).n_sorts_x) hlim
  simp only [rawSortBound, rawLocalPoolLit, hisC, ↓reduceIte]; exact ⟨hsum, rfl, rfl⟩

private theorem prob_hdr_bounds_eq {isCertW : BitVec 32} {in0 cert : List UInt8}
    (hw0 : isCertW = 0#32) :
    (probHdrAt in0).n_sorts.toNat = rawSortBound (isCertW != 0#32) in0 cert ∧
    (probHdrAt in0).n_pool.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 ∧
    (probHdrAt in0).n_lit.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.2.2 := by
  simp only [hw0, bne_self_eq_false, rawSortBound, rawLocalPoolLit, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl⟩

private theorem lit_off_eq_of_pool_base {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {locNP : BitVec 32}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hlocNP : locNP.toNat = (rawLocalPoolLit isCert in0 cert).2.2.1) :
    (((rawLocalPoolBase isCert in0Ptr certPtr in0 cert -
      (if isCert then certPtr else in0Ptr)) +
      (BitVec.setWidth 64 locNP <<< (2 : Val i64))) +
      (7 : Val i64)) &&& (0xFFFFFFFFFFFFFFF8 : Val i64) =
    BitVec.ofNat 64 (rawLocalPoolLit isCert in0 cert).2.2.2.1 := by
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  have hpbSub : rawLocalPoolBase isCert in0Ptr certPtr in0 cert -
      (if isCert then certPtr else in0Ptr) =
      BitVec.ofNat 64 (rawLocalPoolLit isCert in0 cert).2.1 := by
    rw [hlpB.2.2.1, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hlpB.2.1), ptr_sub_add_cancel]
  rw [hpbSub, bv64_align8_add_shl2 (rawLocalPoolLit_poolOff_lt' hdag), hlocNP, ← hlpB.2.2.2.2.1]

local fc_recipe! ext_sort_addr (hmPh sid) := "
  refine wp_join1_eq (rawSortAddr in0Ptr certPtr in0 $sid) (fun _ => ?_) (fun _ hJS => by
    fsteps_straight; refine ld_pns $hmPh ?_
    fguard_split hltP hgeP
    · fsteps_straight; exact prob_sort_addr_eq in0Ptr certPtr hltP ▸ hJS
    · fsteps_straight; refine ld_pns $hmPh ?_; fsteps_straight
      exact cert_sort_addr_eq in0Ptr certPtr hgeP ▸ hJS)"

local fc_recipe! ext_arr_match_mid (hmPh nNr hmN hnS asr hmAsr hAB hM) := "
  fsteps_straight; refine ld_pns $hmPh (ld_sid $nNr $hmN ?_); fsteps_straight
  refine call_spack hSortPk (isCertW != 0#32) hdag rfl $hnS hm ?_
  fsteps_straight; refine ld_pns $hmPh (ld_sa $asr $hmAsr ?_); fsteps_straight
  refine call_spack hSortPk (isCertW != 0#32) hdag rfl $hAB hm ?_
  fguard_ok herr0 => hsp; fsteps_straight
  refine wp_join0_same ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
      $nNr.sort_id.toNat >>> 32) = 4#64 → $nNr.sort_id.toNat = $asr.a.toNat)
    (fun _ harr => ?_) (fun _ hJ => by
      fguard_split _ hn4
      · fsteps_straight; refine ld_sid $nNr $hmN (ld_sa $asr $hmAsr ?_)
        fguard_ok herr0 => heq; fsteps_straight; exact hJ (fun _ => congrArg BitVec.toNat heq)
      · fsteps_straight; exact hJ (fun h4 => absurd h4 hn4))
  have $hM : RawSortMatchExact in0 cert (probHdrAt in0).toWire.nSorts.toNat
      $nNr.sort_id.toNat $asr.a.toNat := ⟨hsp, harr⟩"

local fc_recipe! ext_arr_match_ret_val (hmPh valNr hmV hvS ssr hmSsr hBB retOk mkOk) := "
  fsteps_straight; refine ld_pns $hmPh (ld_sid $valNr $hmV ?_); fsteps_straight
  refine call_spack hSortPk (isCertW != 0#32) hdag rfl $hvS hm ?_
  fsteps_straight; refine ld_pns $hmPh (ld_sb $ssr $hmSsr ?_); fsteps_straight
  refine call_spack hSortPk (isCertW != 0#32) hdag rfl $hBB hm ?_
  fguard_ok herr0 => hvalSp
  fguard_split _ hn4
  · fsteps_straight; refine ld_sid $valNr $hmV (ld_sb $ssr $hmSsr ?_)
    fguard_ok herr0 => heq; fsteps_straight
    exact $retOk ($mkOk ⟨hvalSp, fun _ => congrArg BitVec.toNat heq⟩)
  · fsteps_straight; exact $retOk ($mkOk ⟨hvalSp, fun h4 => absurd h4 hn4⟩)"

local fc_recipe! ext_arr_match_ret_decl (hmPh ldF asr hmAsr hB retOk mkOk) := "
  fsteps_straight; refine ld_pns $hmPh ($ldF $asr $hmAsr ?_); fsteps_straight
  refine call_spack hSortPk (isCertW != 0#32) hdag rfl $hB hm ?_
  fguard_ok herr0 => hretSp
  fguard_split _ hn4
  · fsteps_straight; refine ld_sid nr hmNode ($ldF $asr $hmAsr ?_)
    fguard_ok herr0 => heq; fsteps_straight
    exact $retOk ($mkOk ⟨hretSp, fun _ => congrArg BitVec.toNat heq⟩)
  · fsteps_straight; exact $retOk ($mkOk ⟨hretSp, fun h4 => absurd h4 hn4⟩)"

local fc_recipe! ext_op_framed (hJFr) := "
  fguard_split har0 hNotAr0
  · fsteps_straight; refine ld_a0 nr hmNode ?_; fguard_ok herr0 => ha0
    fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1
    fsteps_straight; exact $hJFr (framed_ar0 hsortLt harLe3 har0 ha0 ha1)
  · refine wp_join0_same (RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
      (fun _ h => $hJFr h) (fun _ hJFr1 => ?_)
    fguard_split har1 hNotAr1
    · fsteps_straight; refine ld_a0 nr hmNode ?_; fguard_ok herr0 => ha0
      fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1
      fsteps_straight; exact hJFr1 (framed_ar1 hsortLt harLe3 har1 ha0 ha1)
    · refine wp_join0_same (RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
        (fun _ h => hJFr1 h) (fun _ hJFr2 => ?_)
      fguard_split har2 hNotAr2
      · fsteps_straight; refine ld_a0 nr hmNode ?_; fguard_ok herr0 => ha0
        fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1
        fsteps_straight; exact hJFr2 (framed_ar2 hsortLt harLe3 har2 ha0 ha1)
      · have har3 := bv32_eq3_of_le_ne harLe3 hNotAr0 hNotAr1 hNotAr2
        fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1
        fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_); fguard_ok herr0 => hpb
        have ha01Le : nr.a0.toNat + nr.a1.toNat ≤ t.2.2.1 :=
          hlocNP ▸ cpc_bv64_sw_add_toNat nr.a0 nr.a1 ▸ bv32_setWidth64_toNat locNP ▸ hpb
        fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_); fsteps_straight
        refine call_pool_lt hPoolLt hlpB.2.2.1 hlpB.1 ha01Le hlpB.2.2.2.1 hmBuf
          fun rp hrp01 hrp1 => ?_
        fguard_ok herr0 => hrpNe; fsteps_straight
        exact hJFr2 (framed_ar3 hsortLt harLe3 har3 ha1 ha01Le
          (hrp1 (hrp01.resolve_left hrpNe)))"

local fc_recipe! ext_dispatch_ladder (hJC1 hgArr) := "
  fguard_split h => exact $hJC1 (Or.inl h)
  fguard_split h => exact $hJC1 (Or.inr h)
  refine wp_join0_same ((0x0020 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x002F) ∨
      (nr.op_ar &&& 0xFFFF#32) = 0x0091#32 ∨ (nr.op_ar &&& 0xFFFF#32) = 0x0092#32)
    (fun _ hg => hdInt hg) (fun _ hJC2 => ?_)
  refine wp_join0_same_unit (fun _ => ?_) (fun _ hJC2a => by
    fguard_split hlo _
    · fguard_split hhi => exact hJC2 (Or.inl ⟨hlo, hhi⟩)
      fsteps_straight; exact hJC2a
    · fsteps_straight; exact hJC2a)
  fguard_split h => exact hJC2 (Or.inr (Or.inl h))
  fguard_split h => exact hJC2 (Or.inr (Or.inr h))
  refine wp_join0_same ((0x0030 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x003D) ∨ (nr.op_ar &&& 0xFFFF#32) = 0x0093#32)
    (fun _ hg => by fguard_ok herr0 => hmrNe; exact hdReal ⟨hg, bne_iff_ne.mpr hmrNe⟩)
    (fun _ hJC2r => ?_)
  refine wp_join0_same_unit (fun _ => ?_) (fun _ hJC2ra => by
    fguard_split hlo _
    · fguard_split hhi => exact hJC2r (Or.inl ⟨hlo, hhi⟩)
      fsteps_straight; exact hJC2ra
    · fsteps_straight; exact hJC2ra)
  fguard_split h => exact hJC2r (Or.inr h)
  refine wp_join0_same ((0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B) ∨ (nr.op_ar &&& 0xFFFF#32) = 0x006B#32)
    (fun _ hg => hdBvIdx hg) (fun _ hJC3 => ?_)
  refine wp_join0_same (¬ (0x0056 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x005B))
    (fun _ hNot56_5B => ?_) (fun _ hJC3a => by
      fguard_split hlo hnlo
      · fguard_split hhi, hnhi => exact hJC3 (Or.inl ⟨hlo, hhi⟩)
        fsteps_straight; exact hJC3a (fun h => Nat.not_lt_of_ge h.2 hnhi)
      · fsteps_straight; exact hJC3a (fun h => Nat.not_lt_of_ge h.1 hnlo))
  fguard_split h6b, hNot6B => exact hJC3 (Or.inr h6b)
  refine wp_join0_same_unit (fun _ => ?_) (fun _ hJC4 => by
    fguard_split hlo _
    · fguard_split hhi => exact hdBvSimp ⟨hlo, hhi, fun h => h.elim hNot56_5B hNot6B⟩
      fsteps_straight; exact hJC4
    · fsteps_straight; exact hJC4)
  refine wp_join0_same ((0x0080 ≤ (nr.op_ar &&& 0xFFFF#32).toNat ∧
      (nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x0082) ∨ (nr.op_ar &&& 0xFFFF#32) = 0x0094#32)
    (fun _ $hgArr => ?_) (fun _ hJC5 => by
      refine wp_join0_same_unit (fun _ => ?_) (fun _ hJC5a => by
        fguard_split hlo _
        · fguard_split hhi => exact hJC5 (Or.inl ⟨hlo, hhi⟩)
          fsteps_straight; exact hJC5a
        · fsteps_straight; exact hJC5a)
      fguard_split h => exact hJC5 (Or.inr h)
      fsteps_straight; exact herr0)"

/-! ## 3. `cpc_check_one_node_mode` WP Proof -/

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
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_check_one_node_mode_body]
  fguard_split hm0 hmodeNe0
  · change mode = 0#64 at hm0; subst hm0
    fsteps_straight; apply wp_call_of_spec; apply hBaseOne
    exact ⟨in0, cert, R, rawNodeCtxUpTo_of_mode0 hctx, hm, fun r hr01 hr1 =>
      hQ r hr01 fun h1 => by unfold RawOneNodeOkMode; simp only [↓reduceIte]; exact hr1 h1⟩
  · change mode ≠ 0#64 at hmodeNe0
    have hctxUnf := hctx; unfold RawNodeCtxUpToMode at hctxUnf
    simp only [hmodeNe0, ↓reduceIte] at hctxUnf
    have hdagm := hctxUnf.1; have hdag := hdagm.1
    have hselfLt := rawNodeCtxUpToMode_self_lt hctx
    have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
    have hSymsC := rawNodeCtxUpToMode_symsC hmodeNe0 hctx
    let nr := rawNodeRec in0 cert selfId.toNat
    let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
    fsteps_straight; refine call_addr_at hAddr (isCertW != 0#32) hdag rfl hselfLt hm ?_
    obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hm
    have hmPh := sep_assoc_r hmBoth; have hmNode := sep_flip2 hmBoth
    fsteps_straight; refine ld_pns hmPh (ld_pnp hmPh (ld_pnl hmPh ?_)); fsteps_straight
    refine wp_join_same (ts := [i32, i32, i32])
      (fun (sb, np, nl, ()) => sb.toNat = rawSortBound (isCertW != 0#32) in0 cert ∧
        np.toNat = t.2.2.1 ∧ nl.toNat = t.2.2.2.2)
      (fun _ (sortB, locNP, locNL, ()) ⟨hsortB, hlocNP, hlocNL⟩ => ?_) (fun _ hJH => ?_)
    rotate_left
    { fguard_split hcB h0B
      · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hcB
        have hmCh := focus_certHdr_of_dag hdag hisC hm
        fsteps_straight; refine ld_pns hmPh (ld_cns hmCh (ld_cnp hmCh (ld_cnl hmCh ?_)))
        fsteps_straight; exact hJH _ (cert_hdr_bounds_eq hisC (dag_cert_sort_lim hdag hisC))
      · fsteps_straight; exact hJH _ (prob_hdr_bounds_eq h0B) }
    fsteps_straight; refine ld_sid nr hmNode ?_; fguard_ok herr0 => hsb
    have hsortLt : nr.sort_id.toNat < rawSortBound (isCertW != 0#32) in0 cert := hsortB ▸ hsb
    fsteps_straight; refine ld_opar nr hmNode ?_; fsteps_straight; refine ld_opar nr hmNode ?_
    fguard_ok herr0 => harLe6
    refine wp_join0_same ((nr.op_ar >>> 16) = 5#32 ∨ (nr.op_ar >>> 16) = 6#32)
      (fun _ har56 => ?_) (fun _ hJSym => ?_)
    · apply wp_call_of_spec; apply hNodeSymM
      exact ⟨in0, cert, R, hdagm, hctxUnf.2.2.1, hSymsC, hselfLt, hsortLt,
        fun k hk => (rawNodeCtxUpToMode_prev_props hmodeNe0 hctx hk).1, hm, fun r hr01 hr1 =>
          hQ r hr01 fun h1 => rawOneNodeOkMode_of_sym hmodeNe0 hsortLt harLe6 har56 (hr1 h1)⟩
    · fguard_split h5, hn5 => exact hJSym (Or.inl h5)
      fguard_split h6, hn6 => exact hJSym (Or.inr h6)
      have harLe4 : (nr.op_ar >>> 16).toNat ≤ 4 :=
        nat_le_pred_of_ne (nat_le_pred_of_ne harLe6 fun h => hn6 (BitVec.eq_of_toNat_eq h))
          fun h => hn5 (BitVec.eq_of_toNat_eq h)
      fsteps_straight; refine ld_pns hmPh (ld_sid nr hmNode ?_); fsteps_straight
      refine call_spack hSortPk (isCertW != 0#32) hdag rfl hsortLt hm ?_
      fsteps_straight
      refine call_pool_base hPoolBase (isCertW != 0#32) hdag (fun h => bne_iff_ne.mpr h) hm ?_
      fguard_split har4 harNe4
      · fsteps_straight
        refine wp_join1_eq (if (isCertW != 0#32) then certPtr else in0Ptr) (fun _ => ?_)
          (fun _ hJBp => by
            fguard_split hw0 hwn0
            · fsteps_straight
              exact (show in0Ptr = if (isCertW != 0#32) then certPtr else in0Ptr by
                rw [hw0]; rfl) ▸ hJBp
            · fsteps_straight
              exact (show certPtr = if (isCertW != 0#32) then certPtr else in0Ptr by
                rw [bne_iff_ne.mpr hwn0]; rfl) ▸ hJBp)
        have hlitOffEq := lit_off_eq_of_pool_base hdag hlocNP
        obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
        fguard_split hopRl hopNeRl
        · fguard_ok herr0 => hmrNe
          have hmr : modeAllowReal mode = true := bne_iff_ne.mpr hmrNe
          fguard_ok herr0 => hdsp
          fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_); fsteps_straight
          apply wp_call_of_spec; apply hRealLit
          exact ⟨if (isCertW != 0#32) then certPtr else in0Ptr, t.1, t.2.2.2.1, Rbuf,
            congrArg (_ + ·) hlitOffEq, hlpB.1, hlocNL.symm ▸ hlpB.2.2.2.2.2.1, hmBuf,
            fun r hr01 hr1 => hQ r hr01 fun h1 =>
              rawOneNodeOkMode_of_realLit hmodeNe0 hsortLt harLe6 har4 hopRl hmr hdsp
                (hlocNL ▸ hr1 h1)⟩
        · fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_); fsteps_straight
          apply wp_call_of_spec; apply hNodeLit
          exact ⟨if (isCertW != 0#32) then certPtr else in0Ptr, t.1, t.2.2.2.1, Rbuf,
            congrArg (_ + ·) hlitOffEq, hlpB.1, hlocNL.symm ▸ hlpB.2.2.2.2.2.1,
            rawNodeCtxUpToMode_bv_width_pos hctx hsortLt, hmBuf, fun r hr01 hr1 =>
              hQ r hr01 fun h1 =>
                rawOneNodeOkMode_of_nodeLit hmodeNe0 hsortLt harLe6 har4 hopNeRl (hlocNL ▸ hr1 h1)⟩
      · have harLe3 : (nr.op_ar >>> 16).toNat ≤ 3 :=
          nat_le_pred_of_ne harLe4 fun h => harNe4 (BitVec.eq_of_toNat_eq h)
        fsteps_straight
        refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
          (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨ (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32)
          (fun _ hdtOp => ?_) (fun _ hJDt => ?_)
        { fguard_ok herr0 => hdtNe
          have hdtM : modeAllowDtQuant mode = true := bne_iff_ne.mpr hdtNe
          fsteps_straight; apply wp_call_of_spec; apply hDtQuant
          exact ⟨mode, in0, cert, R, hdagm, hctxUnf.2.2.1, hSymsC, hselfLt, hsortLt,
            fun k hk => let hp := rawNodeCtxUpToMode_prev_props hmodeNe0 hctx hk; ⟨hp.1, hp.2.2⟩,
            hm, fun r hr01 hr1 => hQ r hr01 fun h1 =>
              rawOneNodeOkMode_of_dtq hmodeNe0 hsortLt harLe6 harLe3 hdtM hdtOp (hr1 h1)⟩ }
        fguard_split h, hnA3 => exact hJDt (Or.inl h)
        fguard_split h, hnA4 => exact hJDt (Or.inr (Or.inl h))
        fguard_split h, hnA0 => exact hJDt (Or.inr (Or.inr (Or.inl h)))
        fguard_split h, hnA1 => exact hJDt (Or.inr (Or.inr (Or.inr h)))
        have hnotDtQ : ¬ ((nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 ∨ (nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32) := by rintro (h | h | h | h) <;> contradiction
        obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
        refine wp_join0_same (RawOpFramedAt (isCertW != 0#32) in0 cert selfId.toNat)
          (fun _ hfr => ?_) (fun _ hJFr => by frecipe ext_op_framed hJFr)
        have hopCtx := rawOpNodeCtx_of_rawNodeCtxUpToMode hctx
        let declSp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat
        rcases cpc_check_one_node_mode_op_dispatch_wp (X := X) Γ
          hInt hReal hBvIdx hBvSimp hmodeNe0 hctx hfr hnotDtQ rfl rfl hm hQ with
          ⟨hdInt, hdReal, hdBvIdx, hdBvSimp⟩
        refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32).toNat ≤ 0x000F ∨
            (nr.op_ar &&& 0xFFFF#32) = 0x0090#32)
          (fun _ hg => ?_) (fun _ hJC1 => ?_)
        · refine call_core hCore hopCtx hfr hm fun rC hrC01 hrC1 => ?_
          fguard_ok herr0 => hrCNe
          have hokCore := hrC1 (hrC01.resolve_left hrCNe); fsteps_straight
          refine wp_join0_same (RawOpCoreArrGuardOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr)
              (nr.op_ar &&& 0xFFFF#32) declSp nr.sort_id.toNat)
            (fun _ hguard => by
              fsteps_straight
              exact hQ 1#64 (Or.inr rfl) fun _ =>
                rawOneNodeOkMode_of_core hmodeNe0 hfr hnotDtQ hg hokCore hguard)
            (fun _ hJOut => ?_)
          fguard_split hopPur hopNePur
          · have hokP : RawOpCoreOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) 0x0090#32 declSp :=
              hopPur ▸ hokCore
            rcases rawOpCoreOk_purify_props hopCtx hfr hokP with ⟨hch, ha0B⟩
            refine wp_join0_same ((declSp >>> 32) = 4#64 →
                (rawNodeRec in0 cert nr.a0.toNat).sort_id.toNat = nr.sort_id.toNat)
              (fun _ hp => by
                fsteps_straight; apply hJOut; dsimp only [RawOpCoreArrGuardOk]
                refine ⟨fun _ h4 c hc => by
                    rw [List.mem_singleton.mp (hch ▸ hc : c ∈ [nr.a0.toNat])]; exact hp h4,
                  fun h => absurd (hopPur.symm.trans h) (by decide),
                  fun h => False.elim (h.elim (fun h => absurd (hopPur.symm.trans h) (by decide))
                    (fun h => absurd (hopPur.symm.trans h) (by decide)))⟩)
              (fun _ hJP => by
                fguard_split _ hn4
                · fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
                  refine call_addr_at hAddr (isCertW != 0#32) hdag rfl ha0B hm ?_
                  obtain ⟨Rc0, hmC0⟩ := focus_rawNodeRec hdag ha0B hm
                  fsteps_straight
                  refine ld_sid (rawNodeRec in0 cert nr.a0.toNat) hmC0 (ld_sid nr hmNode ?_)
                  fguard_ok herr0 => heq; fsteps_straight
                  exact hJP (fun _ => congrArg BitVec.toNat heq)
                · fsteps_straight; exact hJP (fun h4 => absurd h4 hn4))
          · refine wp_join0_same (RawOpCoreArrGuardOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr)
                (nr.op_ar &&& 0xFFFF#32) declSp nr.sort_id.toNat)
              (fun _ hg2 => by fsteps_straight; exact hJOut hg2) (fun _ hJOut2 => ?_)
            fguard_split hopIte hopNeIte
            · have hokI : RawOpCoreOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr)
                  0x000F#32 declSp := hopIte ▸ hokCore
              rcases rawOpCoreOk_ite_props hopCtx hfr hokI with ⟨ha03Le, hch3, hc1B, hc2B⟩
              let c1 := u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 1)
              let c2 := u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 2)
              refine wp_join0_same ((declSp >>> 32) = 4#64 →
                  (rawNodeRec in0 cert c1).sort_id.toNat = nr.sort_id.toNat ∧
                  (rawNodeRec in0 cert c2).sort_id.toNat = nr.sort_id.toNat)
                (fun _ hite => by
                  fsteps_straight; apply hJOut2; dsimp only [RawOpCoreArrGuardOk]
                  refine ⟨fun h => absurd h hopNePur, fun _ h4 a0 a1 a2 hEq => by
                      rw [hch3] at hEq; injection hEq with _ htl; injection htl with h1 htl2
                      injection htl2 with h2 _; subst h1; subst h2; exact hite h4,
                    fun h => False.elim (h.elim (fun h => absurd (hopIte.symm.trans h) (by decide))
                      (fun h => absurd (hopIte.symm.trans h) (by decide)))⟩)
                (fun _ hJI => by
                  fguard_split _ hn4
                  · have ha0p1 : (BitVec.setWidth 64 nr.a0 + (1 : Val i64)).toNat =
                        nr.a0.toNat + 1 := cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
                    have ha0p2 : (BitVec.setWidth 64 nr.a0 + (2 : Val i64)).toNat =
                        nr.a0.toNat + 2 := cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
                    fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
                    refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1
                      (wIdx := t.2.1 / 4 + nr.a0.toNat + 1)
                      (by dsimp only; rw [ha0p1, Nat.add_assoc])
                      (pool3_rd_bound (by decide) ha03Le hlpB.2.2.2.1) hmBuf ?_
                    fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
                    refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1
                      (wIdx := t.2.1 / 4 + nr.a0.toNat + 2)
                      (by dsimp only; rw [ha0p2, Nat.add_assoc])
                      (pool3_rd_bound (by decide) ha03Le hlpB.2.2.2.1) hmBuf ?_
                    have hc1Mod : (BitVec.ofNat 32 c1).toNat = c1 := bv32_ofNat_u32_toNat' _ _
                    have hc2Mod : (BitVec.ofNat 32 c2).toNat = c2 := bv32_ofNat_u32_toNat' _ _
                    fsteps_straight
                    refine call_addr_at hAddr (isCertW != 0#32) hdag hc1Mod hc1B hm ?_
                    fsteps_straight
                    refine call_addr_at hAddr (isCertW != 0#32) hdag hc2Mod hc2B hm ?_
                    obtain ⟨Rc1, hmC1⟩ := focus_rawNodeRec hdag hc1B hm
                    obtain ⟨Rc2, hmC2⟩ := focus_rawNodeRec hdag hc2B hm
                    fsteps_straight
                    refine ld_sid (rawNodeRec in0 cert c1) hmC1 (ld_sid nr hmNode ?_)
                    fguard_ok herr0 => he1; have he1N := congrArg BitVec.toNat he1
                    fsteps_straight
                    refine ld_sid (rawNodeRec in0 cert c2) hmC2 (ld_sid nr hmNode ?_)
                    fguard_ok herr0 => he2; fsteps_straight
                    exact hJI (fun _ => ⟨he1N, congrArg BitVec.toNat he2⟩)
                  · fsteps_straight; exact hJI (fun h4 => absurd h4 hn4))
            · refine wp_join0_same (RawOpCoreArrGuardOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr)
                  (nr.op_ar &&& 0xFFFF#32) declSp nr.sort_id.toNat)
                (fun _ hg3 => by fsteps_straight; exact hJOut2 hg3) (fun _ hJOut3 => ?_)
              refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32) = 0x000D#32 ∨
                  (nr.op_ar &&& 0xFFFF#32) = 0x000E#32)
                (fun _ hopED => ?_) (fun _ hJED => ?_)
              rotate_left
              { fguard_split hD, hnD => exact hJED (Or.inl hD)
                fguard_split hE, hnE => exact hJED (Or.inr hE)
                fsteps_straight; apply hJOut3
                exact ⟨fun h => absurd h hopNePur, fun h => absurd h hopNeIte,
                  fun h => False.elim (h.elim hnD hnE)⟩ }
              rcases rawOpCoreOk_eq_dist_props hopED hokCore with ⟨hcntGe2, hconsProp⟩
              refine wp_join_same (ts := [i32]) (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
                (fun _ (cnt, ()) hcntEq => ?_) (fun _ hJCnt => ?_)
              rotate_left
              { fguard_split h3 hn3
                · fsteps_straight; refine ld_a1 nr hmNode ?_; fsteps_straight
                  exact hJCnt _ (rawOpCnt_of_shiftr16_eq3 h3)
                · fsteps_straight; exact hJCnt _ (rawOpCnt_of_shiftr16_ne3 hn3) }
              rcases rawOpFramed_child_k hopCtx hfr (k := 0)
                (Nat.lt_of_lt_of_le (by decide) hcntGe2) with ⟨har1, har3, h3Imp0, _, hc0B, hc0S⟩
              fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_); fsteps_straight
              refine call_child_at hChildAt hlpB.2.2.1 hlpB.1 har1 har3 (fun h3 => h3Imp0 h3)
                hmBuf ?_
              let c0W := rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0
              refine wp_join0_same ((rawNodeSpack in0 cert c0W.toNat >>> 32) = 4#64 →
                  ∀ k, 1 ≤ k → k < rawOpCnt nr →
                    (rawNodeRec in0 cert (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16)
                      nr.a0 nr.a1 k).toNat).sort_id.toNat =
                    (rawNodeRec in0 cert c0W.toNat).sort_id.toNat)
                (fun _ hallEq => by
                  fsteps_straight; apply hJOut3; dsimp only [RawOpCoreArrGuardOk]
                  refine ⟨fun h => absurd h hopNePur, fun h => absurd h hopNeIte,
                    fun _ c0 rest hcons h4 c hc => ?_⟩
                  rcases hconsProp c0 rest hcons with ⟨hc0Eq, hmemR⟩
                  rcases hmemR c hc with ⟨k, hk1, hkLt, hcEq⟩
                  rw [hc0Eq] at h4 ⊢; rw [hcEq]; exact hallEq h4 k hk1 hkLt)
                (fun _ hJLoop => ?_)
              fsteps_straight
              refine call_nodesp hNodeSp (isCertW != 0#32) hdag hc0B hc0S hm ?_
              fguard_split _ hn4
              · fsteps_straight
                refine call_addr_at hAddr (isCertW != 0#32) hdag rfl hc0B hm ?_
                obtain ⟨Rc0, hmC0⟩ := focus_rawNodeRec hdag hc0B hm
                let c0r := rawNodeRec in0 cert c0W.toNat
                fsteps_straight; refine ld_sid c0r hmC0 ?_; fsteps_straight
                refine wp_loop_inv_same (ts := [i32])
                  (fun (j, ()) => 1 ≤ j.toNat ∧ j.toNat ≤ cnt.toNat ∧
                    ∀ k, 1 ≤ k → k < j.toNat →
                      (rawNodeRec in0 cert (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16)
                        nr.a0 nr.a1 k).toNat).sort_id.toNat = c0r.sort_id.toNat)
                  (fun (j, ()) => cnt.toNat - j.toNat)
                  (fun _ hJ0 => by
                    fsteps_straight
                    exact hJ0 (1#32, ()) ⟨by decide,
                      hcntEq.symm ▸ Nat.le_trans (by decide : 1 ≤ 2) hcntGe2,
                      fun k hk1 hkLt => absurd hkLt (Nat.not_lt_of_ge hk1)⟩)
                  (fun _ (j, ()) ⟨hj1, hjLe, hpre⟩ ih => ?_)
                fguard_split hjLt hjGe
                · have hjLtC : j.toNat < rawOpCnt nr := hcntEq ▸ hjLt
                  rcases rawOpFramed_child_k hopCtx hfr hjLtC with ⟨_, _, h3ImpJ, _, hcjB, _⟩
                  fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_); fsteps_straight
                  refine call_child_at hChildAt hlpB.2.2.1 hlpB.1 har1 har3 h3ImpJ hmBuf ?_
                  let cjW := rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 j.toNat
                  fsteps_straight
                  refine call_addr_at hAddr (isCertW != 0#32) hdag rfl hcjB hm ?_
                  obtain ⟨Rcj, hmCj⟩ := focus_rawNodeRec hdag hcjB hm
                  fsteps_straight; refine ld_sid (rawNodeRec in0 cert cjW.toNat) hmCj ?_
                  fguard_ok herr0 => heq; have heqJ := congrArg BitVec.toNat heq
                  have hjNext : (j + 1#32).toNat = j.toNat + 1 := bv32_add1_toNat hjLt cnt.isLt
                  fsteps_straight
                  refine ih (j + 1#32, ())
                    (by
                      dsimp only; rw [hjNext]
                      exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
                    ⟨hjNext ▸ Nat.le_succ_of_le hj1, hjNext ▸ hjLt, fun k hk1 hkLt => ?_⟩
                  by_cases hkj : k = j.toNat
                  · exact hkj ▸ heqJ
                  · exact hpre k hk1 (nat_lt_of_lt_succ_ne (hjNext ▸ hkLt) hkj)
                · have hjEq : j.toNat = cnt.toNat := Nat.le_antisymm hjLe hjGe
                  fsteps_straight
                  exact hJLoop (fun _ k hk1 hkLt => hpre k hk1 (hjEq.symm ▸ hcntEq.symm ▸ hkLt))
              · fsteps_straight; exact hJLoop (fun h4 => absurd h4 hn4)
        · frecipe ext_dispatch_ladder hJC1 hgArr
          fguard_ok herr0 => hsubNe
          have hsub : modeAllowSubExt mode = true := bne_iff_ne.mpr hsubNe
          let retOk := fun hok => hQ 1#64 (Or.inr rfl) fun _ =>
            rawOneNodeOkMode_of_array hmodeNe0 hsub hfr hnotDtQ hgArr hok
          fguard_split hopSel hopNeSel
          · fguard_ok herr0 => har2
            rcases rawOpFramedAt_ar2_children hopCtx hfr har2 with ⟨hch2, ha0B, ha0S, ha1B, ha1S⟩
            fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
            refine call_addr_at hAddr (isCertW != 0#32) hdag rfl ha0B hm ?_
            fsteps_straight; refine ld_a1 nr hmNode ?_; fsteps_straight
            refine call_addr_at hAddr (isCertW != 0#32) hdag rfl ha1B hm ?_
            obtain ⟨Ra0, hmA0⟩ := focus_rawNodeRec hdag ha0B hm
            obtain ⟨Ra1, hmA1⟩ := focus_rawNodeRec hdag ha1B hm
            let arrNr := rawNodeRec in0 cert nr.a0.toNat
            let idxNr := rawNodeRec in0 cert nr.a1.toNat
            fsteps_straight; refine ld_sid arrNr hmA0 ?_
            obtain ⟨Rsort, hmSort0⟩ := rawDag_focus_sort hdag ha0S hm
            have hmAsr := sep_flip2 hmSort0
            frecipe ext_sort_addr hmPh (arrNr.sort_id.toNat)
            let asr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat arrNr.sort_id.toNat
            fsteps_straight; refine ld_skind asr hmAsr ?_; fguard_ok herr0 => hk4
            rcases rawNodeCtxUpToMode_sortRec_ok hmodeNe0 hctx ha0S hk4 with ⟨_, _, hasrAB, hasrBB⟩
            frecipe ext_arr_match_mid hmPh idxNr hmA1 ha1S asr hmAsr hasrAB hidxM
            frecipe ext_arr_match_ret_decl hmPh ld_sb asr hmAsr hasrBB retOk
              (fun hrm => Or.inl ⟨hopSel, nr.a0.toNat, nr.a1.toNat, hch2, hk4, hidxM, hrm⟩)
          · fguard_split hopSto hopNeSto
            · fguard_ok herr0 => har3
              fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha13
              rcases rawOpFramedAt_ar3_cnt3_children hopCtx hfr har3 ha13 with
                ⟨ha03Le, hch3, hc0B, hc0S, hc1B, hc1S, hc2B, hc2S⟩
              have ha0p1 : (BitVec.setWidth 64 nr.a0 + (1 : Val i64)).toNat = nr.a0.toNat + 1 :=
                cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
              have ha0p2 : (BitVec.setWidth 64 nr.a0 + (2 : Val i64)).toNat = nr.a0.toNat + 2 :=
                cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
              fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
              refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1 (wIdx := t.2.1 / 4 + nr.a0.toNat)
                (by dsimp only; rw [bv32_setWidth64_toNat])
                (pool3_rd_bound (k := 0) (by decide) ha03Le hlpB.2.2.2.1) hmBuf ?_
              fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
              refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1 (wIdx := t.2.1 / 4 + nr.a0.toNat + 1)
                (by dsimp only; rw [ha0p1, Nat.add_assoc])
                (pool3_rd_bound (by decide) ha03Le hlpB.2.2.2.1) hmBuf ?_
              fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
              refine call_rd32_at hRd32 hlpB.2.2.1 hlpB.1 (wIdx := t.2.1 / 4 + nr.a0.toNat + 2)
                (by dsimp only; rw [ha0p2, Nat.add_assoc])
                (pool3_rd_bound (by decide) ha03Le hlpB.2.2.2.1) hmBuf ?_
              let arrC := u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat)
              let idxC := u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 1)
              let valC := u32AtBytes t.1 (t.2.1 / 4 + nr.a0.toNat + 2)
              have hc0Mod : (BitVec.ofNat 32 arrC).toNat = arrC := bv32_ofNat_u32_toNat' _ _
              have hc1Mod : (BitVec.ofNat 32 idxC).toNat = idxC := bv32_ofNat_u32_toNat' _ _
              have hc2Mod : (BitVec.ofNat 32 valC).toNat = valC := bv32_ofNat_u32_toNat' _ _
              fsteps_straight; refine call_addr_at hAddr (isCertW != 0#32) hdag hc0Mod hc0B hm ?_
              fsteps_straight; refine call_addr_at hAddr (isCertW != 0#32) hdag hc1Mod hc1B hm ?_
              fsteps_straight; refine call_addr_at hAddr (isCertW != 0#32) hdag hc2Mod hc2B hm ?_
              obtain ⟨Ra0, hmA0⟩ := focus_rawNodeRec hdag hc0B hm
              obtain ⟨Ra1, hmA1⟩ := focus_rawNodeRec hdag hc1B hm
              obtain ⟨Ra2, hmA2⟩ := focus_rawNodeRec hdag hc2B hm
              let arrNr := rawNodeRec in0 cert arrC; let idxNr := rawNodeRec in0 cert idxC
              let valNr := rawNodeRec in0 cert valC
              fsteps_straight; refine ld_sid arrNr hmA0 (ld_sid nr hmNode ?_)
              fguard_ok herr0 => hselfEqBv
              have hselfEq : nr.sort_id.toNat = arrNr.sort_id.toNat :=
                congrArg BitVec.toNat hselfEqBv
              obtain ⟨Rsort, hmSort0⟩ := rawDag_focus_sort hdag hc0S hm
              have hmAsr := sep_flip2 hmSort0
              frecipe ext_sort_addr hmPh (arrNr.sort_id.toNat)
              let asr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat
                arrNr.sort_id.toNat
              fsteps_straight; refine ld_skind asr hmAsr ?_; fguard_ok herr0 => hk4
              rcases rawNodeCtxUpToMode_sortRec_ok hmodeNe0 hctx hc0S hk4 with
                ⟨_, _, hasrAB, hasrBB⟩
              frecipe ext_arr_match_mid hmPh idxNr hmA1 hc1S asr hmAsr hasrAB hidxM
              frecipe ext_arr_match_ret_val hmPh valNr hmA2 hc2S asr hmAsr hasrBB retOk
                (fun hvm => Or.inr (Or.inl ⟨hopSto, arrC, idxC, valC, hch3, hselfEq, hk4, hidxM,
                  hvm⟩))
            · fguard_split hopCst hopNeCst
              · fguard_ok herr0 => har1
                rcases rawOpFramedAt_ar1_child hopCtx hfr har1 with ⟨hch1, ha0B, ha0S⟩
                fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
                refine call_addr_at hAddr (isCertW != 0#32) hdag rfl ha0B hm ?_
                obtain ⟨Ra0, hmA0⟩ := focus_rawNodeRec hdag ha0B hm
                let valNr := rawNodeRec in0 cert nr.a0.toNat
                fsteps_straight; refine ld_sid nr hmNode ?_
                obtain ⟨Rsort, hmSort0⟩ := rawDag_focus_sort hdag hsortLt hm
                have hmSsr := sep_flip2 hmSort0
                frecipe ext_sort_addr hmPh (nr.sort_id.toNat)
                let ssr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat
                  nr.sort_id.toNat
                fsteps_straight; refine ld_skind ssr hmSsr ?_; fguard_ok herr0 => hk4
                rcases rawNodeCtxUpToMode_sortRec_ok hmodeNe0 hctx hsortLt hk4 with
                  ⟨_, _, _, hssrBB⟩
                frecipe ext_arr_match_ret_val hmPh valNr hmA0 ha0S ssr hmSsr hssrBB retOk
                  (fun hvm => Or.inr (Or.inr (Or.inl ⟨hopCst, nr.a0.toNat, hch1, hk4, hvm⟩)))
              · have hopDeq := arr_op_eq_94_of_ne hgArr hopNeSel hopNeSto hopNeCst
                fguard_ok herr0 => har2
                rcases rawOpFramedAt_ar2_children hopCtx hfr har2 with ⟨hch2, ha0B, ha0S, ha1B, _⟩
                fsteps_straight; refine ld_a0 nr hmNode ?_; fsteps_straight
                refine call_addr_at hAddr (isCertW != 0#32) hdag rfl ha0B hm ?_
                fsteps_straight; refine ld_a1 nr hmNode ?_; fsteps_straight
                refine call_addr_at hAddr (isCertW != 0#32) hdag rfl ha1B hm ?_
                obtain ⟨Ra0, hmA0⟩ := focus_rawNodeRec hdag ha0B hm
                obtain ⟨Ra1, hmA1⟩ := focus_rawNodeRec hdag ha1B hm
                let aNr := rawNodeRec in0 cert nr.a0.toNat
                let bNr := rawNodeRec in0 cert nr.a1.toNat
                fsteps_straight; refine ld_sid aNr hmA0 (ld_sid bNr hmA1 ?_)
                fguard_ok herr0 => habBv
                have habEq : aNr.sort_id.toNat = bNr.sort_id.toNat := congrArg BitVec.toNat habBv
                obtain ⟨Rsort, hmSort0⟩ := rawDag_focus_sort hdag ha0S hm
                have hmAsr := sep_flip2 hmSort0
                frecipe ext_sort_addr hmPh (aNr.sort_id.toNat)
                let asr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat aNr.sort_id.toNat
                fsteps_straight; refine ld_skind asr hmAsr ?_; fguard_ok herr0 => hk4
                rcases rawNodeCtxUpToMode_sortRec_ok hmodeNe0 hctx ha0S hk4 with ⟨_, _, hasrAB, _⟩
                frecipe ext_arr_match_ret_decl hmPh ld_sa asr hmAsr hasrAB retOk
                  (fun hrm => Or.inr (Or.inr (Or.inr ⟨hopDeq, nr.a0.toNat, nr.a1.toNat, hch2,
                    habEq, hk4, hrm⟩)))

/-! ## 4. `cpc_check_node_table_mode` WP Proof -/

public theorem cpc_check_node_table_mode_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_node_mode" cpcCheckOneNodeModeSpec) :
    ∀ xs m Q X, cpcCheckNodeTableModeSpec xs m Q X →
      Func.wp Γ cpc_check_node_table_mode_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, count, mode, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hmodeNe0, hdagm, hSortsP, hSymsP, hBranch, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1
  have hmPh := bytes_focus_probHdr hdag.1.1 (buf_len_le64 hdag.2.1) (cpcBufs_in0 hm)
  let wantBase := if (isCertW != 0#32) then (probHdrAt in0).toWire.nNodes.toNat else 0
  have htotBound : wantBase + count.toNat < 4294967295 := by
    cases hisC : (isCertW != 0#32)
    · rw [hisC] at hBranch
      simp only [wantBase, hisC, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hBranch ⊢
      exact hBranch ▸ hdag.1.2.2.2.2.2.1
    · rw [hisC] at hBranch hdag
      have hcB := hdag.2.2; simp only [↓reduceIte] at hBranch hcB
      simp only [wantBase, hisC, ↓reduceIte]; exact hBranch.1 ▸ hcB.2.2.2.2
  dsimp only [Func.wp, cpc_check_node_table_mode_body]
  fsteps_straight
  refine wp_join_same (ts := [i32]) (fun (baseId, ()) => baseId.toNat = wantBase)
    (fun _ (baseId, ()) hbaseEq => ?_) (fun _ hJB => ?_)
  · clear hmPh; fsteps_straight
    refine wp_loop_inv_same (ts := [i32])
      (fun (k, ()) => k.toNat ≤ count.toNat ∧
        RawNodePrefixOkMode mode (isCertW != 0#32) in0 cert k.toNat)
      (fun (k, ()) => count.toNat - k.toNat)
      (fun _ hJ0 => by
        fsteps_straight; apply hJ0
        exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
      (fun _ (k, ()) ⟨hkLe, hpref⟩ ih => ?_)
    fguard_split hkLt hkGe
    · have hsumNat : (baseId + k).toNat = wantBase + k.toNat := by
        rw [BitVec.toNat_add, hbaseEq,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans (Nat.add_lt_add_left hkLt wantBase)
            htotBound) (by decide))]
      have hctxK : RawNodeCtxUpToMode mode (isCertW != 0#32) in0Ptr in0 certPtr cert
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
          rw [hsumNat]; exact ⟨hBranch ▸ hkLt, hpref⟩
        · rw [hisC] at hBranch hpref
          simp only [wantBase, hisC, ↓reduceIte] at hBranch hsumNat ⊢
          rcases hBranch with ⟨hcntEq, hNodesP, hSortsC, hSymsC⟩; rw [hsumNat]
          refine ⟨Nat.le_add_right _ _, hcntEq ▸ Nat.add_lt_add_left hkLt _,
            hNodesP, hSortsC, hSymsC, ?_⟩
          rwa [Nat.add_sub_cancel_left]
      apply wp_call_of_spec; apply hOne
      refine ⟨in0, cert, R, hctxK, hm, fun r hr01 hr1 => ?_⟩
      fguard_ok herr0 => hrNe
      have hk1 : (k + 1#32).toNat = k.toNat + 1 := bv32_add1_toNat hkLt count.isLt
      have honeOk : RawOneNodeOkMode mode (isCertW != 0#32) in0 cert (wantBase + k.toNat) :=
        hsumNat ▸ hr1 (hr01.resolve_left hrNe)
      fsteps_straight
      refine ih (k + 1#32, ())
        (by dsimp only; rw [hk1]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
        ⟨hk1 ▸ hkLt, fun i hi => ?_⟩
      by_cases hik : i = k.toNat
      · exact hik ▸ honeOk
      · exact hpref i (nat_lt_of_lt_succ_ne (hk1 ▸ hi) hik)
    · have hkEq : k.toNat = count.toNat := Nat.le_antisymm hkLe hkGe
      fsteps_straight; exact hQ 1#64 (Or.inr rfl) (fun _ => hkEq ▸ hpref)
  · fguard_split hw0 hwn0
    · fsteps_straight
      exact hJB (0#32, ()) (by
        simp only [wantBase, hw0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl)
    · fsteps_straight; refine ld_pnn hmPh ?_; fsteps_straight
      exact hJB _ (by simp only [wantBase, bne_iff_ne.mpr hwn0, ↓reduceIte]; rfl)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
