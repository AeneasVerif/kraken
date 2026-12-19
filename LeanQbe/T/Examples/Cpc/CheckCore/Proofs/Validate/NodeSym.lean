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
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# Symbol-Node & Child-Sort Loop WP Proofs (`Cpc.Proofs.Validate.NodeSym`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps) WP soundness for:
- `cpc_check_sym_app_args`
- `cpc_check_node_sym`
- `cpc_all_children_spack`
- `cpc_sum_bv_children`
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

/-! ## 1. Packed Sort Decomposition & Validated BitVec-Width Helpers -/

private theorem len_le_pow64 {p : BitVec 64} {n : Nat} (h : p.toNat + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)

private theorem mul4_elem_le {off j cnt len : Nat} (hj : j < cnt) (hl : 4 * (off + cnt) ≤ len) :
    4 * (off + j) + 4 ≤ len := by
  rw [← Nat.mul_add_one, Nat.add_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hj off)) hl

private theorem bv32_inc_toNat_of_lt {j cnt : BitVec 32} (hj : j.toNat < cnt.toNat) :
    (j + (1 : Val i32)).toNat = j.toNat + 1 := by
  change (j + 1#32).toNat = j.toNat + 1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj cnt.isLt)]

private theorem sub_succ_lt {j cnt : Nat} (hj : j < cnt) : cnt - (j + 1) < cnt - j := by
  rw [Nat.sub_add_eq]
  exact Nat.sub_lt (Nat.sub_pos_of_lt hj) (by decide)

private theorem lt_of_lt_succ_ne {k j : Nat} (hk : k < j + 1) (hne : k ≠ j) : k < j :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hne

private theorem eq_of_le_of_not_lt {j cnt : Nat} (hle : j ≤ cnt) (hnot : ¬ j < cnt) : j = cnt :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnot)

private theorem bv32_sum_le_of_not_lt {a0 a1 n : BitVec 32}
    (h : ¬ n.toNat % 2 ^ 64 < (a0.toNat + a1.toNat) % 2 ^ 64) :
    a0.toNat + a1.toNat ≤ n.toNat := by
  have h1 : n.toNat < 2 ^ 64 := Nat.lt_trans n.isLt (by decide)
  have h2 : a0.toNat + a1.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add a0.isLt a1.isLt) (by decide)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  exact Nat.le_of_not_lt h

private theorem bv32_sub1_lt_none {a : BitVec 32} (ha : 2 ≤ a.toNat) : a.toNat - 1 < 4294967295 :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) ha) (by decide))
    (Nat.le_of_lt_succ a.isLt)

private theorem mul4_pool_sub1_le {pOff a0 a1 nPool len : Nat} (ha1 : 2 ≤ a1)
    (hsum : a0 + a1 ≤ nPool) (hl : 4 * (pOff + nPool) ≤ len) :
    4 * (pOff + (a0 + 1) + (a1 - 1)) ≤ len := by
  have heq : pOff + (a0 + 1) + (a1 - 1) = pOff + (a0 + a1) := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 (a1 - 1),
      Nat.sub_add_cancel (Nat.le_trans (by decide) ha1)]
  rw [heq]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hsum pOff)) hl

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

private theorem loadVal_i32_at0 {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 32} (hlen : 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (heq : bs.take 4 = Int.toBytes 4 v.toInt) (hm : (bytes a bs ⋆ R) m) :
    loadVal m i32 a = some v := by
  rw [bytes_prefix a bs 4 hlen hfit, heq, sep_assoc] at hm
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm (by decide)

private theorem ld_node_a0 {isCert : Bool} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hnid : nid < rawNodeBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    loadVal m i32 (rawNodeAddr in0Ptr certPtr in0 cert nid) =
      some (rawNodeRec in0 cert nid).a0 := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid hm
  exact loadVal_i32_at0 (by rw [CpcNodeRec.toBytes_length]; decide)
    (by rw [CpcNodeRec.toBytes_length]; decide) (CpcNodeRec.slice_a0 _) hmN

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

private theorem ld_sym {isCert : Bool} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {selfId symId : Nat} {R : Mem 64 → Prop} {m : Mem 64} (off : Nat) {v : BitVec 32}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId)
    (hsym : symId < rawSymBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) (hoff : off + 4 ≤ 16)
    (hs : ((rawSymRec in0 cert symId).toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) :
    loadVal m i32 (rawSymAddr in0Ptr certPtr in0 cert symId + BitVec.ofNat 64 off) = some v := by
  obtain ⟨_, hmS⟩ := (rawNodeCtxUpTo_sym_ok hctx hsym).2.2.2.2.2.2.2 hm
  rw [sep_comm (bytes in0Ptr _), sep_assoc] at hmS
  exact loadVal_i32_at off (by rw [CpcSymRec.toBytes_length]; exact hoff)
    (by rw [CpcSymRec.toBytes_length]; decide) hs hmS

public theorem bv64_pack_hi32 (hi lo : BitVec 32) :
    ((BitVec.setWidth 64 hi <<< 32) ||| BitVec.setWidth 64 lo) >>> 32 =
      BitVec.setWidth 64 hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · have h64 : 32 + i < 64 := Nat.add_lt_add_left h 32
    have hnot : ¬ 32 + i < 32 := Nat.not_lt.mpr (Nat.le_add_right 32 i)
    simp only [h64, hnot, Nat.add_sub_cancel_left,
      BitVec.getLsbD_of_ge lo _ (Nat.le_add_right 32 i),
      decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.or_false]
  · have hnot64 : ¬ 32 + i < 64 := Nat.not_lt.mpr (Nat.add_le_add_left (Nat.le_of_not_lt h) 32)
    have hnot32 : ¬ 32 + i < 32 := Nat.not_lt.mpr (Nat.le_add_right 32 i)
    simp only [hnot64, hnot32, BitVec.getLsbD_of_ge hi i (Nat.le_of_not_lt h),
      decide_false, Bool.false_and, Bool.and_false, Bool.or_false]

public theorem bv64_pack_lo32 (hi lo : BitVec 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 hi <<< 32) ||| BitVec.setWidth 64 lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hiLt, Nat.lt_trans hiLt (by decide : 32 < 64), decide_true, Bool.not_true,
    Bool.and_false, Bool.false_and, Bool.false_or, Bool.true_and]

public theorem rawNodeCtxUpTo_bv_width_pos {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId sid : Nat}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId)
    (hsid : sid < rawSortBound isCert in0 cert)
    (hbv : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat sid >>> 32) = 3#64) :
    1 ≤ (BitVec.setWidth 32
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat sid)).toNat := by
  have hdag := hctx.1; have hSortsP := hctx.2.1; have hb := hctx.2.2.2
  have hpb := probLayout_bounds hdag.1
  dsimp only at hpb
  have hsrOk : RawOneSortOk (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid)
      sid := by
    by_cases hlt : sid < (probHdrAt in0).toWire.nSorts.toNat
    · have h1 := hSortsP sid hlt
      rw [hpb.1, Nat.zero_add] at h1
      simp only [rawSortRec, hlt, ↓reduceIte]
      exact h1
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
      have hge := Nat.le_of_not_lt hlt
      have h1 := hb.2.2.2.1 (sid - (probHdrAt in0).toWire.nSorts.toNat)
        (Nat.sub_lt_left_of_lt_add hge hsid)
      rw [hcb.1, Nat.add_sub_of_le hge] at h1
      simp only [rawSortRec, hlt, ↓reduceIte]
      exact h1
  unfold rawSortPack at hbv ⊢
  dsimp only at hbv ⊢
  rw [bv64_pack_hi32] at hbv
  rw [bv64_pack_lo32]
  have hkind3 : (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).kind = 3#32 := by
    have h1 := congrArg BitVec.toNat hbv
    rw [bv32_setWidth64_toNat] at h1
    exact BitVec.eq_of_toNat_eq h1
  rcases hsrOk.2.2 with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, hw1, _⟩ | hk
  · rw [hkind3] at hk; exact absurd hk (by decide)
  · rw [hkind3] at hk; exact absurd hk (by decide)
  · exact hw1
  · rw [hkind3] at hk; exact absurd hk (by decide)

/-! ## 2. `cpc_check_sym_app_args_wp` -/

public theorem cpc_check_sym_app_args_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec) :
    ∀ xs m Q X, cpcCheckSymAppArgsSpec xs m Q X →
      Func.wp Γ cpc_check_sym_app_args_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nodeArgsAddr, symArgsAddr, argCnt, ⟨⟩⟩ m Q X
    ⟨isCert, symIsCert, in0, cert, nodeWordOff, symWordOff, R,
      hdag, hsymImp, hna, hsa, hcnt, hlenN, hlenS, hbnds, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hnFit : (if isCert then certPtr else in0Ptr).toNat +
      (if isCert then cert else in0).length < 2 ^ 64 ∧
      ∃ Rn, (bytes (if isCert then certPtr else in0Ptr) (if isCert then cert else in0) ⋆ Rn) m := by
    cases isCert with
    | false => exact ⟨hdag.2.1, _, cpcBufs_in0 hm⟩
    | true =>
      have hcB := hdag.2.2; simp only [↓reduceIte] at hcB
      exact ⟨hcB.2.1, _, cpcBufs_cert rfl hm⟩
  have hsFit : (if symIsCert then certPtr else in0Ptr).toNat +
      (if symIsCert then cert else in0).length < 2 ^ 64 ∧
      ∃ Rs, (bytes (if symIsCert then certPtr else in0Ptr)
        (if symIsCert then cert else in0) ⋆ Rs) m := by
    cases hsc : symIsCert with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hdag.2.1, _, cpcBufs_in0 hm⟩
    | true =>
      have hic := hsymImp hsc
      subst hic
      simp only [↓reduceIte]
      have hcB := hdag.2.2; simp only [↓reduceIte] at hcB
      exact ⟨hcB.2.1, _, cpcBufs_cert rfl hm⟩
  dsimp only [Func.wp, cpc_check_sym_app_args_body]
  c0_hfast_nogrp_nobound
  refine wp_loop_inv_same (ts := [i32])
    (fun p =>
      p.1.toNat ≤ argCnt.toNat ∧
      ∀ k < p.1.toNat,
        rawNodeSpack in0 cert (u32AtBytes (if isCert then cert else in0) (nodeWordOff + k)) =
          rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
            (u32AtBytes (if symIsCert then cert else in0) (symWordOff + k)))
    (fun p => argCnt.toNat - p.1.toNat)
    (fun _j0 _hJ => ?_) (fun _jL p hp _ih => ?_)
  · c0_hfast_nogrp_nobound
    apply _hJ
    exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · rcases p with ⟨j, ⟨⟩⟩
    have hj_le := hp.1; have hok := hp.2
    c0_hfast_nogrp_nobound
    · have hj_lt : j.toNat < argCnt.toNat := by assumption
      rcases hnFit with ⟨hnFit1, Rn, hmN⟩
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨if isCert then certPtr else in0Ptr, if isCert then cert else in0,
        nodeWordOff, Rn, hna, hnFit1, ?_, hmN, ?_⟩
      · rw [bv32_setWidth64_toNat]; exact mul4_elem_le hj_lt hlenN
      · rw [bv32_setWidth64_toNat]
        clear hmN Rn; fsteps_straight
        rcases hsFit with ⟨hsFit1, Rs, hmS⟩
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
        refine ⟨if symIsCert then certPtr else in0Ptr, if symIsCert then cert else in0,
          symWordOff, Rs, hsa, hsFit1, ?_, hmS, ?_⟩
        · rw [bv32_setWidth64_toNat]; exact mul4_elem_le hj_lt hlenS
        · rw [bv32_setWidth64_toNat]
          clear hmS Rs
          rcases hbnds j.toNat hj_lt with ⟨hcidB, hcidS, hdomS⟩
          have hcidM :
              (BitVec.ofNat 32 (u32AtBytes (if isCert then cert else in0)
                (nodeWordOff + j.toNat))).toNat =
              u32AtBytes (if isCert then cert else in0) (nodeWordOff + j.toNat) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
          have hdomM :
              (BitVec.ofNat 32 (u32AtBytes (if symIsCert then cert else in0)
                (symWordOff + j.toNat))).toNat =
              u32AtBytes (if symIsCert then cert else in0) (symWordOff + j.toNat) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
          fsteps_straight
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
          refine ⟨isCert, in0, cert, R, hdag, hcidM.symm ▸ hcidB, hcidM.symm ▸ hcidS, hm, ?_⟩
          rw [hcidM]
          c0_hfast_nogrp_nobound
          apply wp_load_i32 (ld_prob 8 hdag hm (by decide) (CpcProbHdr.slice_n_sorts _))
          fsteps_straight
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPk
          refine ⟨isCert, in0, cert, R, hdag, rfl, hdomM.symm ▸ hdomS, hm, ?_⟩
          rw [hdomM]
          c0_hfast_nogrp_nobound
          · exact herr0
          · have hs1 := bv32_inc_toNat_of_lt hj_lt
            apply _ih <;> dsimp only
            · rw [hs1]; exact sub_succ_lt hj_lt
            · rw [hs1]
              refine ⟨hj_lt, fun k hk => ?_⟩
              by_cases hkj : k = j.toNat
              · subst hkj; assumption
              · exact hok k (lt_of_lt_succ_ne hk hkj)
    · exact hQ 1#64 (Or.inr rfl) (fun _ => eq_of_le_of_not_lt hj_le (by assumption) ▸ hok)

/-! ## 3. `cpc_check_node_sym_wp` -/

private theorem bv64_hdr_off2_eq (a b : BitVec 32) :
    (64 : Val i64) + ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Nat)) =
      BitVec.ofNat 64 (64 + 16 * (a.toNat + b.toNat)) := by
  have h := bv64_hdr_off3_eq a b 0#32
  rw [← show ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Val i64)) =
      ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Nat)) from BitVec.shiftLeft_eq']
  simpa [show (0#32 : BitVec 32).toNat = 0 from rfl] using h

public theorem rawLocalPoolLit_bounds_proj {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) :
    let t := rawLocalPoolLit isCert in0 cert
    let bufPtr := if isCert then certPtr else in0Ptr
    bufPtr.toNat + t.1.length < 2 ^ 64 ∧
    t.2.1 % 4 = 0 ∧
    rawLocalPoolBase isCert in0Ptr certPtr in0 cert = bufPtr + BitVec.ofNat 64 (4 * (t.2.1 / 4)) ∧
    4 * (t.2.1 / 4 + t.2.2.1) ≤ t.1.length ∧
    t.2.2.2.1 = Wire.align8 (t.2.1 + 4 * t.2.2.1) ∧
    t.2.2.2.1 + 8 * t.2.2.2.2 ≤ t.1.length ∧
    (∀ {R : Mem 64 → Prop} {m : Mem 64},
      (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m →
      ∃ R_buf : Mem 64 → Prop, (bytes bufPtr t.1 ⋆ R_buf) m) := by
  have h := rawLocalPoolLit_bounds hdag
  cases isCert <;> exact h

private theorem sym_app_ptrs_eq {isCert symIsC : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {a0 argOff : BitVec 32} {sOff : Nat}
    (hpb1 : rawLocalPoolBase isCert in0Ptr certPtr in0 cert =
      (if isCert then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4)))
    (hpb2 : rawLocalPoolBase symIsC in0Ptr certPtr in0 cert =
      (if symIsC then certPtr else in0Ptr) + BitVec.ofNat 64 (4 * (sOff / 4))) :
    (rawLocalPoolBase isCert in0Ptr certPtr in0 cert + ((BitVec.setWidth 64 a0 + 1#64) <<< 2) =
      (if isCert then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + a0.toNat + 1))) ∧
    (rawLocalPoolBase symIsC in0Ptr certPtr in0 cert + (BitVec.setWidth 64 argOff <<< 2) =
      (if symIsC then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * (sOff / 4 + argOff.toNat))) := by
  refine ⟨?_, ?_⟩
  · have hsh : (BitVec.setWidth 64 a0 + 1#64) <<< (2 : Nat) =
        (BitVec.setWidth 64 a0 + 1#64) <<< 2#64 := rfl
    rw [hpb1, hsh]
    have ha1Lt : a0.toNat + 1 < 2 ^ 32 + 1 := Nat.add_lt_add_right a0.isLt 1
    have h1 : (BitVec.setWidth 64 a0 + 1#64).toNat = a0.toNat + 1 := by
      rw [bv64_add_toNat (by
        rw [bv32_setWidth64_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact Nat.lt_trans ha1Lt (by decide)), bv32_setWidth64_toNat]
      rfl
    have h4 : 4 * (BitVec.setWidth 64 a0 + 1#64).toNat < 2 ^ 64 := by
      rw [h1]; exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left ha1Lt (by decide)) (by decide)
    rw [bv64_shl2_eq h4, h1, ptr_add_ofNat_assoc, ← Nat.mul_add, Nat.add_assoc]
  · have hsh : BitVec.setWidth 64 argOff <<< (2 : Nat) = BitVec.setWidth 64 argOff <<< 2#64 := rfl
    rw [hpb2, hsh, bv32_sw64_shl2_eq, ptr_add_ofNat_assoc, ← Nat.mul_add]

public theorem cpc_check_node_sym_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hAppArgs : Γ.Has "cpc_check_sym_app_args" cpcCheckSymAppArgsSpec) :
    ∀ xs m Q X, cpcCheckNodeSymSpec xs m Q X →
      Func.wp Γ cpc_check_node_sym_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, ⟨⟩⟩ m Q X ⟨in0, cert, R, hctx, hsortLt, _, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hselfLt := rawNodeCtxUpTo_self_lt hctx
  have hdag := hctx.1
  dsimp only [Func.wp, cpc_check_node_sym_body]
  c0_hfast_nogrp_nobound
  c0_hcall hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hm, ?_⟩
  generalize hnr : rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat = nr
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (hnr ▸ ld_node 8 hdag hselfLt hm (by decide) (CpcNodeRec.slice_op_ar _))
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (hnr ▸ ld_node 8 hdag hselfLt hm (by decide) (CpcNodeRec.slice_op_ar _))
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (ld_prob 8 hdag hm (by decide) (CpcProbHdr.slice_n_sorts _))
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (hnr ▸ ld_node 12 hdag hselfLt hm (by decide) (CpcNodeRec.slice_sort_id _))
  fsteps_straight
  c0_hcall hSortPk
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl, hsortLt, hm, ?_⟩
  generalize hdecl : rawSortPack in0 cert (probHdrAt in0).n_sorts.toNat
    (rawNodeRec in0 cert selfId.toNat).sort_id.toNat = declSp
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (ld_prob 12 hdag hm (by decide) (CpcProbHdr.slice_n_syms _))
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (ld_prob 20 hdag hm (by decide) (CpcProbHdr.slice_n_pool _))
  c0_hfast_nogrp_nobound
  refine wp_join_same (ts := [i32, i32])
    (fun p =>
      p.1.toNat = rawSymBound (isCertW != 0#32) in0 cert ∧
      p.2.1.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1)
    (fun _jB p hp => ?_)
    (fun _jB _hJB => ?_)
  · rcases p with ⟨symB, locNP, ⟨⟩⟩
    have hsymB := hp.1; have hlocNP := hp.2
    c0_hfast_nogrp_nobound
    · exact herr0
    · have har5 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 5#32 := by assumption
      have hop0 : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0#32 := by assumption
      apply wp_load_i32 (hnr ▸ ld_node 4 hdag hselfLt hm (by decide) (CpcNodeRec.slice_a1 _))
      c0_hfast_nogrp_nobound
      · exact herr0
      · have ha1_0 : (rawNodeRec in0 cert selfId.toNat).a1 = 0#32 := by assumption
        apply wp_load_i32 (hnr ▸ ld_node_a0 hdag hselfLt hm)
        c0_hfast_nogrp_nobound
        · exact herr0
        · have ha0Sym : (rawNodeRec in0 cert selfId.toNat).a0.toNat <
              rawSymBound (isCertW != 0#32) in0 cert := by
            rw [← hsymB]; exact Nat.lt_of_not_le (by assumption)
          have hsymProps := rawNodeCtxUpTo_sym_ok hctx ha0Sym
          dsimp only at hsymProps
          refine wp_join_same (ts := [i64])
            (fun p =>
              p.1 = rawSymAddr in0Ptr certPtr in0 cert (rawNodeRec in0 cert selfId.toNat).a0.toNat)
            (fun _jS p hsaEq => ?_)
            (fun _jS _hJS => ?_)
          · rcases p with ⟨symAddr, ⟨⟩⟩
            dsimp only at hsaEq
            c0_hfast_nogrp_nobound
            apply wp_load_i32
              (hsaEq.symm ▸ ld_sym 4 hctx ha0Sym hm (by decide) (CpcSymRec.slice_kind_arity _))
            c0_hfast_nobound
            · exact herr0
            · have har0 : ((rawSymRec in0 cert
                  (rawNodeRec in0 cert selfId.toNat).a0.toNat).kind_arity >>> 8) = 0#32 := by
                assumption
              apply wp_load_i32 (ld_prob 8 hdag hm (by decide) (CpcProbHdr.slice_n_sorts _))
              c0_hfast_nogrp_nobound
              apply wp_load_i32
                (hsaEq.symm ▸ ld_sym 8 hctx ha0Sym hm (by decide) (CpcSymRec.slice_ret_sort _))
              fsteps_straight
              c0_hcall hSortPk
              refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl, hsymProps.2.2.2.2.1, hm, ?_⟩
              c0_hfast_nobound
              · have hretSp :
                    rawSortPack in0 cert (probHdrAt in0).n_sorts.toNat
                      (rawSymRec in0 cert
                        (rawNodeRec in0 cert selfId.toNat).a0.toNat).ret_sort.toNat =
                    rawSortPack in0 cert (probHdrAt in0).n_sorts.toNat
                      (rawNodeRec in0 cert selfId.toNat).sort_id.toNat := by
                  rw [hdecl]; assumption
                exact hQ 1#64 (Or.inr rfl) fun _ =>
                  Or.inl ⟨har5, hop0, ha1_0, ha0Sym, har0, hretSp⟩
              · exact herr0
          · apply wp_load_i32 (hnr ▸ ld_node_a0 hdag hselfLt hm)
            c0_hfast_nogrp_nobound
            apply wp_load_i32 (ld_prob 12 hdag hm (by decide) (CpcProbHdr.slice_n_syms _))
            c0_hfast_nogrp_nobound
            · have ha0P : (rawNodeRec in0 cert selfId.toNat).a0.toNat <
                  (probHdrAt in0).toWire.nSyms.toNat := by assumption
              apply wp_load_i32 (ld_prob 8 hdag hm (by decide) (CpcProbHdr.slice_n_sorts _))
              c0_hfast_nogrp_nobound
              apply wp_load_i32 (hnr ▸ ld_node_a0 hdag hselfLt hm)
              c0_hfast_nogrp_nobound
              apply _hJS
              simp only [rawSymAddr, ha0P, ↓reduceIte]
              rw [BitVec.add_assoc, bv64_hdr_off2_eq]; rfl
            · have ha0NotP : ¬ (rawNodeRec in0 cert selfId.toNat).a0.toNat <
                  (probHdrAt in0).toWire.nSyms.toNat := by assumption
              have hisC : (isCertW != 0#32) = true :=
                hsymProps.1 (decide_eq_true (Nat.le_of_not_lt ha0NotP))
              apply wp_load_i32 (ld_cert 8 hdag hisC hm (by decide) (CpcCertHdr.slice_n_sorts_x _))
              c0_hfast_nogrp_nobound
              apply wp_load_i32 (hnr ▸ ld_node_a0 hdag hselfLt hm)
              c0_hfast_nogrp_nobound
              apply wp_load_i32 (ld_prob 12 hdag hm (by decide) (CpcProbHdr.slice_n_syms _))
              c0_hfast_nogrp_nobound
              apply _hJS
              have hsub : ((rawNodeRec in0 cert selfId.toNat).a0 - (probHdrAt in0).n_syms).toNat =
                  (rawNodeRec in0 cert selfId.toNat).a0.toNat -
                    (probHdrAt in0).toWire.nSyms.toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_lt ha0NotP))
              simp only [rawSymAddr, ha0NotP, ↓reduceIte]
              rw [BitVec.add_assoc, bv64_hdr_off2_eq, hsub]; rfl
    · have har5 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) ≠ 5#32 := by assumption
      c0_hcall hPoolBase
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne, hm, ?_⟩
      generalize hnpb : rawLocalPoolBase (isCertW != 0#32) in0Ptr certPtr in0 cert = nodePB
      c0_hfast_nogrp_nobound
      · exact herr0
      · have hop1 : ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 1#32 := by assumption
        apply wp_load_i32 (hnr ▸ ld_node 4 hdag hselfLt hm (by decide) (CpcNodeRec.slice_a1 _))
        c0_hfast_nogrp_nobound
        · exact herr0
        · have ha1Ge2 : 2 ≤ (rawNodeRec in0 cert selfId.toNat).a1.toNat :=
            Nat.le_of_not_lt (by assumption)
          apply wp_load_i32 (hnr ▸ ld_node_a0 hdag hselfLt hm)
          c0_hfast_nogrp_nobound
          apply wp_load_i32 (hnr ▸ ld_node 4 hdag hselfLt hm (by decide) (CpcNodeRec.slice_a1 _))
          c0_hfast_nogrp_nobound
          · exact herr0
          · have ha01Le : (rawNodeRec in0 cert selfId.toNat).a0.toNat +
                (rawNodeRec in0 cert selfId.toNat).a1.toNat ≤
                (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
              rw [← hlocNP]; exact bv32_sum_le_of_not_lt (by assumption)
            apply wp_load_i32 (hnr ▸ ld_node_a0 hdag hselfLt hm)
            fsteps_straight
            have hlpB := rawLocalPoolLit_bounds_proj hdag
            dsimp only at hlpB
            obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
            c0_hcall hRd32
            refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
              (rawLocalPoolLit (isCertW != 0#32) in0 cert).1,
              (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4, Rbuf,
              hnpb ▸ hlpB.2.2.1, hlpB.1, ?_, hmBuf, ?_⟩
            · rw [bv32_setWidth64_toNat]
              have ha0Lt : (rawNodeRec in0 cert selfId.toNat).a0.toNat <
                  (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 :=
                Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
                  (Nat.lt_of_lt_of_le (by decide) ha1Ge2)) ha01Le
              exact mul4_elem_le ha0Lt hlpB.2.2.2.1
            · rw [bv32_setWidth64_toNat]
              clear hmBuf Rbuf
              let symId := u32AtBytes (rawLocalPoolLit (isCertW != 0#32) in0 cert).1
                ((rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4 +
                  (rawNodeRec in0 cert selfId.toNat).a0.toNat)
              have hsymMod : (BitVec.ofNat 32 symId).toNat = symId := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
              generalize hsymW : BitVec.ofNat 32 symId = symW
              c0_hfast_nogrp_nobound
              · exact herr0
              · have hsymLt : symId < rawSymBound (isCertW != 0#32) in0 cert := by
                  rw [← hsymB, ← hsymMod, hsymW]; exact Nat.lt_of_not_le (by assumption)
                have hsymProps := rawNodeCtxUpTo_sym_ok hctx hsymLt
                dsimp only at hsymProps
                let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
                refine wp_join_same (ts := [i64, i64])
                  (fun p =>
                    p.1 = rawSymAddr in0Ptr certPtr in0 cert symId ∧
                    p.2.1 = rawLocalPoolBase symIsC in0Ptr certPtr in0 cert)
                  (fun _jS p hp => ?_)
                  (fun _jS _hJS => ?_)
                · rcases p with ⟨symAddr, symPB, ⟨⟩⟩
                  dsimp only at hp
                  have hsaEq := hp.1; have hspbEq := hp.2
                  c0_hfast_nogrp_nobound
                  apply wp_load_i32
                    (hnr ▸ ld_node 4 hdag hselfLt hm (by decide) (CpcNodeRec.slice_a1 _))
                  c0_hfast_nogrp_nobound
                  apply wp_load_i32 (hsaEq.symm ▸ ld_sym 4 hctx hsymLt hm (by decide)
                    (CpcSymRec.slice_kind_arity _))
                  c0_hfast_nogrp_nobound
                  · exact herr0
                  · have hargCntMod :
                        ((rawNodeRec in0 cert selfId.toNat).a1 - (1 : Val i32)).toNat =
                        (rawNodeRec in0 cert selfId.toNat).a1.toNat - 1 :=
                      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide) ha1Ge2))
                    have harEqCnt : ((rawSymRec in0 cert symId).kind_arity >>> 8).toNat =
                        (rawNodeRec in0 cert selfId.toNat).a1.toNat - 1 := by
                      have h1 : ((rawSymRec in0 cert symId).kind_arity >>> 8) =
                        (rawNodeRec in0 cert selfId.toNat).a1 - (1 : Val i32) := by assumption
                      rw [h1, hargCntMod]
                    apply wp_load_i32 (ld_prob 8 hdag hm (by decide) (CpcProbHdr.slice_n_sorts _))
                    c0_hfast_nogrp_nobound
                    apply wp_load_i32 (hsaEq.symm ▸ ld_sym 8 hctx hsymLt hm (by decide)
                      (CpcSymRec.slice_ret_sort _))
                    fsteps_straight
                    c0_hcall hSortPk
                    refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl,
                      hsymProps.2.2.2.2.1, hm, ?_⟩
                    c0_hfast_nogrp_nobound
                    · exact herr0
                    · have hretSp :
                          rawSortPack in0 cert (probHdrAt in0).n_sorts.toNat
                            (rawSymRec in0 cert symId).ret_sort.toNat =
                          rawSortPack in0 cert (probHdrAt in0).n_sorts.toNat
                            (rawNodeRec in0 cert selfId.toNat).sort_id.toNat := by
                        rw [hdecl]; assumption
                      apply wp_load_i32 (hnr ▸ ld_node_a0 hdag hselfLt hm)
                      fsteps_straight
                      have ha0p1 : ((rawNodeRec in0 cert selfId.toNat).a0 + (1 : Val i32)).toNat =
                          (rawNodeRec in0 cert selfId.toNat).a0.toNat + 1 := by
                        change (_ + 1#32).toNat = _
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
                            (Nat.le_trans (Nat.add_le_add_left
                              (Nat.le_trans (by decide) ha1Ge2) _) ha01Le)
                            (hlocNP ▸ locNP.isLt))]
                      obtain ⟨Rbuf2, hmBuf2⟩ := hlpB.2.2.2.2.2.2 hm
                      c0_hcall hPoolLt
                      refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                        (rawLocalPoolLit (isCertW != 0#32) in0 cert).1,
                        (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4,
                        Rbuf2, hnpb ▸ hlpB.2.2.1, hlpB.1,
                        by rw [hargCntMod]; exact Nat.le_of_lt (bv32_sub1_lt_none ha1Ge2),
                        by rw [ha0p1, hargCntMod]
                           exact mul4_pool_sub1_le ha1Ge2 ha01Le hlpB.2.2.2.1,
                        hmBuf2, fun rp hrp01 hrp1 => ?_⟩
                      clear hmBuf2 Rbuf2
                      c0_hfast_nogrp_nobound
                      · exact herr0
                      · have hpltOk :
                            RawPoolLt (rawLocalPoolLit (isCertW != 0#32) in0 cert).1
                              ((rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4 +
                                (rawNodeRec in0 cert selfId.toNat).a0.toNat + 1)
                              ((rawNodeRec in0 cert selfId.toNat).a1.toNat - 1) selfId.toNat := by
                          have hp := hrp1 (hrp01.resolve_left (by assumption))
                          rwa [ha0p1, hargCntMod] at hp
                        apply wp_load_i32 (hnr ▸ ld_node_a0 hdag hselfLt hm)
                        c0_hfast_nogrp_nobound
                        apply wp_load_i32 (hsaEq.symm ▸ ld_sym 12 hctx hsymLt hm (by decide)
                          (CpcSymRec.slice_arg_pool_off _))
                        fsteps_straight
                        have hbufEq : (if (isCertW != 0#32) then cert else in0) =
                            (rawLocalPoolLit (isCertW != 0#32) in0 cert).1 := by
                          cases (isCertW != 0#32) <;> rfl
                        c0_hcall hAppArgs
                        rcases sym_app_ptrs_eq
                            (a0 := (rawNodeRec in0 cert selfId.toNat).a0)
                            (argOff := (rawSymRec in0 cert symId).arg_pool_off)
                            hlpB.2.2.1 hsymProps.2.2.1 with ⟨hnaPtr, hsaPtr⟩
                        refine ⟨isCertW != 0#32, symIsC, in0, cert,
                          (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4 +
                            (rawNodeRec in0 cert selfId.toNat).a0.toNat + 1,
                          (rawSymPoolSlice in0 cert symId).2 / 4 +
                            (rawSymRec in0 cert symId).arg_pool_off.toNat,
                          R, hdag, hsymProps.1, hnpb ▸ hnaPtr, hspbEq.symm ▸ hsaPtr,
                          by rw [hargCntMod]; exact bv32_sub1_lt_none ha1Ge2,
                          by rw [hargCntMod, hbufEq, Nat.add_assoc _ _ 1]
                             exact mul4_pool_sub1_le ha1Ge2 ha01Le hlpB.2.2.2.1,
                          by rw [hargCntMod, ← harEqCnt, ← hsymProps.2.1]
                             exact hsymProps.2.2.2.2.2.1,
                          ?_, hm, fun ra hra01 hra1 => ?_⟩
                        · rw [hargCntMod, hbufEq, ← hsymProps.2.1]
                          intro j hj
                          rcases rawNodeCtxUpTo_child_spack hctx (hpltOk j hj) with ⟨hcB, hcS⟩
                          exact ⟨hcB, hcS, hsymProps.2.2.2.2.2.2.1 j (harEqCnt.symm ▸ hj)⟩
                        · c0_hfast_nobound
                          apply hQ ra hra01; intro h1
                          have hargsOk := hra1 h1
                          rw [hargCntMod, hbufEq, ← hsymProps.2.1] at hargsOk
                          exact Or.inr ⟨har5, hop1, ha1Ge2, ha01Le, hsymLt, harEqCnt, hretSp,
                            hpltOk, hargsOk⟩
                · c0_hfast_nogrp_nobound
                  apply wp_load_i32 (ld_prob 12 hdag hm (by decide) (CpcProbHdr.slice_n_syms _))
                  c0_hfast_nogrp_nobound
                  · have hsymP : symId < (probHdrAt in0).toWire.nSyms.toNat := by
                      rw [← hsymMod, hsymW]; assumption
                    have hdecF : symIsC = false := decide_eq_false (Nat.not_le.mpr hsymP)
                    apply wp_load_i32 (ld_prob 8 hdag hm (by decide) (CpcProbHdr.slice_n_sorts _))
                    fsteps_straight
                    c0_hcall hPoolBase
                    refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun h => absurd rfl h, hm, ?_⟩
                    c0_hfast_nogrp_nobound
                    apply _hJS
                    refine ⟨?_, by rw [hdecF]; rfl⟩
                    simp only [rawSymAddr, hsymP, ↓reduceIte]
                    rw [BitVec.add_assoc, ← hsymW, bv64_hdr_off2_eq, hsymMod]; rfl
                  · have hsymNotP : ¬ symId < (probHdrAt in0).toWire.nSyms.toNat := by
                      rw [← hsymMod, hsymW]; assumption
                    have hdecT : symIsC = true := decide_eq_true (Nat.le_of_not_lt hsymNotP)
                    have hisC : (isCertW != 0#32) = true := hsymProps.1 hdecT
                    apply wp_load_i32 (ld_cert 8 hdag hisC hm (by decide)
                      (CpcCertHdr.slice_n_sorts_x _))
                    c0_hfast_nogrp_nobound
                    apply wp_load_i32 (ld_prob 12 hdag hm (by decide) (CpcProbHdr.slice_n_syms _))
                    fsteps_straight
                    c0_hcall hPoolBase
                    refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun _ => hisC, hm, ?_⟩
                    c0_hfast_nogrp_nobound
                    apply _hJS
                    have hsub : (symW - (probHdrAt in0).n_syms).toNat =
                        symId - (probHdrAt in0).toWire.nSyms.toNat := by
                      rw [← hsymW, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                        (hsymMod.symm ▸ Nat.le_of_not_lt hsymNotP)), hsymMod]; rfl
                    refine ⟨?_, by rw [hdecT]; rfl⟩
                    simp only [rawSymAddr, hsymNotP, ↓reduceIte]
                    rw [BitVec.add_assoc, bv64_hdr_off2_eq, hsub]; rfl
  · c0_hfast_nogrp_nobound
    · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr (by assumption)
      have hcB := hdag.2.2; simp only [hisC, ↓reduceIte] at hcB
      have hlim : (probHdrAt in0).toWire.nSyms.toNat +
          (certHdrAt cert).toWire.nSymsX.toNat < 4294967295 := hcB.2.2.2.1
      apply wp_load_i32 (ld_prob 12 hdag hm (by decide) (CpcProbHdr.slice_n_syms _))
      c0_hfast_nogrp_nobound
      apply wp_load_i32 (ld_cert 12 hdag hisC hm (by decide) (CpcCertHdr.slice_n_syms_x _))
      c0_hfast_nogrp_nobound
      apply wp_load_i32 (ld_cert 20 hdag hisC hm (by decide) (CpcCertHdr.slice_n_pool_x _))
      c0_hfast_nogrp_nobound
      apply _hJB
      have hsum : ((probHdrAt in0).n_syms + (certHdrAt cert).n_syms_x).toNat =
          (probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hlim (by decide))
      simp only [rawSymBound, rawLocalPoolLit, hisC, ↓reduceIte]
      exact ⟨hsum, rfl⟩
    · have hw0 : isCertW = 0#32 := by assumption
      subst hw0
      apply _hJB
      exact ⟨rfl, rfl⟩

/-! ## 4. `cpc_all_children_spack_wp` & `cpc_sum_bv_children_wp` -/

public theorem rawOpNodeCtx_of_rawNodeCtxUpTo {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId) :
    RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId := by
  refine ⟨hctx.1, rawNodeCtxUpTo_self_lt hctx,
    fun s hs hbv => rawNodeCtxUpTo_bv_width_pos hctx hs hbv, fun k hk => ?_⟩
  refine ⟨(rawNodeCtxUpTo_child_spack hctx hk).2, fun har4 _ ha1 => ?_⟩
  have hok := rawNodeCtxUpTo_child_natLit hctx hk
  rcases hok.2.2 with ⟨h56, _⟩ | ⟨_, hlitOk⟩ | ⟨h3, _, _⟩
  · rcases h56 with h5 | h6 <;> rw [har4] at * <;> exact absurd (by assumption) (by decide)
  · have h1 := hlitOk.1; rw [ha1] at h1; exact h1
  · rw [har4] at h3; simp at h3

private theorem rawOpFramed_step_child {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat} {j cnt : BitVec 32}
    (hctx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (hcnt : cnt.toNat =
      if ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 3#32 then
        (rawNodeRec in0 cert selfId).a1.toNat
      else ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat)
    (hj : j.toNat < cnt.toNat) :
    let nr := rawNodeRec in0 cert selfId
    let ar := nr.op_ar >>> 16
    let (poolBs, poolOff, _, _, _) := rawLocalPoolLit isCert in0 cert
    let cid := rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 j.toNat
    1 ≤ ar.toNat ∧ ar.toNat ≤ 3 ∧
    (ar = 3#32 → j.toNat < nr.a1.toNat ∧
      4 * (poolOff / 4 + nr.a0.toNat + nr.a1.toNat) ≤ poolBs.length) ∧
    cid.toNat ∈ rawOpChildren poolBs (poolOff / 4) nr ∧
    cid.toNat < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert cid.toNat).sort_id.toNat < rawSortBound isCert in0 cert := by
  dsimp only
  have hlpB := rawLocalPoolLit_bounds_proj hctx.1
  dsimp only at hlpB
  have harLe3 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 3 := hfr.2.1
  have harGe1 : 1 ≤ ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat := by
    by_cases h0 : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 0#32
    · rw [h0] at hcnt
      simp only [show (0#32 : BitVec 32) ≠ 3#32 from by decide, ↓reduceIte,
        show (0#32 : BitVec 32).toNat = 0 from rfl] at hcnt
      exact absurd (hcnt ▸ hj) (Nat.not_lt_zero _)
    · exact Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq h)
  have h3Imp : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 3#32 →
      j.toNat < (rawNodeRec in0 cert selfId).a1.toNat ∧
      4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4 +
        (rawNodeRec in0 cert selfId).a0.toNat +
        (rawNodeRec in0 cert selfId).a1.toNat) ≤
        (rawLocalPoolLit isCert in0 cert).1.length := by
    intro h3
    have hjA1 : j.toNat < (rawNodeRec in0 cert selfId).a1.toNat := by
      have hj' := hj; rw [hcnt] at hj'; simp only [h3, ↓reduceIte] at hj'; exact hj'
    rcases hfr.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, _, ha01, _⟩
    · rw [h3] at hc; exact absurd hc (by decide)
    · rw [h3] at hc; exact absurd hc (by decide)
    · rw [h3] at hc; exact absurd hc (by decide)
    · have ha01' : (rawNodeRec in0 cert selfId).a0.toNat +
          (rawNodeRec in0 cert selfId).a1.toNat ≤ (rawLocalPoolLit isCert in0 cert).2.2.1 := by
        cases isCert <;> exact ha01
      refine ⟨hjA1, ?_⟩
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left ha01' _)) hlpB.2.2.2.1
  have hmem :
      (rawOpChildAt (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4)
        ((rawNodeRec in0 cert selfId).op_ar >>> 16)
        (rawNodeRec in0 cert selfId).a0 (rawNodeRec in0 cert selfId).a1 j.toNat).toNat ∈
      rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId) := by
    unfold rawOpChildren
    dsimp only
    apply List.mem_map_of_mem
    rw [List.mem_range, ← hcnt]
    exact hj
  have hcidLt := rawOpFramed_children_lt hfr _ hmem
  have hcidB : _ < rawNodeBound isCert in0 cert := Nat.lt_trans hcidLt hctx.2.1
  have hcidS := (hctx.2.2.2 _ hcidLt).1
  exact ⟨harGe1, harLe3, h3Imp, hmem, hcidB, hcidS⟩

public theorem cpc_all_children_spack_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) :
    ∀ xs m Q X, cpcAllChildrenSpackSpec xs m Q X →
      Func.wp Γ cpc_all_children_spack_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, wantSp, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  let isCert := isCertW != 0#32
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hctx.1
  have hselfLt := hctx.2.1
  have hlpB := rawLocalPoolLit_bounds_proj hdag
  dsimp only at hlpB
  have hldA1 := ld_node 4 hdag hselfLt hm (by decide) (CpcNodeRec.slice_a1 _)
  dsimp only [Func.wp, cpc_all_children_spack_body]
  c0_hfast_nogrp_nobound
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hselfLt, hm, ?_⟩
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (ld_node 8 hdag hselfLt hm (by decide) (CpcNodeRec.slice_op_ar _))
  c0_hfast_nogrp_nobound
  refine wp_join_same (ts := [i32])
    (fun p =>
      p.1.toNat =
        if ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 then
          (rawNodeRec in0 cert selfId.toNat).a1.toNat
        else ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat)
    (fun _jC p hcnt => ?_)
    (fun _jC _hJC => ?_)
  · rcases p with ⟨cnt, ⟨⟩⟩; dsimp only at hcnt
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
    refine ⟨isCert, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne, hm, ?_⟩
    let nr := rawNodeRec in0 cert selfId.toNat
    let ar := nr.op_ar >>> 16
    let poolBs := (rawLocalPoolLit isCert in0 cert).1
    let poolOff := (rawLocalPoolLit isCert in0 cert).2.1
    c0_hfast_nogrp_nobound
    refine wp_loop_inv_same (ts := [i32])
      (fun p =>
        p.1.toNat ≤ cnt.toNat ∧
        ∀ k < p.1.toNat,
          rawNodeSpack in0 cert
            (rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 k).toNat = wantSp)
      (fun p => cnt.toNat - p.1.toNat)
      (fun _j0 _hJ => ?_) (fun _jL p hp _ih => ?_)
    · c0_hfast_nogrp_nobound
      apply _hJ
      exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · rcases p with ⟨j, ⟨⟩⟩; dsimp only at hp
      have hj_le := hp.1; have hok := hp.2
      c0_hfast_nogrp_nobound
      · have hj_lt : j.toNat < cnt.toNat := by assumption
        rcases rawOpFramed_step_child hctx hfr hcnt hj_lt with
          ⟨har1, har3, h3Imp, _, hcidB, hcidS⟩
        apply wp_load_i32 (ld_node_a0 hdag hselfLt hm)
        c0_hfast_nogrp_nobound
        apply wp_load_i32 hldA1
        fsteps_straight
        obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
        refine ⟨if isCert then certPtr else in0Ptr, poolBs, poolOff / 4,
          Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp, hmBuf, ?_⟩
        clear hmBuf Rbuf; fsteps_straight
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
        refine ⟨isCert, in0, cert, R, hdag, hcidB, hcidS, hm, ?_⟩
        c0_hfast_nogrp_nobound
        · exact herr0
        · have hs1 := bv32_inc_toNat_of_lt hj_lt
          apply _ih <;> dsimp only
          · rw [hs1]; exact sub_succ_lt hj_lt
          · rw [hs1]
            refine ⟨hj_lt, fun k hk => ?_⟩
            by_cases hkj : k = j.toNat
            · subst hkj; assumption
            · exact hok k (lt_of_lt_succ_ne hk hkj)
      · have hj_eq := eq_of_le_of_not_lt hj_le (by assumption)
        apply hQ 1#64 (Or.inr rfl)
        intro _ c hc
        unfold rawOpChildren at hc; dsimp only at hc
        rw [List.mem_map] at hc
        rcases hc with ⟨k, hkR, rfl⟩
        rw [List.mem_range, ← hcnt, ← hj_eq] at hkR
        exact hok k hkR
  · c0_hfast_nogrp_nobound
    · have h3 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 := by assumption
      apply wp_load_i32 hldA1
      c0_hfast_nogrp_nobound
      apply _hJC
      simp only [h3, ↓reduceIte]
    · have hne3 : ¬ ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 := by assumption
      apply _hJC
      simp only [hne3, ↓reduceIte]

public theorem cpc_sum_bv_children_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) :
    ∀ xs m Q X, cpcSumBvChildrenSpec xs m Q X →
      Func.wp Γ cpc_sum_bv_children_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (fun h => absurd rfl h)
  have hdag := hctx.1
  have hselfLt := hctx.2.1
  have hlpB := rawLocalPoolLit_bounds_proj hdag
  dsimp only at hlpB
  have hldA1 := ld_node 4 hdag hselfLt hm (by decide) (CpcNodeRec.slice_a1 _)
  dsimp only [Func.wp, cpc_sum_bv_children_body]
  c0_hfast_nogrp_nobound
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hm, ?_⟩
  c0_hfast_nogrp_nobound
  apply wp_load_i32 (ld_node 8 hdag hselfLt hm (by decide) (CpcNodeRec.slice_op_ar _))
  c0_hfast_nogrp_nobound
  refine wp_join_same (ts := [i32])
    (fun p =>
      p.1.toNat =
        if ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 then
          (rawNodeRec in0 cert selfId.toNat).a1.toNat
        else ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat)
    (fun _jC p hcnt => ?_)
    (fun _jC _hJC => ?_)
  · rcases p with ⟨cnt, ⟨⟩⟩; dsimp only at hcnt
    c0_hfast_nogrp_nobound
    · exact herr0
    · have hcntGe2 : 2 ≤ cnt.toNat := Nat.le_of_not_lt (by assumption)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne, hm, ?_⟩
      let nr := rawNodeRec in0 cert selfId.toNat
      let ar := nr.op_ar >>> 16
      let poolBs := (rawLocalPoolLit (isCertW != 0#32) in0 cert).1
      let poolOff := (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1
      let wOf (k : Nat) : Nat :=
        (BitVec.setWidth 32 (rawNodeSpack in0 cert
          (rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 k).toNat)).toNat
      c0_hfast_nogrp_nobound
      refine wp_loop_inv_same (ts := [i64, i32])
        (fun p =>
          p.2.1.toNat ≤ cnt.toNat ∧
          p.1.toNat = ((List.range p.2.1.toNat).map wOf).sum ∧
          p.1.toNat < maxBvWidth ∧
          (1 ≤ p.2.1.toNat → 1 ≤ p.1.toNat) ∧
          (∀ k < p.2.1.toNat,
            (rawNodeSpack in0 cert
              (rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 k).toNat >>>
              32) = 3#64))
        (fun p => cnt.toNat - p.2.1.toNat)
        (fun _j0 _hJ => ?_)
        (fun _jL p hp _ih => ?_)
      · c0_hfast_nogrp_nobound
        apply _hJ
        exact ⟨Nat.zero_le _, rfl, by decide, fun h => absurd h (by decide),
          fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · rcases p with ⟨acc, j, ⟨⟩⟩; dsimp only at hp
        have hj_le := hp.1; have haccSum := hp.2.1; have haccLt := hp.2.2.1
        have haccPos := hp.2.2.2.1; have hbvOk := hp.2.2.2.2
        c0_hfast_nogrp_nobound
        · have hj_lt : j.toNat < cnt.toNat := by assumption
          rcases rawOpFramed_step_child hctx hfr hcnt hj_lt with
            ⟨har1, har3, h3Imp, _, hcidB, hcidS⟩
          apply wp_load_i32 (ld_node_a0 hdag hselfLt hm)
          c0_hfast_nogrp_nobound
          apply wp_load_i32 hldA1
          fsteps_straight
          obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
          refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr, poolBs, poolOff / 4,
            Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp, hmBuf, ?_⟩
          clear hmBuf Rbuf; fsteps_straight
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
          refine ⟨isCertW != 0#32, in0, cert, R, hdag, hcidB, hcidS, hm, ?_⟩
          c0_hfast_nogrp_nobound
          all_goals try exact herr0
          let cidJ := (rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 j.toNat).toNat
          have hbvJ : (rawNodeSpack in0 cert cidJ >>> 32) = 3#64 := by assumption
          have hwPos : 1 ≤ wOf j.toNat := hctx.2.2.1 _ hcidS hbvJ
          have hwLt : wOf j.toNat < 2 ^ 32 :=
            (BitVec.setWidth 32 (rawNodeSpack in0 cert cidJ)).isLt
          have hsumLt64 : acc.toNat + wOf j.toNat < 2 ^ 64 :=
            Nat.lt_trans (Nat.add_lt_add haccLt hwLt) (by decide)
          have haddEq :
              (acc + BitVec.setWidth 64
                (BitVec.setWidth 32 (rawNodeSpack in0 cert cidJ))).toNat =
                acc.toNat + wOf j.toNat := by
            rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; exact hsumLt64),
              bv32_setWidth64_toNat]
          have hltMax : acc.toNat + wOf j.toNat < maxBvWidth := by
            have h1 :
                ¬ (OfNat.ofNat 268435456 : Nat) % 2 ^ 64 ≤
                  (acc.toNat + wOf j.toNat) % 2 ^ 64 := by
              assumption
            rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hsumLt64] at h1
            exact Nat.lt_of_not_le h1
          have hs1 := bv32_inc_toNat_of_lt hj_lt
          have hsumNext :
              ((List.range (j.toNat + 1)).map wOf).sum = acc.toNat + wOf j.toNat := by
            rw [List.range_succ, List.map_append, List.sum_append, ← haccSum]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          apply _ih <;> dsimp only
          · rw [hs1]; exact sub_succ_lt hj_lt
          · rw [hs1, haddEq]
            refine ⟨hj_lt, hsumNext.symm, hltMax,
              fun _ => Nat.le_trans hwPos (Nat.le_add_left _ _), fun k hk => ?_⟩
            by_cases hkj : k = j.toNat
            · subst hkj; exact hbvJ
            · exact hbvOk k (lt_of_lt_succ_ne hk hkj)
        · have hj_eq := eq_of_le_of_not_lt hj_le (by assumption)
          apply hQ acc
          intro _
          have hlenCh : (rawOpChildren poolBs (poolOff / 4) nr).length = cnt.toNat := by
            unfold rawOpChildren; dsimp only
            rw [List.length_map, List.length_range, ← hcnt]
          have hmapCh :
              ((rawOpChildren poolBs (poolOff / 4) nr).map fun c =>
                (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat) =
              (List.range j.toNat).map wOf := by
            unfold rawOpChildren; dsimp only
            rw [List.map_map, ← hcnt, ← hj_eq]; rfl
          change 2 ≤ (rawOpChildren poolBs (poolOff / 4) nr).length ∧
            (∀ c ∈ rawOpChildren poolBs (poolOff / 4) nr,
              (rawNodeSpack in0 cert c >>> 32) = 3#64) ∧
            acc.toNat = ((rawOpChildren poolBs (poolOff / 4) nr).map fun c =>
              (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat).sum ∧
            1 ≤ acc.toNat ∧ acc.toNat < maxBvWidth
          refine ⟨by rw [hlenCh]; exact hcntGe2, fun c hc => ?_, ?_,
            haccPos (hj_eq ▸ Nat.le_trans (by decide) hcntGe2), haccLt⟩
          · unfold rawOpChildren at hc; dsimp only at hc
            rw [List.mem_map] at hc
            rcases hc with ⟨k, hkR, rfl⟩
            rw [List.mem_range, ← hcnt, ← hj_eq] at hkR
            exact hbvOk k hkR
          · rw [hmapCh, haccSum]
  · c0_hfast_nogrp_nobound
    · have h3 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 := by assumption
      apply wp_load_i32 hldA1
      c0_hfast_nogrp_nobound
      apply _hJC
      simp only [h3, ↓reduceIte]
    · have hne3 : ¬ ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 := by assumption
      apply _hJC
      simp only [hne3, ↓reduceIte]

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
