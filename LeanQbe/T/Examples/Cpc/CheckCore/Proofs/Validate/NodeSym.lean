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
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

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

public theorem bv64_pack_hi32 (hi lo : BitVec 32) :
    ((BitVec.setWidth 64 hi <<< 32) ||| BitVec.setWidth 64 lo) >>> 32 =
      BitVec.setWidth 64 hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  grind

public theorem bv64_pack_lo32 (hi lo : BitVec 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 hi <<< 32) ||| BitVec.setWidth 64 lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  grind

public theorem rawNodeCtxUpTo_bv_width_pos {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId sid : Nat}
    (hctx : RawNodeCtxUpTo isCert in0Ptr in0 certPtr cert selfId)
    (hsid : sid < rawSortBound isCert in0 cert)
    (hbv : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat sid >>> 32) = 3#64) :
    1 ≤ (BitVec.setWidth 32
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat sid)).toNat := by
  rcases hctx with ⟨hdag, hSortsP, _, hb⟩
  have hpb := probLayout_bounds hdag.1
  dsimp only at hpb
  have hsrOk : RawOneSortOk (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid)
      sid := by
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
  have hcntMax : argCnt.toNat < 4294967295 := by simpa [noneId] using hcnt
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
  unfold Func.wp cpc_check_sym_app_args_body
  c0_hfast_nogrp_nobound
  refine wp_loop_inv_same (ts := [i32])
    (fun (j, ()) =>
      j.toNat ≤ argCnt.toNat ∧
      ∀ k < j.toNat,
        rawNodeSpack in0 cert (u32AtBytes (if isCert then cert else in0) (nodeWordOff + k)) =
          rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
            (u32AtBytes (if symIsCert then cert else in0) (symWordOff + k)))
    (fun (j, ()) => argCnt.toNat - j.toNat)
    (fun _j0 _hJ => ?_) (fun _jL (j, ()) ⟨hj_le, hok⟩ _ih => ?_)
  · c0_hfast_nogrp_nobound
    apply _hJ
    exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · c0_hfast_nogrp_nobound
    · have hj_lt : j.toNat < argCnt.toNat := by assumption
      rcases hnFit with ⟨hnFit1, Rn, hmN⟩
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hRd32
      refine ⟨if isCert then certPtr else in0Ptr, if isCert then cert else in0,
        nodeWordOff, Rn, hna, hnFit1, ?_, hmN, ?_⟩
      · rw [bv32_setWidth64_toNat]; omega
      · rw [bv32_setWidth64_toNat]
        clear hmN Rn
        try c0_hstraight
        rcases hsFit with ⟨hsFit1, Rs, hmS⟩
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hRd32
        refine ⟨if symIsCert then certPtr else in0Ptr, if symIsCert then cert else in0,
          symWordOff, Rs, hsa, hsFit1, ?_, hmS, ?_⟩
        · rw [bv32_setWidth64_toNat]; omega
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
          try c0_hstraight
          apply wp_call_of_spec
          dsimp only [vals, Arg.val]
          apply hNodeSp
          refine ⟨isCert, in0, cert, R, hdag, ?_, ?_, hm, ?_⟩
          · rw [hcidM]; exact hcidB
          · rw [hcidM]; exact hcidS
          · rw [hcidM]
            have hmHdr := bytes_focus_probHdr hdag.1.1
              (by have := hdag.2.1; omega) (cpcBufs_in0 hm)
            have hhm : CtxBox ((cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) := hm
            sym =>
              fsteps_nogrp
              ftactic =>
                clear hmHdr
                apply wp_call_of_spec
                dsimp only [vals, Arg.val]
                apply hSortPk
                refine ⟨isCert, in0, cert, R, hdag, rfl, ?_, hhm.elim, ?_⟩
                · rw [hdomM]; exact hdomS
                · rw [hdomM]
                  c0_hfast_nogrp_nobound
                  · exact herr0
                  · apply _ih <;> dsimp only
                    · have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
                        change (j + 1#32).toNat = j.toNat + 1
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      rw [hs1]; omega
                    · have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
                        change (j + 1#32).toNat = j.toNat + 1
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      rw [hs1]
                      refine ⟨by omega, fun k hk => ?_⟩
                      by_cases hkj : k = j.toNat
                      · subst hkj; assumption
                      · exact hok k (by omega)
    · have hj_eq : j.toNat = argCnt.toNat := by omega
      exact hQ 1#64 (Or.inr rfl) (fun _ => hj_eq ▸ hok)

/-! ## 3. `cpc_check_node_sym_wp` -/

private theorem bv64_hdr_off2_eq (a b : BitVec 32) :
    (64 : Val i64) + ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Nat)) =
      BitVec.ofNat 64 (64 + 16 * (a.toNat + b.toNat)) := by
  have h := bv64_hdr_off3_eq a b 0#32
  rw [← show ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Val i64)) =
      ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Nat)) from BitVec.shiftLeft_eq']
  simpa [show (0#32 : BitVec 32).toNat = 0 from rfl] using h

private theorem focus_probHdr_certHdr_and_anyNodeRec {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hnid : nid < rawNodeBound true in0 cert)
    (hm : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ Rall : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes certPtr (certHdrAt cert).toBytes ⋆
        bytes (rawNodeAddr in0Ptr certPtr in0 cert nid)
          (rawNodeRec in0 cert nid).toBytes ⋆ Rall) m := by
  have hcB := hdag.2.2; simp only [↓reduceIte] at hcB
  by_cases hsN : nid < (probHdrAt in0).toWire.nNodes.toNat
  · have hm0 := bytes_focus_probHdr hdag.1.1 (by have := hdag.2.1; omega) (cpcBufs_in0 hm)
    simp only [↓reduceIte] at hm0
    have hpb := probLayout_bounds hdag.1; dsimp only at hpb
    let rOff := 16 * ((probHdrAt in0).toWire.nSorts.toNat +
      (probHdrAt in0).toWire.nSyms.toNat + nid)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes certPtr cert ⋆ R)) m := by
      framecalc using hm0
    have hm2 := bytes_focus_nodeRec (off := rOff)
      (by simp only [List.length_drop, rOff]; omega)
      (by have := hdag.2.1; simp only [List.length_drop]; omega) hm1
    rw [nodeRecAt_drop 64 rOff, ptr_add_ofNat_assoc in0Ptr 64 rOff] at hm2
    have hA : rawNodeAddr in0Ptr certPtr in0 cert nid = in0Ptr + BitVec.ofNat 64 (64 + rOff) := by
      unfold rawNodeAddr; simp [hsN, rOff]
    have hR : rawNodeRec in0 cert nid = nodeRecAt in0 (64 + rOff) := by
      unfold rawNodeRec; simp [hsN, rOff]
    rw [← hA, ← hR] at hm2
    have hm3 : (bytes certPtr cert ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
         bytes (in0Ptr + 64#64) ((in0.drop 64).take rOff) ⋆
         bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (rOff + 16))
           ((in0.drop 64).drop (rOff + 16)) ⋆ R)) m := by
      framecalc using hm2
    have hm4 := bytes_focus_certHdr hcB.1.1 (by have := hcB.2.1; omega) hm3
    have hm5 :
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes certPtr (certHdrAt cert).toBytes ⋆
          bytes (rawNodeAddr in0Ptr certPtr in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆
          (bytes (certPtr + 64#64) (cert.drop 64) ⋆
           bytes (in0Ptr + 64#64) ((in0.drop 64).take rOff) ⋆
           bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (rOff + 16))
             ((in0.drop 64).drop (rOff + 16)) ⋆ R)) m := by framecalc using hm4
    exact ⟨_, hm5⟩
  · exact focus_probHdr_certHdr_and_certNodeRec hdag (Nat.le_of_not_lt hsN) hnid hm

private theorem focus_probHdr_and_certHdr {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert) (hisC : isCert = true)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    (probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat < 4294967295 ∧
    ∃ Rb : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes certPtr (certHdrAt cert).toBytes ⋆ Rb) m := by
  subst hisC
  have hcB := hdag.2.2; simp only [↓reduceIte] at hcB
  have hlim := hcB.2.2.2.1; have hnone : noneId.toNat = 4294967295 := rfl; rw [hnone] at hlim
  have hm0 := bytes_focus_probHdr hdag.1.1 (by have := hdag.2.1; omega) (cpcBufs_in0 hm)
  simp only [↓reduceIte] at hm0
  have hm1 : (bytes certPtr cert ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
    framecalc using hm0
  have hm2 := bytes_focus_certHdr hcB.1.1 (by have := hcB.2.1; omega) hm1
  have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆ bytes certPtr (certHdrAt cert).toBytes ⋆
      (bytes (certPtr + 64#64) (cert.drop 64) ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ R)) m := by
    framecalc using hm2
  exact ⟨hlim, _, hm3⟩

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
    rw [hpb1, hsh]; have := a0.isLt
    have h1 : (BitVec.setWidth 64 a0 + 1#64).toNat = a0.toNat + 1 := by
      rw [bv64_add_toNat (by
        rw [bv32_setWidth64_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
        bv32_setWidth64_toNat]
      rfl
    rw [bv64_shl2_eq (by rw [h1]; omega), h1, ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  · have hsh : BitVec.setWidth 64 argOff <<< (2 : Nat) = BitVec.setWidth 64 argOff <<< 2#64 := rfl
    rw [hpb2, hsh, bv32_sw64_shl2_eq, ptr_add_ofNat_assoc]; congr 1; congr 1; omega

private theorem cpc_check_node_sym_ref_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    {in0Ptr certPtr : Val i64} {isCertW selfId : Val i32}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hctx : RawNodeCtxUpTo (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hsortLt : (rawNodeRec in0 cert selfId.toNat).sort_id.toNat <
      rawSortBound (isCertW != 0#32) in0 cert)
    (har5 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 5#32)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (hQ : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawNodeSymOk (isCertW != 0#32) in0 cert selfId.toNat) → Q (r, ()) m) :
    Func.wp Γ cpc_check_node_sym_body (in0Ptr, certPtr, isCertW, selfId, ()) m Q X := by
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hselfLt := rawNodeCtxUpTo_self_lt hctx
  have hdag := hctx.1
  unfold Func.wp cpc_check_node_sym_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hAddr
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hm, ?_⟩
      obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hm
      have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
      clear hm
      sym =>
        fsteps_nogrp
        ftactic =>
          clear hmBoth Rboth
          apply wp_call_of_spec
          dsimp only [vals, Arg.val]
          apply hSortPk
          refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
          obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same (ts := [i32, i32])
                (fun (symB, locNP, ()) =>
                  symB.toNat = rawSymBound (isCertW != 0#32) in0 cert ∧
                  locNP.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1)
                (fun _jB (symB, _, ()) ⟨hsymB, _⟩ => ?_)
                (fun _jB _hJB => ?_)
              · sym =>
                  fsteps_nogrp
                  all_goals ftactic => try exact herr0
                  ftactic =>
                    have hop0 :
                        ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 0#32 := by
                      assumption
                    have ha1_0 : (rawNodeRec in0 cert selfId.toNat).a1 = 0#32 := by assumption
                    have ha0Sym :
                        (rawNodeRec in0 cert selfId.toNat).a0.toNat <
                          rawSymBound (isCertW != 0#32) in0 cert := by
                      rw [← hsymB]; wnf_omega
                    have hsymProps := rawNodeCtxUpTo_sym_ok hctx ha0Sym
                    dsimp only at hsymProps
                    clear hmBoth Rboth
                    refine wp_join_same (ts := [i64])
                      (fun (symAddr, ()) =>
                        symAddr = rawSymAddr in0Ptr certPtr in0 cert
                          (rawNodeRec in0 cert selfId.toNat).a0.toNat)
                      (fun _jS (symAddr, ()) hsaEq => ?_)
                      (fun _jS _hJS => ?_)
                    · subst hsaEq
                      obtain ⟨Rsym, hmSym⟩ := hsymProps.2.2.2.2.2.2.2 hhm.elim
                      sym =>
                        fsteps
                        · tactic => exact herr0
                        · ftactic =>
                            have har0 :
                                ((rawSymRec in0 cert
                                  (rawNodeRec in0 cert selfId.toNat).a0.toNat).kind_arity >>>
                                  8) = 0#32 := by assumption
                            clear hmSym Rsym
                            apply wp_call_of_spec
                            dsimp only [vals, Arg.val]
                            apply hSortPk
                            refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl,
                              hsymProps.2.2.2.2.1, hhm.elim, ?_⟩
                            c0_hfast_nobound
                            · exact hQ 1#64 (Or.inr rfl) fun _ =>
                                Or.inl ⟨har5, hop0, ha1_0, ha0Sym, har0, by assumption⟩
                            · exact herr0
                    · by_cases ha0P :
                          (rawNodeRec in0 cert selfId.toNat).a0.toNat <
                            (probHdrAt in0).toWire.nSyms.toNat
                      · obtain ⟨Rb2, hmB2⟩ :=
                          focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
                        have hnyEq : (probHdrAt in0).toWire.nSyms.toNat =
                            (probHdrAt in0).n_syms.toNat := rfl
                        have ha0P' : (rawNodeRec in0 cert selfId.toNat).a0.toNat <
                            (probHdrAt in0).n_syms.toNat := hnyEq ▸ ha0P
                        sym =>
                          fsteps
                          tactic =>
                            unfold rawSymAddr; simp only [ha0P, ↓reduceIte]
                            rw [BitVec.add_assoc, bv64_hdr_off2_eq]; rfl
                      · have hisC : (isCertW != 0#32) = true :=
                          hsymProps.1 (decide_eq_true (Nat.le_of_not_lt ha0P))
                        have hdagT := hdag; rw [hisC] at hdagT
                        have hhmT := hhm.elim; rw [hisC] at hhmT
                        obtain ⟨Rall, hmAll⟩ := focus_probHdr_certHdr_and_anyNodeRec
                          hdagT (hisC ▸ hselfLt) hhmT
                        have hsub :
                            ((rawNodeRec in0 cert selfId.toNat).a0 -
                              (probHdrAt in0).n_syms).toNat =
                            (rawNodeRec in0 cert selfId.toNat).a0.toNat -
                              (probHdrAt in0).toWire.nSyms.toNat :=
                          BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_lt ha0P))
                        have hnyEq : (probHdrAt in0).toWire.nSyms.toNat =
                            (probHdrAt in0).n_syms.toNat := rfl
                        have ha0Ge' : (probHdrAt in0).n_syms.toNat ≤
                            (rawNodeRec in0 cert selfId.toNat).a0.toNat :=
                          hnyEq ▸ Nat.le_of_not_lt ha0P
                        sym =>
                          fsteps
                          tactic =>
                            unfold rawSymAddr; simp only [ha0P, ↓reduceIte]
                            rw [BitVec.add_assoc, bv64_hdr_off2_eq, hsub]; rfl
              · by_cases hw0 : isCertW = 0#32
                · subst hw0; sym => fsteps; tactic => exact ⟨rfl, rfl⟩
                · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hw0
                  clear hmBoth Rboth
                  rcases focus_probHdr_and_certHdr hdag hisC hhm.elim with ⟨hlim, Rb3, hmB3⟩
                  sym =>
                    fsteps
                    tactic =>
                      have hsum :
                          ((probHdrAt in0).n_syms + (certHdrAt cert).n_syms_x).toNat =
                            (probHdrAt in0).toWire.nSyms.toNat +
                              (certHdrAt cert).toWire.nSymsX.toNat := by
                        rw [BitVec.toNat_add]
                        change ((probHdrAt in0).toWire.nSyms.toNat +
                          (certHdrAt cert).toWire.nSymsX.toNat) % 2 ^ 32 = _
                        exact Nat.mod_eq_of_lt (by omega)
                      simp only [rawSymBound, rawLocalPoolLit, hisC, ↓reduceIte]
                      exact ⟨hsum, rfl⟩

private theorem cpc_check_node_sym_app_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hAppArgs : Γ.Has "cpc_check_sym_app_args" cpcCheckSymAppArgsSpec)
    {in0Ptr certPtr : Val i64} {isCertW selfId : Val i32}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hctx : RawNodeCtxUpTo (isCertW != 0#32) in0Ptr in0 certPtr cert selfId.toNat)
    (hsortLt : (rawNodeRec in0 cert selfId.toNat).sort_id.toNat <
      rawSortBound (isCertW != 0#32) in0 cert)
    (har5 : ¬ ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 5#32)
    (hm : (cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m)
    (hQ : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawNodeSymOk (isCertW != 0#32) in0 cert selfId.toNat) → Q (r, ()) m) :
    Func.wp Γ cpc_check_node_sym_body (in0Ptr, certPtr, isCertW, selfId, ()) m Q X := by
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hselfLt := rawNodeCtxUpTo_self_lt hctx
  have hdag := hctx.1
  unfold Func.wp cpc_check_node_sym_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hAddr
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hm, ?_⟩
      obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hm
      have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
      clear hm
      sym =>
        fsteps_nogrp
        ftactic =>
          clear hmBoth Rboth
          apply wp_call_of_spec
          dsimp only [vals, Arg.val]
          apply hSortPk
          refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
          obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same (ts := [i32, i32])
                (fun (symB, locNP, ()) =>
                  symB.toNat = rawSymBound (isCertW != 0#32) in0 cert ∧
                  locNP.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1)
                (fun _jB (symB, locNP, ()) ⟨hsymB, hlocNP⟩ => ?_)
                (fun _jB _hJB => ?_)
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hmBoth Rboth
                    apply wp_call_of_spec
                    dsimp only [vals, Arg.val]
                    apply hPoolBase
                    refine ⟨isCertW != 0#32, in0, cert, R, hdag,
                      fun hne => bne_iff_ne.mpr hne, hhm.elim, ?_⟩
                    obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                    sym =>
                      fsteps_nogrp
                      all_goals ftactic => try exact herr0
                      ftactic =>
                        clear hmNode Rnode
                        have hop1 :
                            ((rawNodeRec in0 cert selfId.toNat).op_ar &&& 0xFFFF#32) = 1#32 := by
                          assumption
                        have ha1Ge2 :
                            2 ≤ (rawNodeRec in0 cert selfId.toNat).a1.toNat := by wnf_omega
                        have ha01Le :
                            (rawNodeRec in0 cert selfId.toNat).a0.toNat +
                              (rawNodeRec in0 cert selfId.toNat).a1.toNat ≤
                            (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
                          rw [← hlocNP]; wnf_omega
                        have hlpB := rawLocalPoolLit_bounds_proj hdag
                        dsimp only at hlpB
                        obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                        apply wp_call_of_spec
                        dsimp only [vals, Arg.val]
                        apply hRd32
                        refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                          (rawLocalPoolLit (isCertW != 0#32) in0 cert).1,
                          (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4, Rbuf,
                          hlpB.2.2.1, hlpB.1, ?_, hmBuf, ?_⟩
                        · rw [bv32_setWidth64_toNat]; have := hlpB.2.2.2.1; omega
                        · rw [bv32_setWidth64_toNat]
                          clear hmBuf Rbuf
                          let symId := u32AtBytes
                            (rawLocalPoolLit (isCertW != 0#32) in0 cert).1
                            ((rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4 +
                              (rawNodeRec in0 cert selfId.toNat).a0.toNat)
                          have hsymMod : (BitVec.ofNat 32 symId).toNat = symId := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
                          c0_hfast_nogrp_nobound
                          · exact herr0
                          · have hsymLt :
                                symId < rawSymBound (isCertW != 0#32) in0 cert := by
                              rw [← hsymB, ← hsymMod]; wnf_omega
                            have hsymProps := rawNodeCtxUpTo_sym_ok hctx hsymLt
                            dsimp only at hsymProps
                            let symIsC :=
                              decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
                            refine wp_join_same (ts := [i64, i64])
                              (fun (symAddr, symPB, ()) =>
                                symAddr = rawSymAddr in0Ptr certPtr in0 cert symId ∧
                                symPB = rawLocalPoolBase symIsC in0Ptr certPtr in0 cert)
                              (fun _jS (symAddr, symPB, ()) ⟨hsaEq, hspbEq⟩ => ?_)
                              (fun _jS _hJS => ?_)
                            · subst hsaEq hspbEq
                              obtain ⟨Rn3, hmN3⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  clear hmN3 Rn3
                                  obtain ⟨Rsym, hmSym⟩ := hsymProps.2.2.2.2.2.2.2 hhm.elim
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => exact herr0
                                    · ftactic =>
                                        have hargCntMod :
                                            ((rawNodeRec in0 cert selfId.toNat).a1 -
                                              (1 : Val i32)).toNat =
                                            (rawNodeRec in0 cert selfId.toNat).a1.toNat - 1 :=
                                          BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                            (by change 1 ≤ _; omega))
                                        have harEqCnt :
                                            ((rawSymRec in0 cert symId).kind_arity >>> 8).toNat =
                                            (rawNodeRec in0 cert selfId.toNat).a1.toNat - 1 := by
                                          have h1 : ((rawSymRec in0 cert symId).kind_arity >>> 8) =
                                            (rawNodeRec in0 cert selfId.toNat).a1 - (1 : Val i32) :=
                                            by assumption
                                          rw [h1, hargCntMod]
                                        clear hmSym Rsym
                                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                        apply hSortPk
                                        refine ⟨isCertW != 0#32, in0, cert, R, hdag, rfl,
                                          hsymProps.2.2.2.2.1, hhm.elim, ?_⟩
                                        c0_hfast_nogrp_nobound
                                        · exact herr0
                                        · have hretSp :
                                              rawSortPack in0 cert
                                                (probHdrAt in0).toWire.nSorts.toNat
                                                (rawSymRec in0 cert symId).ret_sort.toNat =
                                              rawSortPack in0 cert
                                                (probHdrAt in0).toWire.nSorts.toNat
                                                (rawNodeRec in0 cert
                                                  selfId.toNat).sort_id.toNat := by assumption
                                          obtain ⟨Rn4, hmN4⟩ :=
                                            focus_rawNodeRec hdag hselfLt hhm.elim
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              clear hmN4 Rn4
                                              have ha0p1 :
                                                  ((rawNodeRec in0 cert selfId.toNat).a0 +
                                                    (1 : Val i32)).toNat =
                                                  (rawNodeRec in0 cert selfId.toNat).a0.toNat +
                                                    1 := by
                                                have := hlpB.2.2.2.1; have := hlpB.1
                                                change (_ + 1#32).toNat = _
                                                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                                  Nat.mod_eq_of_lt (by omega)]
                                              have hnone : noneId.toNat = 4294967295 := rfl
                                              obtain ⟨Rbuf2, hmBuf2⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                                              apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                              apply hPoolLt
                                              refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                                                (rawLocalPoolLit (isCertW != 0#32) in0 cert).1,
                                                (rawLocalPoolLit (isCertW != 0#32)
                                                  in0 cert).2.1 / 4,
                                                Rbuf2, hlpB.2.2.1, hlpB.1, ?_, ?_, hmBuf2,
                                                fun rp hrp01 hrp1 => ?_⟩
                                              · rw [hargCntMod, hnone]
                                                have := (rawNodeRec in0 cert selfId.toNat).a1.isLt
                                                omega
                                              · rw [ha0p1, hargCntMod]; have := hlpB.2.2.2.1; omega
                                              · clear hmBuf2 Rbuf2
                                                c0_hfast_nogrp_nobound
                                                · exact herr0
                                                · have hpltOk :
                                                      RawPoolLt
                                                        (rawLocalPoolLit (isCertW != 0#32)
                                                          in0 cert).1
                                                        ((rawLocalPoolLit (isCertW != 0#32)
                                                          in0 cert).2.1 / 4 +
                                                          (rawNodeRec in0 cert
                                                            selfId.toNat).a0.toNat + 1)
                                                        ((rawNodeRec in0 cert
                                                          selfId.toNat).a1.toNat - 1)
                                                        selfId.toNat := by
                                                    have hp := hrp1 (by wnf_omega)
                                                    rwa [ha0p1, hargCntMod] at hp
                                                  obtain ⟨Rn5, hmN5⟩ :=
                                                    focus_rawNodeRec hdag hselfLt hhm.elim
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      clear hmN5 Rn5
                                                      obtain ⟨Rsym2, hmSym2⟩ :=
                                                        hsymProps.2.2.2.2.2.2.2 hhm.elim
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          clear hmSym2 Rsym2
                                                          have hbufEq :
                                                              (if (isCertW != 0#32) then cert
                                                                else in0) =
                                                              (rawLocalPoolLit (isCertW != 0#32)
                                                                in0 cert).1 := by
                                                            cases (isCertW != 0#32) <;> rfl
                                                          apply wp_call_of_spec
                                                          dsimp only [vals, Arg.val]
                                                          apply hAppArgs
                                                          rcases sym_app_ptrs_eq
                                                              (a0 := (rawNodeRec in0 cert
                                                                selfId.toNat).a0)
                                                              (argOff := (rawSymRec in0 cert
                                                                symId).arg_pool_off)
                                                              hlpB.2.2.1 hsymProps.2.2.1
                                                            with ⟨hnaPtr, hsaPtr⟩
                                                          refine ⟨isCertW != 0#32, symIsC,
                                                            in0, cert,
                                                            (rawLocalPoolLit (isCertW != 0#32)
                                                              in0 cert).2.1 / 4 +
                                                              (rawNodeRec in0 cert
                                                                selfId.toNat).a0.toNat + 1,
                                                            (rawSymPoolSlice in0 cert symId).2 / 4 +
                                                              (rawSymRec in0 cert
                                                                symId).arg_pool_off.toNat,
                                                            R, hdag, hsymProps.1, hnaPtr, hsaPtr,
                                                            ?_, ?_, ?_, ?_, hhm.elim,
                                                            fun ra hra01 hra1 => ?_⟩
                                                          · rw [hargCntMod, hnone]
                                                            have := (rawNodeRec in0 cert
                                                              selfId.toNat).a1.isLt; omega
                                                          · rw [hargCntMod, hbufEq]
                                                            have := hlpB.2.2.2.1; omega
                                                          · rw [hargCntMod, ← harEqCnt,
                                                              ← hsymProps.2.1]
                                                            exact hsymProps.2.2.2.2.2.1
                                                          · rw [hargCntMod, hbufEq, ← hsymProps.2.1]
                                                            intro j hj
                                                            rcases rawNodeCtxUpTo_child_spack
                                                                hctx (hpltOk j hj) with ⟨hcB, hcS⟩
                                                            exact ⟨hcB, hcS,
                                                              hsymProps.2.2.2.2.2.2.1 j (by omega)⟩
                                                          · c0_hfast_nobound
                                                            apply hQ ra hra01; intro h1
                                                            have hargsOk := hra1 h1
                                                            rw [hargCntMod, hbufEq,
                                                              ← hsymProps.2.1] at hargsOk
                                                            exact Or.inr ⟨har5, hop1, ha1Ge2,
                                                              ha01Le, hsymLt, harEqCnt, hretSp,
                                                              hpltOk, hargsOk⟩
                            · by_cases hsymP : symId < (probHdrAt in0).toWire.nSyms.toNat
                              · have hdecF : symIsC = false :=
                                  decide_eq_false (Nat.not_le.mpr hsymP)
                                have hmHdr := bytes_focus_probHdr hdag.1.1
                                  (by have := hdag.2.1; omega) (cpcBufs_in0 hhm.elim)
                                have hnyEq : (probHdrAt in0).toWire.nSyms.toNat =
                                    (probHdrAt in0).n_syms.toNat := rfl
                                have hsymP' : (BitVec.ofNat 32 symId).toNat <
                                    (probHdrAt in0).n_syms.toNat := by rwa [hsymMod, ← hnyEq]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    clear hmHdr; apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                    apply hPoolBase
                                    refine ⟨isCertW != 0#32, in0, cert, R, hdag,
                                      fun h => absurd rfl h, hhm.elim, ?_⟩
                                    sym => fsteps; tactic =>
                                      refine ⟨?_, by rw [hdecF]; rfl⟩
                                      unfold rawSymAddr; simp only [hsymP, ↓reduceIte]
                                      rw [BitVec.add_assoc, bv64_hdr_off2_eq, hsymMod]; rfl
                              · have hdecT : symIsC = true :=
                                  decide_eq_true (Nat.le_of_not_lt hsymP)
                                have hisC : (isCertW != 0#32) = true := hsymProps.1 hdecT
                                rcases focus_probHdr_and_certHdr hdag hisC hhm.elim with
                                  ⟨_, Rb2, hmB2⟩
                                have hsub : (BitVec.ofNat 32 symId - (probHdrAt in0).n_syms).toNat =
                                    symId - (probHdrAt in0).toWire.nSyms.toNat := by
                                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                                    rw [hsymMod]; exact Nat.le_of_not_lt hsymP)), hsymMod]; rfl
                                have hnyEq : (probHdrAt in0).toWire.nSyms.toNat =
                                    (probHdrAt in0).n_syms.toNat := rfl
                                have hsymGe' : (probHdrAt in0).n_syms.toNat ≤
                                    (BitVec.ofNat 32 symId).toNat := by
                                  rw [hsymMod, ← hnyEq]; exact Nat.le_of_not_lt hsymP
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    clear hmB2 Rb2; apply wp_call_of_spec
                                    dsimp only [vals, Arg.val]; apply hPoolBase
                                    refine ⟨isCertW != 0#32, in0, cert, R, hdag,
                                      fun _ => hisC, hhm.elim, ?_⟩
                                    sym => fsteps; tactic =>
                                      refine ⟨?_, by rw [hdecT]; rfl⟩
                                      unfold rawSymAddr; simp only [hsymP, ↓reduceIte]
                                      rw [BitVec.add_assoc, bv64_hdr_off2_eq, hsub]; rfl
              · by_cases hw0 : isCertW = 0#32
                · subst hw0; sym => fsteps; tactic => exact ⟨rfl, rfl⟩
                · have hisC : (isCertW != 0#32) = true := bne_iff_ne.mpr hw0
                  clear hmBoth Rboth
                  rcases focus_probHdr_and_certHdr hdag hisC hhm.elim with ⟨hlim, Rb3, hmB3⟩
                  sym => fsteps; tactic =>
                    have hsum : ((probHdrAt in0).n_syms + (certHdrAt cert).n_syms_x).toNat =
                        (probHdrAt in0).toWire.nSyms.toNat +
                          (certHdrAt cert).toWire.nSymsX.toNat := by
                      rw [BitVec.toNat_add]
                      change ((probHdrAt in0).toWire.nSyms.toNat +
                        (certHdrAt cert).toWire.nSymsX.toNat) % 2 ^ 32 = _
                      exact Nat.mod_eq_of_lt (by omega)
                    simp only [rawSymBound, rawLocalPoolLit, hisC, ↓reduceIte]; exact ⟨hsum, rfl⟩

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
  by_cases har5 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 5#32
  · exact cpc_check_node_sym_ref_wp Γ hAddr hSortPk hctx hsortLt har5 hm hQ
  · exact cpc_check_node_sym_app_wp Γ hAddr hSortPk hPoolBase hRd32 hPoolLt hAppArgs
      hctx hsortLt har5 hm hQ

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
      omega
    · have : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≠ 0 := fun h =>
        h0 (BitVec.eq_of_toNat_eq h)
      omega
  have h3Imp : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 3#32 →
      j.toNat < (rawNodeRec in0 cert selfId).a1.toNat ∧
      4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4 +
        (rawNodeRec in0 cert selfId).a0.toNat +
        (rawNodeRec in0 cert selfId).a1.toNat) ≤
        (rawLocalPoolLit isCert in0 cert).1.length := by
    intro h3
    have hjA1 : j.toNat < (rawNodeRec in0 cert selfId).a1.toNat := by
      have hj' := hj; rw [hcnt] at hj'; simpa [h3] using hj'
    rcases hfr.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, _, ha01, _⟩
    · rw [h3] at hc; exact absurd hc (by decide)
    · rw [h3] at hc; exact absurd hc (by decide)
    · rw [h3] at hc; exact absurd hc (by decide)
    · have := hlpB.2.2.2.1
      have ha01' : (rawNodeRec in0 cert selfId).a0.toNat +
          (rawNodeRec in0 cert selfId).a1.toNat ≤ (rawLocalPoolLit isCert in0 cert).2.2.1 := by
        cases isCert <;> exact ha01
      exact ⟨hjA1, by omega⟩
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
  have hhm : CtxBox ((cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_all_children_spack_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hAddr
      refine ⟨isCert, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [i32])
            (fun (cnt, ()) =>
              cnt.toNat =
                if ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 then
                  (rawNodeRec in0 cert selfId.toNat).a1.toNat
                else ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat)
            (fun _jC (cnt, ()) hcnt => ?_)
            (fun _jC _hJC => ?_)
          · clear hmNode Rnode
            apply wp_call_of_spec
            dsimp only [vals, Arg.val]
            apply hPoolBase
            refine ⟨isCert, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne, hhm.elim, ?_⟩
            let nr := rawNodeRec in0 cert selfId.toNat
            let ar := nr.op_ar >>> 16
            let poolBs := (rawLocalPoolLit isCert in0 cert).1
            let poolOff := (rawLocalPoolLit isCert in0 cert).2.1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv_same (ts := [i32])
                  (fun (j, ()) =>
                    j.toNat ≤ cnt.toNat ∧
                    ∀ k < j.toNat,
                      rawNodeSpack in0 cert
                        (rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 k).toNat = wantSp)
                  (fun (j, ()) => cnt.toNat - j.toNat)
                  (fun _j0 _hJ => ?_) (fun _jL (j, ()) ⟨hj_le, hok⟩ _ih => ?_)
                · sym =>
                    fsteps
                    tactic => exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hj_lt : j.toNat < cnt.toNat := by wnf_omega
                        rcases rawOpFramed_step_child hctx hfr hcnt hj_lt with
                          ⟨har1, har3, h3Imp, _, hcidB, hcidS⟩
                        obtain ⟨Rn1, hmN1⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            clear hmN1 Rn1
                            obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                            apply wp_call_of_spec
                            dsimp only [vals, Arg.val]
                            apply hChildAt
                            refine ⟨if isCert then certPtr else in0Ptr, poolBs, poolOff / 4,
                              Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp, hmBuf, ?_⟩
                            clear hmBuf Rbuf
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec
                                dsimp only [vals, Arg.val]
                                apply hNodeSp
                                refine ⟨isCert, in0, cert, R, hdag, hcidB, hcidS, hhm.elim, ?_⟩
                                have hcntMax := cnt.isLt
                                c0_hfast_nogrp_nobound
                                · exact herr0
                                · apply _ih <;> dsimp only
                                  · have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
                                      change (j + 1#32).toNat = j.toNat + 1
                                      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt (by omega)]
                                    rw [hs1]; omega
                                  · have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
                                      change (j + 1#32).toNat = j.toNat + 1
                                      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt (by omega)]
                                    rw [hs1]
                                    refine ⟨by omega, fun k hk => ?_⟩
                                    by_cases hkj : k = j.toNat
                                    · subst hkj; assumption
                                    · exact hok k (by omega)
                    · tactic =>
                        have hj_eq : j.toNat = cnt.toNat := by wnf_omega
                        apply hQ 1#64 (Or.inr rfl)
                        intro _ c hc
                        unfold rawOpChildren at hc
                        dsimp only at hc
                        rw [List.mem_map] at hc
                        rcases hc with ⟨k, hkR, rfl⟩
                        rw [List.mem_range, ← hcnt, ← hj_eq] at hkR
                        exact hok k hkR
          · sym =>
              fsteps
              · tactic =>
                  have h3 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 := by
                    assumption
                  simp [h3]
              · tactic =>
                  have hne3 : ¬ ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 := by
                    assumption
                  simp [hne3]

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
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_sum_bv_children_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hAddr
      refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [i32])
            (fun (cnt, ()) =>
              cnt.toNat =
                if ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 then
                  (rawNodeRec in0 cert selfId.toNat).a1.toNat
                else ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16).toNat)
            (fun _jC (cnt, ()) hcnt => ?_)
            (fun _jC _hJC => ?_)
          · clear hmNode Rnode
            c0_hfast_nogrp_nobound
            · exact herr0
            · have hcntGe2 : 2 ≤ cnt.toNat := by
                have h1 : ¬ cnt.toNat < (2 : Val i32).toNat := by assumption
                rw [show (2 : Val i32).toNat = 2 from rfl] at h1; omega
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hPoolBase
              refine ⟨isCertW != 0#32, in0, cert, R, hdag, fun hne => bne_iff_ne.mpr hne,
                hhm.elim, ?_⟩
              let nr := rawNodeRec in0 cert selfId.toNat
              let ar := nr.op_ar >>> 16
              let poolBs := (rawLocalPoolLit (isCertW != 0#32) in0 cert).1
              let poolOff := (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1
              let wOf (k : Nat) : Nat :=
                (BitVec.setWidth 32 (rawNodeSpack in0 cert
                  (rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 k).toNat)).toNat
              c0_hfast_nogrp_nobound
              refine wp_loop_inv_same (ts := [i64, i32])
                (fun (acc, j, ()) =>
                  j.toNat ≤ cnt.toNat ∧
                  acc.toNat = ((List.range j.toNat).map wOf).sum ∧
                  acc.toNat < maxBvWidth ∧
                  (1 ≤ j.toNat → 1 ≤ acc.toNat) ∧
                  (∀ k < j.toNat,
                    (rawNodeSpack in0 cert
                      (rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 k).toNat >>>
                      32) = 3#64))
                (fun (_, j, ()) => cnt.toNat - j.toNat)
                (fun _j0 _hJ => ?_)
                (fun _jL (acc, j, ()) ⟨hj_le, haccSum, haccLt, haccPos, hbvOk⟩ _ih => ?_)
              · c0_hfast_nogrp_nobound
                apply _hJ
                exact ⟨Nat.zero_le _, rfl, by decide, fun h => absurd h (by decide),
                  fun k hk => absurd hk (Nat.not_lt_zero k)⟩
              · c0_hfast_nogrp_nobound
                · have hj_lt : j.toNat < cnt.toNat := by assumption
                  rcases rawOpFramed_step_child hctx hfr hcnt hj_lt with
                    ⟨har1, har3, h3Imp, _, hcidB, hcidS⟩
                  obtain ⟨Rn1, hmN1⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      clear hmN1 Rn1
                      obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
                      apply wp_call_of_spec
                      dsimp only [vals, Arg.val]
                      apply hChildAt
                      refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr, poolBs, poolOff / 4,
                        Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp, hmBuf, ?_⟩
                      clear hmBuf Rbuf
                      try c0_hstraight
                      apply wp_call_of_spec
                      dsimp only [vals, Arg.val]
                      apply hNodeSp
                      refine ⟨isCertW != 0#32, in0, cert, R, hdag, hcidB, hcidS, hhm.elim, ?_⟩
                      have hcntMax := cnt.isLt
                      c0_hfast_nogrp_nobound
                      all_goals try exact herr0
                      let cidJ := (rawOpChildAt poolBs (poolOff / 4) ar nr.a0 nr.a1 j.toNat).toNat
                      have hbvJ : (rawNodeSpack in0 cert cidJ >>> 32) = 3#64 := by assumption
                      have hwPos : 1 ≤ wOf j.toNat := hctx.2.2.1 _ hcidS hbvJ
                      have hwLt : wOf j.toNat < 2 ^ 32 :=
                        (BitVec.setWidth 32 (rawNodeSpack in0 cert cidJ)).isLt
                      have hmaxV : maxBvWidth = 268435456 := rfl
                      have haddEq :
                          (acc + BitVec.setWidth 64
                            (BitVec.setWidth 32 (rawNodeSpack in0 cert cidJ))).toNat =
                            acc.toNat + wOf j.toNat := by
                        rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat]; omega),
                          bv32_setWidth64_toNat]
                      have hltMax : acc.toNat + wOf j.toNat < maxBvWidth := by
                        have h1 :
                            ¬ (OfNat.ofNat 268435456 : Nat) % 2 ^ 64 ≤
                              (acc.toNat + wOf j.toNat) % 2 ^ 64 := by
                          assumption
                        rw [Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)] at h1
                        rw [hmaxV]
                        exact Nat.lt_of_not_le h1
                      have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
                        change (j + 1#32).toNat = j.toNat + 1
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hsumNext :
                          ((List.range (j.toNat + 1)).map wOf).sum = acc.toNat + wOf j.toNat := by
                        rw [List.range_succ, List.map_append, List.sum_append, ← haccSum]
                        simp
                      apply _ih <;> dsimp only
                      · rw [hs1]; omega
                      · rw [hs1, haddEq]
                        refine ⟨by omega, hsumNext.symm, hltMax, fun _ => by omega, fun k hk => ?_⟩
                        by_cases hkj : k = j.toNat
                        · subst hkj; exact hbvJ
                        · exact hbvOk k (by omega)
                · have hj_eq : j.toNat = cnt.toNat := by omega
                  apply hQ acc
                  intro _
                  have hlenCh :
                      (rawOpChildren poolBs (poolOff / 4) nr).length = cnt.toNat := by
                    unfold rawOpChildren; dsimp only
                    rw [List.length_map, List.length_range, ← hcnt]
                  have hmapCh :
                      ((rawOpChildren poolBs (poolOff / 4) nr).map fun c =>
                        (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat) =
                      (List.range j.toNat).map wOf := by
                    unfold rawOpChildren; dsimp only
                    rw [List.map_map, ← hcnt, ← hj_eq]
                    rfl
                  change 2 ≤ (rawOpChildren poolBs (poolOff / 4) nr).length ∧
                    (∀ c ∈ rawOpChildren poolBs (poolOff / 4) nr,
                      (rawNodeSpack in0 cert c >>> 32) = 3#64) ∧
                    acc.toNat = ((rawOpChildren poolBs (poolOff / 4) nr).map fun c =>
                      (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat).sum ∧
                    1 ≤ acc.toNat ∧ acc.toNat < maxBvWidth
                  refine ⟨by rw [hlenCh]; exact hcntGe2, fun c hc => ?_, ?_,
                    haccPos (by omega), haccLt⟩
                  · unfold rawOpChildren at hc; dsimp only at hc
                    rw [List.mem_map] at hc
                    rcases hc with ⟨k, hkR, rfl⟩
                    rw [List.mem_range, ← hcnt, ← hj_eq] at hkR
                    exact hbvOk k hkR
                  · rw [hmapCh, haccSum]
          · sym =>
              fsteps
              · tactic =>
                  have h3 : ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 := by
                    assumption
                  simp [h3]
              · tactic =>
                  have hne3 : ¬ ((rawNodeRec in0 cert selfId.toNat).op_ar >>> 16) = 3#32 := by
                    assumption
                  simp [hne3]

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
