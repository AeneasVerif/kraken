/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_push
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_ba
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_ba_push` (`Runtime.Proofs.Containers.lcnf_ba_push`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_push` against `lcnfBaPushSpec`. -/
public theorem lcnf_ba_push_wp (Γ : Env)
    (hr2_ensure_excl_ba : Γ.Has "r2_ensure_excl_ba" r2EnsureExclBaSpec) :
    ∀ xs m Q X, lcnfBaPushSpec xs m Q X → Func.wp Γ lcnf_ba_push_body xs m Q X := by
  intro ⟨rt, ba, b, ⟨⟩⟩ m Q X ⟨st, baObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  have hsz64 := hcanon.arrSize_lt_64
  have hlenEq : baObj.scalarData.length = baObj.arrSize := hcanon.2.2.2.2.2.2.1.symm
  dsimp only [Func.wp, lcnf_ba_push_body]
  change LeanQbe.T.wp _ _ _ _ _
  refine LeanQbe.T.wp_call_of_spec _ _ (hr2_ensure_excl_ba _ _ _ _ ?_)
  dsimp only [r2EnsureExclBaSpec, vals, Tup.map, Arg.val]
  refine ⟨st, baObj, R, rfl, hcanon, hm, ?_⟩
  by_cases hpanic : baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpanic)] at hPost
    have hp1 : (1 : BitVec 64) ≠ 0#64 ∧ baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap :=
      ⟨by decide, hpanic⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp1)]
    exact hPost
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpanic)] at hPost
    have hp1 : ¬ ((1 : BitVec 64) ≠ 0#64 ∧ baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap) :=
      by intro ⟨_, h⟩; exact hpanic h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp1)]
    rcases hPost with ⟨hav, hk⟩
    refine ⟨fun hne => hav (by rcases hne with h1 | ⟨_, hge⟩; exact Or.inl h1; exact Or.inr hge),
      fun r st' m1 hr0 hr8 hpr1 hrem1 hfp1 hltCap hmaxCap hm1 => ?_⟩
    have harsLt : baObj.arrSize < baEnsureCap baObj.arrSize baObj.cap 1#64 := hltCap (by decide)
    let newCap := baEnsureCap baObj.arrSize baObj.cap 1#64
    let rPre := mkBaObj r 1#32 newCap baObj.scalarData
    have hcanPre : BaCanon rPre :=
      mkBaObj_canon hr0 hr8 (by decide) (by rw [hlenEq]; exact Nat.le_of_lt harsLt) hmaxCap
    let oldKeep :=
      if baObj.rc = 1#32 then emp else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
    have hm1' : (lcnfObjMem rPre ⋆ (rtC0Inv rt st' ⋆ oldKeep ⋆ R)) m1 := by
      dsimp only [rPre, newCap, oldKeep]
      rw [show (1 : BitVec 64) = 1#64 from rfl] at hm1
      exact sep_cast hm1 (by ac_rfl)
    have hm1S := lcnfObjMem_sarray_elim hcanPre hm1'
    have hAddrPre : rPre.addr = r := rfl
    have hSizePre : rPre.arrSize = baObj.arrSize := by simp [rPre, mkBaObj, hlenEq]
    have hCapPre : rPre.cap = newCap := rfl
    have hDataPre : rPre.scalarData = baObj.scalarData := rfl
    rw [hAddrPre, hSizePre, hCapPre, hDataPre] at hm1S
    change LeanQbe.T.wp _ _ _ _ _
    have hremPos : 0 < baAllocBytes newCap - (24 + baObj.scalarData.length) := by
      rw [show (1 : BitVec 64) = 1#64 from rfl] at *
      have := baAllocBytes_ge newCap; unfold baAllocBytes align8 at *; rw [hlenEq]; omega
    have hremFit : baAllocBytes newCap - (24 + baObj.scalarData.length) ≤ 2 ^ 64 := by
      rw [show (1 : BitVec 64) = 1#64 from rfl] at *
      unfold baMaxCap at hmaxCap; unfold baAllocBytes align8; omega
    have hmReg : (region (r + BitVec.ofNat 64 (24 + baObj.scalarData.length))
          (baAllocBytes newCap - (24 + baObj.scalarData.length)) ⋆
        (cell64 r rPre.header ⋆
          cell64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
          cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
          bytes (r + 24#64) baObj.scalarData ⋆
          rtC0Inv rt st' ⋆ oldKeep ⋆ R)) m1 :=
      sep_cast hm1S (by ac_rfl)
    have hstB := region_pop_store_byte (BitVec.truncate 8 b) hremPos hremFit hmReg
    have hptrEq : r + 24#64 + BitVec.ofNat 64 baObj.arrSize =
        r + BitVec.ofNat 64 (24 + baObj.scalarData.length) := by
      rw [← hlenEq, ptr_add_nat_r2]
    rw [← hptrEq] at hstB
    clear hm1 hm1' hmReg hptrEq
    sym =>
      fsteps
      tactic =>
        have hm2 := hstB.2
        have hmCell8 : (cell64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
            (cell64 r rPre.header ⋆
              cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
              bytes (r + 24#64) baObj.scalarData ⋆
              bytes (r + 24#64 + BitVec.ofNat 64 baObj.arrSize)
                [UInt8.ofNat (BitVec.truncate 8 b).toNat] ⋆
              region (r + 24#64 + BitVec.ofNat 64 baObj.arrSize + 1#64)
                (baAllocBytes newCap - (24 + baObj.scalarData.length) - 1) ⋆
              rtC0Inv rt st' ⋆ oldKeep ⋆ R)) _ := sep_cast hm2 (by ac_rfl)
        have hstSz := store_cell64 (BitVec.ofNat 64 baObj.arrSize + 1#64) hmCell8
        have hm3 := hstSz.2
        let newData := baObj.scalarData ++ [UInt8.ofNat b.toNat]
        let rObj := mkBaObj r 1#32 newCap newData
        have hlenNew : newData.length = baObj.arrSize + 1 := by simp [newData, hlenEq]
        have hcanNew : BaCanon rObj :=
          mkBaObj_canon hr0 hr8 (by decide) (by rw [hlenNew]; exact harsLt)
            (by rw [show (1 : BitVec 64) = 1#64 from rfl] at hmaxCap; exact hmaxCap)
        have hm3Obj : (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R)
            (storeMem (storeMem m1 i8 (r + 24#64 + BitVec.ofNat 64 baObj.arrSize)
                (BitVec.truncate 8 b))
              i64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize + 1#64)) := by
          rw [uint8_ofNat_truncate8] at hm3
          have hlenApp :
              baObj.scalarData.length + [UInt8.ofNat b.toNat].length ≤ 2 ^ 64 := by
            rw [show (1 : BitVec 64) = 1#64 from rfl] at hmaxCap
            rw [hlenEq]; simp; unfold baMaxCap at hmaxCap; omega
          have hbytes : bytes (r + 24#64) baObj.scalarData ⋆
              bytes (r + 24#64 + BitVec.ofNat 64 baObj.arrSize) [UInt8.ofNat b.toNat] =
              bytes (r + 24#64) newData := by
            rw [← hlenEq, ← bytes_append (r + 24#64) baObj.scalarData
              [UInt8.ofNat b.toNat] hlenApp]
          have hszInc :
              BitVec.ofNat 64 baObj.arrSize + 1#64 = BitVec.ofNat 64 newData.length := by
            rw [hlenNew, ← BitVec.ofNat_add]
          have hregLen : baAllocBytes newCap - (24 + baObj.scalarData.length) - 1 =
              baAllocBytes newCap - 24 - newData.length := by rw [hlenNew, hlenEq]; omega
          have hrHdr : rPre.header = baHeaderWord :=
            mkBaObj_header r newCap baObj.scalarData
          have hm3' : (cell64 r baHeaderWord ⋆
              cell64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize + 1#64) ⋆
              cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
              (bytes (r + 24#64) baObj.scalarData ⋆
                bytes (r + 24#64 + BitVec.ofNat 64 baObj.arrSize)
                  [UInt8.ofNat b.toNat]) ⋆
              region (r + 24#64 + (BitVec.ofNat 64 baObj.arrSize + 1#64))
                (baAllocBytes newCap - (24 + baObj.scalarData.length) - 1) ⋆
              (rtC0Inv rt st' ⋆ oldKeep ⋆ R))
              (storeMem (storeMem m1 i8 (r + 24#64 + BitVec.ofNat 64 baObj.arrSize)
                  (BitVec.truncate 8 b))
                i64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize + 1#64)) := by
            rw [← hrHdr]
            have hm3a := sep_cast hm3 (by ac_rfl :
              (cell64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize + 1#64) ⋆
                (cell64 r rPre.header ⋆
                  cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                  bytes (r + 24#64) baObj.scalarData ⋆
                  bytes (r + 24#64 + BitVec.ofNat 64 baObj.arrSize)
                    [UInt8.ofNat b.toNat] ⋆
                  region (r + 24#64 + BitVec.ofNat 64 baObj.arrSize + 1#64)
                    (baAllocBytes newCap - (24 + baObj.scalarData.length) - 1) ⋆
                  rtC0Inv rt st' ⋆ oldKeep ⋆ R)) =
              (cell64 r rPre.header ⋆
                cell64 (r + 8#64) (BitVec.ofNat 64 baObj.arrSize + 1#64) ⋆
                cell64 (r + 16#64) (BitVec.ofNat 64 newCap) ⋆
                (bytes (r + 24#64) baObj.scalarData ⋆
                  bytes (r + 24#64 + BitVec.ofNat 64 baObj.arrSize)
                    [UInt8.ofNat b.toNat]) ⋆
                region (r + 24#64 + BitVec.ofNat 64 baObj.arrSize + 1#64)
                  (baAllocBytes newCap - (24 + baObj.scalarData.length) - 1) ⋆
                (rtC0Inv rt st' ⋆ oldKeep ⋆ R)))
            rw [BitVec.add_assoc (r + 24#64)] at hm3a
            exact hm3a
          rw [hszInc, hbytes, hregLen] at hm3'
          have hm3ObjMem := mkBaObj_mem_of_parts hm3'
          rw [← hszInc] at hm3ObjMem
          exact sep_cast hm3ObjMem (by ac_rfl)
        change Q (r, ()) (Mem.storeInt
          (Mem.storeInt m1 (r + 24#64 + BitVec.ofNat 64 baObj.arrSize) 1
            (BitVec.setWidth 8 b).toInt)
          (r + 8#64) 8 (BitVec.ofNat 64 baObj.arrSize + 1#64).toInt)
        rw [← FC.C0Stepper.storeMem_bits_eq (n := 64) (k := 8) rfl,
          ← FC.C0Stepper.storeMem_bits_eq (n := 8) (k := 1) rfl]
        exact hk r st' _ hr0 hr8 hpr1 hrem1 (fun h1 hlt => hfp1 h1 (Or.inr hlt)) hcanNew hm3Obj

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
