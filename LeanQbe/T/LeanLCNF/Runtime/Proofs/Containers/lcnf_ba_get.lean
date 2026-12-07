/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_get
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import Kraken.Separation
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ba_get` (`Runtime.Proofs.Containers.lcnf_ba_get`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_get` against `lcnfBaGetSpec`. -/
public theorem lcnf_ba_get_wp (Γ : Env) :
    ∀ xs m Q X, lcnfBaGetSpec xs m Q X → Func.wp Γ lcnf_ba_get_body xs m Q X := by
  intro ⟨_rt, ba, idx, unboxed, ⟨⟩⟩ m Q X ⟨baObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  have hmS := lcnfObjMem_sarray_elim hcanon hm
  have hsz64 := hcanon.arrSize_lt_64
  have hlenEq : baObj.scalarData.length = baObj.arrSize := hcanon.2.2.2.2.2.2.1.symm
  have hszTo : (BitVec.ofNat 64 baObj.arrSize).toNat = baObj.arrSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  dsimp only [Func.wp, lcnf_ba_get_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps_nogrp
    tactic =>
      let iNat :=
        if unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else baObj.scalarData.length
      let iBv : BitVec 64 :=
        if unboxed ≠ 0#64 then idx
        else if (idx &&& 1#64) ≠ 0#64 then idx >>> 1#64
        else BitVec.ofNat 64 baObj.arrSize
      have hiTo : iBv.toNat = iNat := by
        dsimp only [iBv, iNat]
        split
        · simp
        · split <;> simp [hszTo, hlenEq]
      apply wp_join_group (P := fun (xs : Tup Val [i64]) m' => match xs with
        | (iv, PUnit.unit) => m' = m ∧ iv = iBv)
      · intro _ ⟨iv, ⟨⟩⟩ m' ⟨hmEq, hiv⟩
        subst hmEq; subst hiv
        change LeanQbe.T.wp _ _ _ _ _
        by_cases hlt : iNat < baObj.scalarData.length
        · have hmBytes : (bytes (baObj.addr + 24#64) baObj.scalarData ⋆
              (cell64 baObj.addr baObj.header ⋆
                cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
                cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
                region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
                  (baAllocBytes baObj.cap - (24 + baObj.scalarData.length)) ⋆ R)) m' :=
            sep_cast hmS (by ac_rfl)
          have hfit : baObj.scalarData.length ≤ 2 ^ 64 := by
            rw [hlenEq]; exact Nat.le_of_lt hsz64
          sym =>
            fsteps
            tactic =>
              refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _
                (r2_load_bytes_bv hmBytes (by rw [hiTo]; exact hlt) hfit) ?_
              sym =>
                fsteps
                tactic =>
                  have hzext :
                      BitVec.setWidth 64 (BitVec.ofNat 8 baObj.scalarData[iBv.toNat].toNat) =
                      baGetVal baObj.scalarData idx unboxed := by
                    have hlt' : (if unboxed ≠ 0#64 then BitVec.toNat idx
                        else if idx &&& 1#64 ≠ 0#64 then (idx >>> 1).toNat
                        else baObj.scalarData.length) < baObj.scalarData.length := hlt
                    have hiEq : iBv.toNat = (if unboxed ≠ 0#64 then BitVec.toNat idx
                        else if idx &&& 1#64 ≠ 0#64 then (idx >>> 1).toNat
                        else baObj.scalarData.length) := hiTo
                    rw [baGetVal, dite_eq_left hlt']
                    simp only [← hiEq, bv8_zext_setWidth64]
                  rwa [hzext]
        · sym =>
            fsteps
            all_goals tactic =>
              first
              | (have hval0 : (0 : BitVec 64) = baGetVal baObj.scalarData idx unboxed := by
                   have hnlt' : ¬ (if unboxed ≠ 0#64 then BitVec.toNat idx
                       else if idx &&& 1#64 ≠ 0#64 then (idx >>> 1).toNat
                       else baObj.scalarData.length) < baObj.scalarData.length := hlt
                   rw [baGetVal, dite_eq_right hnlt']; rfl
                 rwa [hval0])
              | (exfalso
                 have hlt' : iBv.toNat < baObj.arrSize % 2 ^ 64 := by assumption
                 rw [Nat.mod_eq_of_lt hsz64, hiTo, ← hlenEq] at hlt'; omega)
      · intro Jout hJout
        sym =>
          fsteps
          · tactic =>
              refine ⟨rfl, ?_⟩
              have hu : unboxed ≠ 0#64 := fun h => (by assumption : ¬ unboxed = 0) h
              simp [iBv, hu]
          · tactic =>
              refine ⟨rfl, ?_⟩
              have hu : unboxed = 0#64 := by assumption
              have hi1 : (idx &&& 1#64) ≠ 0#64 := by assumption
              simp [iBv, hu, hi1]
          · tactic =>
              refine ⟨rfl, ?_⟩
              have hu : unboxed = 0#64 := by assumption
              have hi0 : (idx &&& 1#64) = 0#64 := by assumption
              simp [iBv, hu, hi0]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
