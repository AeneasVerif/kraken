/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_set
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_ba
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_ba_set` (`Runtime.Proofs.Containers.lcnf_ba_set`)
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

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_set` against `lcnfBaSetSpec`. -/
public theorem lcnf_ba_set_wp (Γ : Env)
    (hr2_ensure_excl_ba : Γ.Has "r2_ensure_excl_ba" r2EnsureExclBaSpec) :
    ∀ xs m Q X, lcnfBaSetSpec xs m Q X → Func.wp Γ lcnf_ba_set_body xs m Q X := by
  intro ⟨rt, ba, idx, b, unboxed, ⟨⟩⟩ m Q X ⟨st, baObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  have hsz64 := hcanon.arrSize_lt_64
  have hlenEq : baObj.scalarData.length = baObj.arrSize := hcanon.2.2.2.2.2.2.1.symm
  have hszTo : (BitVec.ofNat 64 baObj.arrSize).toNat = baObj.arrSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  dsimp only [Func.wp, lcnf_ba_set_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym =>
    fsteps_nogrp
    tactic =>
      refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (ba_load_sz_mid hcanon hm) ?_
      let iNat :=
        if unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else baObj.arrSize
      let iBv : BitVec 64 :=
        if unboxed ≠ 0#64 then idx
        else if (idx &&& 1#64) ≠ 0#64 then idx >>> 1#64
        else BitVec.ofNat 64 baObj.arrSize
      have hiTo : iBv.toNat = iNat := by
        dsimp only [iBv, iNat]
        split
        · simp
        · split <;> simp [hszTo]
      apply wp_join_group (P := fun (xs : Tup Val [i64]) m' => match xs with
        | (iv, PUnit.unit) => m' = m ∧ iv = iBv)
      · intro _ ⟨iv, ⟨⟩⟩ m' ⟨hmEq, hiv⟩
        subst hmEq; subst hiv
        change LeanQbe.T.wp _ _ _ _ _
        by_cases hoob : iNat ≥ baObj.arrSize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hoob)] at hPost
          sym =>
            fsteps
            all_goals tactic =>
              first
              | exact hPost
              | (exfalso
                 have hlt' : iBv.toNat < baObj.arrSize % 2 ^ 64 := by assumption
                 rw [Nat.mod_eq_of_lt hsz64, hiTo] at hlt'; omega)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hoob)] at hPost
          rcases hPost with ⟨hav, hk⟩
          have hlt : iNat < baObj.scalarData.length := by rw [hlenEq]; omega
          sym =>
            fsteps
            tactic =>
              refine LeanQbe.T.wp_call_of_spec _ _ (hr2_ensure_excl_ba _ _ _ _ ?_)
              dsimp only [r2EnsureExclBaSpec, vals, Tup.map, Arg.val]
              refine ⟨st, baObj, R, rfl, hcanon, hm, ?_⟩
              have hnp : ¬ ((0 : BitVec 64) ≠ 0#64 ∧ baObj.cap ≤ baObj.arrSize ∧
                  baMaxCap ≤ baObj.cap) := by simp
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)]
              have hcapEq : baEnsureCap baObj.arrSize baObj.cap (0 : BitVec 64) =
                  baObj.cap := by
                simp [baEnsureCap]
              rw [hcapEq]
              refine ⟨fun hne => hav (by
                rcases hne with h1 | ⟨h0, _⟩
                · exact h1
                · exact absurd rfl h0), ?_⟩
              intro r st' m1 hr0 hr8 hpr1 hrem1 hfp1 _ _ hm1
              change LeanQbe.T.wp _ _ _ _ _
              let oldKeep :=
                if baObj.rc = 1#32 then emp
                else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
              let rPre := mkBaObj r 1#32 baObj.cap baObj.scalarData
              have hcanPre : BaCanon rPre :=
                mkBaObj_canon hr0 hr8 (by decide)
                  (by rw [hlenEq]; exact hcanon.2.2.2.2.2.2.2.1) hcanon.2.2.2.2.2.2.2.2
              have hm1' : (lcnfObjMem rPre ⋆ (rtC0Inv rt st' ⋆ oldKeep ⋆ R)) m1 := by
                dsimp only [rPre, oldKeep]
                exact sep_cast hm1 (by ac_rfl)
              have hm1S := lcnfObjMem_sarray_elim hcanPre hm1'
              have hmBytes : (bytes (r + 24#64) baObj.scalarData ⋆
                  (cell64 r rPre.header ⋆
                    cell64 (r + 8#64) (BitVec.ofNat 64 rPre.arrSize) ⋆
                    cell64 (r + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
                    region (r + BitVec.ofNat 64 (24 + baObj.scalarData.length))
                      (baAllocBytes baObj.cap - (24 + baObj.scalarData.length)) ⋆
                    rtC0Inv rt st' ⋆ oldKeep ⋆ R)) m1 := sep_cast hm1S (by ac_rfl)
              have hfit : baObj.scalarData.length ≤ 2 ^ 64 := by
                rw [hlenEq]; exact Nat.le_of_lt hsz64
              sym =>
                fsteps
                tactic =>
                  have hst := store_bytes_at_bv (BitVec.truncate 8 b)
                    (by rw [hiTo]; exact hlt) hfit hmBytes
                  have hm2 := hst.2
                  rw [hiTo, uint8_ofNat_truncate8] at hm2
                  let newData := baObj.scalarData.set iNat (UInt8.ofNat b.toNat)
                  let rObj := mkBaObj r 1#32 baObj.cap newData
                  have hlenNew : newData.length = baObj.scalarData.length := by simp [newData]
                  have hcanNew : BaCanon rObj :=
                    mkBaObj_canon hr0 hr8 (by decide)
                      (by rw [hlenNew, hlenEq]; exact hcanon.2.2.2.2.2.2.2.1)
                      hcanon.2.2.2.2.2.2.2.2
                  have hm2Obj : (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R)
                      (storeMem m1 i8 (r + 24#64 + iBv) (BitVec.truncate 8 b)) := by
                    have hrPre : rPre.arrSize = newData.length := by
                      simp [rPre, mkBaObj, hlenNew]
                    have hrHdr : rPre.header = baHeaderWord :=
                      mkBaObj_header r baObj.cap baObj.scalarData
                    rw [hrPre, hrHdr, ← hlenNew] at hm2
                    have hparts : (cell64 r baHeaderWord ⋆
                        cell64 (r + 8#64) (BitVec.ofNat 64 newData.length) ⋆
                        cell64 (r + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
                        bytes (r + 24#64) newData ⋆
                        region (r + 24#64 + BitVec.ofNat 64 newData.length)
                          (baAllocBytes baObj.cap - 24 - newData.length) ⋆
                        (rtC0Inv rt st' ⋆ oldKeep ⋆ R))
                        (storeMem m1 i8 (r + 24#64 + iBv) (BitVec.truncate 8 b)) := by
                      rw [ptr_add_nat_r2, show baAllocBytes baObj.cap - 24 - newData.length =
                        baAllocBytes baObj.cap - (24 + newData.length) by omega]
                      exact sep_cast hm2 (by ac_rfl)
                    exact sep_cast (mkBaObj_mem_of_parts hparts) (by ac_rfl)
                  change Q (r, ()) (Mem.storeInt m1 (r + 24#64 + iBv) 1 (BitVec.setWidth 8 b).toInt)
                  rw [← FC.C0Stepper.storeMem_bits_eq (n := 8) (k := 1) rfl]
                  exact hk r st' _ hr0 hr8 hpr1 hrem1 (fun h1 => hfp1 h1 (Or.inl rfl))
                    hcanNew hm2Obj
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
