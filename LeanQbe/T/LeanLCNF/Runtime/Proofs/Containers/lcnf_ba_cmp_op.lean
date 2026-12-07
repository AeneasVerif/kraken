/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_cmp_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_cmp_byte_slices
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_ba_cmp_op` (`Runtime.Proofs.Containers.lcnf_ba_cmp_op`)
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

/-- `Γ`-parametric WP soundness proof for `lcnf_ba_cmp_op` against `lcnfBaCmpOpSpec`. -/
public theorem lcnf_ba_cmp_op_wp (Γ : Env)
    (hr2_cmp_byte_slices : Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec) :
    ∀ xs m Q X, lcnfBaCmpOpSpec xs m Q X → Func.wp Γ lcnf_ba_cmp_op_body xs m Q X := by
  intro ⟨_rt, op, a, b, ⟨⟩⟩ m Q X ⟨aObj, bObj, RA, RB, ha, hb, hca, hcb, hma, hmb, hPost⟩
  subst ha hb
  dsimp only [Func.wp, lcnf_ba_cmp_op_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hab : aObj.addr = bObj.addr
  · sym =>
      fsteps
      all_goals tactic =>
        first
        | (have hop0 : op = 0#64 := by assumption
           simpa [baCmpOpVal, hab, hop0] using hPost)
        | (have hop0 : op ≠ 0#64 := by assumption
           have hop1 : op = 1#64 := by assumption
           simpa [baCmpOpVal, hab, hop0, hop1] using hPost)
        | (have hop0 : op ≠ 0#64 := by assumption
           have hop1 : op ≠ 1#64 := by assumption
           simpa [baCmpOpVal, hab, hop0, hop1] using hPost)
  · have hlenA : aObj.scalarData.length = aObj.arrSize := hca.2.2.2.2.2.2.1.symm
    have hlenB : bObj.scalarData.length = bObj.arrSize := hcb.2.2.2.2.2.2.1.symm
    have hsa64 := hca.arrSize_lt_64
    have hsb64 := hcb.arrSize_lt_64
    have hlaTo : (BitVec.ofNat 64 aObj.arrSize).toNat = aObj.scalarData.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsa64, hlenA]
    have hlbTo : (BitVec.ofNat 64 bObj.arrSize).toNat = bObj.scalarData.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb64, hlenB]
    sym =>
      fsteps_nogrp
      tactic =>
          refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (ba_load_sz hca hma) ?_
          sym =>
            fsteps_nogrp
            tactic =>
              refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ _ _ (ba_load_sz hcb hmb) ?_
              apply wp_join_group
                (P := fun _ m' => m' = m ∧
                  (op = 0#64 → aObj.scalarData.length = bObj.scalarData.length))
              · intro _ ⟨⟩ m' ⟨hmEq, hlenEq0⟩
                subst hmEq
                change LeanQbe.T.wp _ _ _ _ _
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine LeanQbe.T.wp_call_of_spec _ _ (hr2_cmp_byte_slices _ _ _ _ ?_)
                    dsimp only [r2CmpByteSlicesSpec, vals, Tup.map, Arg.val]
                    have hmA' : (bytes (aObj.addr + 24#64) aObj.scalarData ⋆
                        (cell64 aObj.addr aObj.header ⋆
                          cell64 (aObj.addr + 8#64) (BitVec.ofNat 64 aObj.arrSize) ⋆
                          cell64 (aObj.addr + 16#64) (BitVec.ofNat 64 aObj.cap) ⋆
                          region (aObj.addr + BitVec.ofNat 64 (24 + aObj.scalarData.length))
                            (baAllocBytes aObj.cap - (24 + aObj.scalarData.length)) ⋆ RA)) m' :=
                      sep_cast (lcnfObjMem_sarray_elim hca (R := RA) hma) (by ac_rfl)
                    have hmB' : (bytes (bObj.addr + 24#64) bObj.scalarData ⋆
                        (cell64 bObj.addr bObj.header ⋆
                          cell64 (bObj.addr + 8#64) (BitVec.ofNat 64 bObj.arrSize) ⋆
                          cell64 (bObj.addr + 16#64) (BitVec.ofNat 64 bObj.cap) ⋆
                          region (bObj.addr + BitVec.ofNat 64 (24 + bObj.scalarData.length))
                            (baAllocBytes bObj.cap - (24 + bObj.scalarData.length)) ⋆ RB)) m' :=
                      sep_cast (lcnfObjMem_sarray_elim hcb (R := RB) hmb) (by ac_rfl)
                    refine ⟨aObj.scalarData, bObj.scalarData, _, _, hlaTo.symm, hlbTo.symm,
                      hmA', hmB', ?_⟩
                    sym =>
                      fsteps
                      all_goals tactic =>
                        first
                        | (have hop0 : op = 0#64 := by assumption
                           have hcmp : cmpByteSlices aObj.scalarData bObj.scalarData = 1#64 :=
                             by assumption
                           simpa [baCmpOpVal, hab, hop0, hlenEq0 hop0, hcmp] using hPost)
                        | (have hop0 : op = 0#64 := by assumption
                           have hcmp : cmpByteSlices aObj.scalarData bObj.scalarData ≠ 1#64 :=
                             by assumption
                           simpa [baCmpOpVal, hab, hop0, hcmp] using hPost)
                        | (have hop0 : op ≠ 0#64 := by assumption
                           have hop1 : op = 1#64 := by assumption
                           have hcmp : cmpByteSlices aObj.scalarData bObj.scalarData = 0#64 :=
                             by assumption
                           simpa [baCmpOpVal, hab, hop0, hop1, hcmp] using hPost)
                        | (have hop0 : op ≠ 0#64 := by assumption
                           have hop1 : op = 1#64 := by assumption
                           have hcmp : cmpByteSlices aObj.scalarData bObj.scalarData ≠ 0#64 :=
                             by assumption
                           simpa [baCmpOpVal, hab, hop0, hop1, hcmp] using hPost)
                        | (have hop0 : op ≠ 0#64 := by assumption
                           have hop1 : op ≠ 1#64 := by assumption
                           simpa [baCmpOpVal, hab, hop0, hop1] using hPost)
              · intro J hJ
                sym =>
                  fsteps
                  · tactic =>
                      have hop0 : op = 0#64 := by assumption
                      have hneLen : BitVec.ofNat 64 aObj.arrSize ≠ BitVec.ofNat 64 bObj.arrSize :=
                        by assumption
                      have hneNat : aObj.scalarData.length ≠ bObj.scalarData.length := by
                        intro h
                        apply hneLen
                        rw [← hlenA, ← hlenB, h]
                      simpa [baCmpOpVal, hab, hop0, hneNat] using hPost
                  · tactic =>
                      have hop0 : op = 0#64 := by assumption
                      have heqLen : BitVec.ofNat 64 aObj.arrSize = BitVec.ofNat 64 bObj.arrSize :=
                        by assumption
                      have hnat : aObj.scalarData.length = bObj.scalarData.length := by
                        have := congrArg BitVec.toNat heqLen
                        rwa [hlaTo, hlbTo] at this
                      exact ⟨rfl, fun _ => hnat⟩
                  · tactic => exact ⟨rfl, fun h0 => absurd h0 (by assumption)⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
