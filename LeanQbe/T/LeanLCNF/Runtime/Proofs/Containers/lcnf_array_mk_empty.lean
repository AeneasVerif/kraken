/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_mk_empty
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_array
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_array_mk_empty` (`Runtime.Proofs.Containers.lcnf_array_mk_empty`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_array_mk_empty` against `lcnfArrayMkEmptySpec`. -/
public theorem lcnf_array_mk_empty_wp (Γ : Env)
    (halloc : Γ.Has "r2_alloc_array" r2AllocArraySpec) :
    ∀ xs m Q X,
      lcnfArrayMkEmptySpec xs m Q X → Func.wp Γ lcnf_array_mk_empty_body xs m Q X := by
  intro ⟨rt, cap, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, lcnf_array_mk_empty_body, lcnfArrayMkEmptySpec] at hSpec ⊢
  let c64 : BitVec 64 := if (cap &&& 1#64) ≠ 0#64 then cap >>> 1#64 else 0#64
  apply wp_join_group (P := fun (xs : Tup Val [i64]) m' => match xs with
    | (x, PUnit.unit) => m' = m ∧ x = c64)
  · intro _ ⟨x, ⟨⟩⟩ m' ⟨rfl, hx⟩
    subst hx
    have hcEq : c64.toNat = if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0 := by
      dsimp only [c64]; split <;> simp
    by_cases hvalid : (if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0) ≤ arrMaxCap
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)] at hSpec
      rcases hSpec with ⟨st, R, hav, hm, hk⟩
      refine wp_call_of_spec _ _ (halloc _ _ _ _ ?_)
      dsimp only [r2AllocArraySpec, vals, Tup.map, Arg.val]
      have h0c : (0 : BitVec 64).toNat ≤ c64.toNat ∧ c64.toNat ≤ arrMaxCap := by
        rw [hcEq]; exact ⟨Nat.zero_le _, hvalid⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0c)]
      refine ⟨st, R, by rw [hcEq]; exact hav, hm, fun p st' m1 hp0 hp8 hpr hrem _ hm1 => ?_⟩
      sym =>
        fsteps
        tactic =>
          let cNat := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
          have hmObj : (rtC0Inv rt st' ⋆ lcnfObjMem (mkArrObj p 1#32 cNat []) ⋆ R) m1 := by
            have hpParts : (cell64 p (mkArrObj p 1#32 cNat []).header ⋆
                cell64 (p + 8#64) (BitVec.ofNat 64 ([] : List (BitVec 64)).length) ⋆
                cell64 (p + 16#64) (BitVec.ofNat 64 cNat) ⋆
                array64 (p + 24#64) [] ⋆
                region (p + BitVec.ofNat 64 (24 + 8 * ([] : List (BitVec 64)).length))
                  (8 * (cNat - ([] : List (BitVec 64)).length)) ⋆
                (rtC0Inv rt st' ⋆ R)) m1 := by
              rw [mkArrObj_header, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
                array64_nil, Std.ExtHashMap.sep_emp]
              dsimp only [cNat]
              rw [← hcEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              rw [show (0#64 : BitVec 64) = (0 : BitVec 64) from rfl]
              rw [show (BitVec.ofNat 64 24 : BitVec 64) = 24#64 from rfl]
              exact sep_cast hm1 (by ac_rfl)
            exact sep_cast (mkArrObj_mem_of_parts hpParts) (by ac_rfl)
          have hcan : ArrCanon (mkArrObj p 1#32 cNat []) :=
            mkArrObj_canon hp0 hp8 (by decide) (by simp) hvalid
          exact hk p st' m1 hp0 hp8 hpr hrem hcan hmObj
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hvalid)] at hSpec
      refine wp_call_of_spec _ _ (halloc _ _ _ _ ?_)
      dsimp only [r2AllocArraySpec, vals, Tup.map, Arg.val]
      have hnot : ¬ ((0 : BitVec 64).toNat ≤ c64.toNat ∧ c64.toNat ≤ arrMaxCap) := by
        rw [hcEq]; intro ⟨_, hle⟩; exact hvalid hle
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      exact hSpec
  · intro J hJ
    sym =>
      fsteps
      · tactic =>
          refine ⟨rfl, ?_⟩
          dsimp only [c64]
          have hne : (cap &&& 1#64) ≠ 0#64 := by assumption
          simp [hne]
      · tactic =>
          refine ⟨rfl, ?_⟩
          dsimp only [c64]
          have heq : (cap &&& 1#64) = 0#64 := by assumption
          simp [heq]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
