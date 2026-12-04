/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_array
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers.L3bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `r2_alloc_array` (`Runtime.Proofs.Containers.r2_alloc_array`)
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
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `r2_alloc_array` against `r2AllocArraySpec`. -/
public theorem r2_alloc_array_wp (Γ : Env)
    (halloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, r2AllocArraySpec xs m Q X → Func.wp Γ r2_alloc_array_body xs m Q X := by
  intro ⟨rt, size, cap, ⟨⟩⟩ m Q X hSpec
  dsimp only [Func.wp, r2_alloc_array_body, r2AllocArraySpec] at hSpec ⊢
  by_cases hvalid : size.toNat ≤ cap.toNat ∧ cap.toNat ≤ arrMaxCap
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)] at hSpec
    rcases hSpec with ⟨st, R, hav, hm, hk⟩
    have hcapMax : cap.toNat ≤ 33554428 := by unfold arrMaxCap at hvalid; exact hvalid.2
    obtain ⟨hszEq, hszLe⟩ := arr_allocBytes_fit hvalid.2
    have hid : align8 (arrAllocBytes cap.toNat) = arrAllocBytes cap.toNat :=
      arr_align8_allocBytes cap.toNat
    sym =>
      fsteps
      ftactic =>
        refine wp_call_of_spec _ _ (halloc _ _ _ _ ?_)
        dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
        rw [show (24 + 8 * cap : BitVec 64) = (24 : BitVec 64) + 8#64 * cap from rfl, hszEq]
        refine ⟨st, R, hszLe, ?_, ?_, ?_, hm, ?_⟩
        · rw [hid]; unfold rtMinObjBytes arrAllocBytes; omega
        · rw [hid]; unfold rtMaxObjBytes; omega
        · rwa [hid]
        · intro p st' m1 hp0 hp8 hpr hrem hrem2 hm1
          rw [hid] at hm1 hrem2
          have hm1' : (region p (arrAllocBytes cap.toNat) ⋆ (rtC0Inv rt st' ⋆ R)) m1 :=
            sep_cast hm1 (by ac_rfl)
          have hge24 : 24 ≤ arrAllocBytes cap.toNat := by unfold arrAllocBytes; omega
          have hfit24 : arrAllocBytes cap.toNat ≤ 2 ^ 64 := by omega
          refine headerStores_wp (hdr := arrHeaderWord) (p := p) hge24 hfit24 hm1' fun m4 hm4 => ?_
          have hremEq : arrAllocBytes cap.toNat - 24 = 8 * cap.toNat := by
            unfold arrAllocBytes; omega
          rw [hremEq] at hm4
          exact hk p st' m4 hp0 hp8 hpr hrem hrem2 (sep_cast hm4 (by ac_rfl))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvalid)] at hSpec
    sym =>
      fsteps
      all_goals tactic =>
        first
        | exact hSpec
        | (have h1 : ¬ 33554428 < cap.toNat := by assumption
           have h2 : ¬ cap.toNat < size.toNat := by assumption
           unfold arrMaxCap at hvalid; omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
