/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_sarray
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `r2_alloc_sarray` (`Runtime.Proofs.Containers.r2_alloc_sarray`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `r2_alloc_sarray` against `r2AllocSarraySpec`. -/
public theorem r2_alloc_sarray_wp (Γ : Env)
    (hlcnf_alloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec) :
    ∀ xs m Q X, r2AllocSarraySpec xs m Q X → Func.wp Γ r2_alloc_sarray_body xs m Q X := by
  intro ⟨rt, size, cap, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2_alloc_sarray_body, r2AllocSarraySpec] at hPre ⊢
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hvalid : size.toNat ≤ cap.toNat ∧ cap.toNat ≤ baMaxCap
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid)] at hPre
    rcases hPre with ⟨st, R, hav, hm, hk⟩
    sym =>
      fsteps
      · tactic =>
          exfalso
          have hc : 268435416 < cap.toNat := by assumption
          unfold baMaxCap at hvalid; omega
      · tactic =>
          have hszEq : ((24 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat =
              baAllocBytes cap.toNat := ba_sz_mask_toNat cap hvalid.2
          have hszLe : ((24 + cap + 7 &&& 18446744073709551608 : BitVec 64)).toNat ≤ 268435448 := by
            rw [hszEq]; unfold baAllocBytes align8 baMaxCap at *; omega
          refine LeanQbe.T.wp_call_of_spec _ _ (hlcnf_alloc _ _ _ _ ?_)
          dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
          have hid : align8 (baAllocBytes cap.toNat) = baAllocBytes cap.toNat :=
            align8_idemp (24 + cap.toNat)
          rw [hszEq, hid]
          refine ⟨st, R, by rw [← hszEq]; exact hszLe, ?_, ?_, hav, hm,
            fun p st' m1 hp0 hp8 hpr hrem hrem2 hm1 => ?_⟩
          · have := baAllocBytes_ge cap.toNat; unfold rtMinObjBytes; omega
          · unfold baAllocBytes align8 rtMaxObjBytes baMaxCap at *; omega
          · have hm1' : (region p (baAllocBytes cap.toNat) ⋆ (rtC0Inv rt st' ⋆ R)) m1 :=
              sep_cast hm1 (by ac_rfl)
            have hge24 : 24 ≤ baAllocBytes cap.toNat := by
              have := baAllocBytes_ge cap.toNat; omega
            have hfit24 : baAllocBytes cap.toNat ≤ 2 ^ 64 := by
              unfold baAllocBytes align8 baMaxCap at *; omega
            change LeanQbe.T.wp _ _ _ _ _
            refine headerStores_wp (hdr := baHeaderWord) (p := p) hge24 hfit24 hm1'
              fun m4 hm4 => ?_
            exact hk p st' m4 hp0 hp8 hpr hrem hrem2 (sep_cast hm4 (by ac_rfl))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvalid)] at hPre
    sym =>
      fsteps
      all_goals tactic =>
        first
        | exact hPre
        | (exfalso
           have h1 : ¬ 268435416 < cap.toNat := by assumption
           have h2 : ¬ cap.toNat < size.toNat := by assumption
           unfold baMaxCap at hvalid; omega)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
