/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_elim_delta_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_max_u64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proof of `kissat_elim_delta_ticks` (`Proofs.Limits.kissat_elim_delta_ticks`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits

public theorem kissat_elim_delta_ticks_wp (Γ : Env)
    (hMax : Γ.Has "kissat_max_u64" maxU64Spec) :
    ∀ a m Q X, elimDeltaTicksSpec a m Q X →
      Func.wp Γ kissat_elim_delta_ticks_body a m Q X := by
  intro (hp, initial, ()) m Q X ⟨h, R, hm, hQ⟩
  unfold Func.wp kissat_elim_delta_ticks_body
  sym =>
    fsteps
    · ftactic => (
        c0_hcall hMax
        dsimp only [maxU64Spec]
        have hi : initial = true := by assumption
        simpa [elimDeltaTicksVal, hi] using hQ)
    · ftactic => (
        c0_hcall hMax
        dsimp only [maxU64Spec]
        have hi : initial = false := by assumption
        have hlt : h.fwd_str_cnt.toNat < h.search_ticks.toNat := by assumption
        simpa [elimDeltaTicksVal, hi, BitVec.lt_def, hlt] using hQ)
    · ftactic => (
        c0_hcall hMax
        dsimp only [maxU64Spec]
        have hi : initial = true := by assumption
        simpa [elimDeltaTicksVal, hi] using hQ)
    · ftactic => (
        c0_hcall hMax
        dsimp only [maxU64Spec]
        have hi : initial = false := by assumption
        have hle : ¬ h.fwd_str_cnt.toNat < h.search_ticks.toNat := by assumption
        simpa [elimDeltaTicksVal, hi, BitVec.lt_def, hle] using hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Limits
