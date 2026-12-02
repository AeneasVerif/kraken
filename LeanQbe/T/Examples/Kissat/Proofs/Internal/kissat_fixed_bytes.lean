/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_fixed_bytes` (`Proofs.Internal.kissat_fixed_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Internal LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

/-- WP soundness proof for `kissat_fixed_bytes`. -/
public theorem kissat_fixed_bytes_wp (Γ : Env) :
    ∀ a m Q X, kissatFixedBytesSpec a m Q X →
      Func.wp Γ kissat_fixed_bytes_body a m Q X := by
  rintro ⟨max_v, ⟨⟩⟩ m Q X ⟨hmax, hQ⟩
  unfold dimacsBound at hmax
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (md, ()) m0 => m0 = m ∧ md = BitVec.ofNat 64 (fullMinDepthOf max_v.toNat)) ?_ ?_
      · rintro _ ⟨md, ⟨⟩⟩ m0 ⟨rfl, rfl⟩
        sym =>
          fsteps
          ftactic =>
            refine Eq.mpr (congrArg (fun v => Q (v, ()) m0) ?_) hQ
            grind [bv64_align8_add7, bv64_align8_ofNat, bv64_shl_eq,
              fullFixedBytes, valsBytes, markBytes, u32FullBytes]
      · intro _ hJ
        sym =>
          fsteps
          all_goals ftactic => exact ⟨by first | trivial | rfl, by grind [fullMinDepthOf]⟩

end LeanQbe.T.Examples.Kissat.Proofs.Internal