/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `cw_is_flight_boundary`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open scoped LeanQbe.T.FC

/-- Canonical WP proof for `cw_is_flight_boundary` against `cwIsFlightBoundarySpec`. -/
public theorem cw_is_flight_boundary_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, cwIsFlightBoundarySpec a m Q X →
      Func.wpRoInd ro Γ Ψ cw_is_flight_boundary_body a m Q X := by
  rintro ⟨p, n, ⟨⟩⟩ m Q X hQ
  unfold Func.wpRoInd cw_is_flight_boundary_body
  dsimp only [cwIsFlightBoundarySpec, isFlightBoundary] at hQ
  sym => fsteps <;> tactic => simp_all [beq_iff_eq]

#assert_std3 cw_is_flight_boundary_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
