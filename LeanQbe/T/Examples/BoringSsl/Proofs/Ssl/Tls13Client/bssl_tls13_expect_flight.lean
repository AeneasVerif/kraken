/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_tls13_expect_flight`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_tls13_expect_flight(hs)` returns `1#32` iff `hs.dead = 0#8`, without mutating memory. -/
public theorem bssl_tls13_expect_flight_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslTls13ExpectFlightSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body xs m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, R, hm, hQ⟩
  unfold Func.wpRoInd bssl_tls13_expect_flight_body
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (have hd0 : hs.dead = 0#8 := Classical.byContradiction fun hne =>
           (bv8_zext32_ne_zero hs.dead).mpr hne ‹_›
         rw [ite_eq_left hd0] at hQ; exact hQ)
      | (have hne : hs.dead ≠ 0#8 := (bv8_zext32_ne_zero hs.dead).mp ‹_›
         rw [ite_eq_right hne] at hQ; exact hQ)

#assert_std3 bssl_tls13_expect_flight_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
