/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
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
# FrameCalc V2.9 WP Proof of `bssl_ssl_run_handshake`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- Unified WP soundness proof of `bssl_ssl_run_handshake` against
`bsslSslRunHandshakeSpec ro Ψ` (absorbing dead state, `.callInd expect_flight`, `DONE` exit,
and `.callInd do_handshake`, with zero spurious `Q (0#32, ()) m` requirement). -/
public theorem bssl_ssl_run_handshake_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hExp : Γ.Has "hs_expect_flight" (hsExpectFlightSpec ro Ψ)) :
    ∀ a m Q X, bsslSslRunHandshakeSpec ro Ψ a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_run_handshake_body a m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, R, hm, hbody⟩
  unfold Func.wpRoInd bssl_ssl_run_handshake_body
  by_cases hdead : hs.dead ≠ 0#8 ∨ hs.state = 255#32
  · rw [ite_eq_left hdead] at hbody
    rcases hdead with hd | hst
    · have hdz := (bv8_zext32_ne_zero _).mpr hd
      sym => fsteps; tactic => assumption
    · sym => fsteps <;> tactic => assumption
  · rw [ite_eq_right hdead] at hbody
    simp only [not_or, Classical.not_not] at hdead
    obtain ⟨hd0, hstNe⟩ := hdead
    rcases hbody with ⟨meth, R_ro, hdisj, hro, hΨExp⟩
    sym =>
      fsteps
      ftactic =>
        refine ⟨_, X, hExp _ _ _ _ ⟨hs, meth, R, R_ro, hdisj, hm, hro, hΨExp⟩, ?_,
          fun _ _ _ _ hx => hx⟩
        rintro ⟨rcExp, ⟨⟩⟩ m1 h1
        dsimp only at h1
        by_cases hrc0 : rcExp = 0#32
        · rw [ite_eq_left hrc0] at h1; subst hrc0; sym => fsteps
        · rw [ite_eq_right hrc0] at h1
          rcases h1 with ⟨hs1, R1, hm1, h2⟩
          by_cases hdone : hs1.state = 14#32
          · rw [ite_eq_left hdone] at h2; sym => fsteps
          · rw [ite_eq_right hdone] at h2
            rcases h2 with ⟨meth1, R_ro1, hdisj1, hro1, hΨDo⟩
            sym =>
              fsteps
              ftactic =>
                exact ⟨Q, X, hΨDo, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

#assert_std3 bssl_ssl_run_handshake_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake
