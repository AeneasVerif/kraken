/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl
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
# FrameCalc V2.9 WP Proof of `bssl_bio_f_ssl`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_bio_f_ssl` against `bsslBioFSslSpec`. -/
public theorem bssl_bio_f_ssl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, bsslBioFSslSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_f_ssl_body xs m Q X := by
  rintro ⟨⟩ m Q X ⟨p, ha, hQ⟩
  dsimp only [Func.wpRoInd, bssl_bio_f_ssl_body]
  sym => fsteps_nogrp

#assert_std3 bssl_bio_f_ssl_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl
