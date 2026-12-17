/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_ssl_init`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_ssl_init` against `bsslSslInitSpec`. -/
public theorem bssl_ssl_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslSslInitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_init_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_init_body, bsslSslInitSpec] at hpre ⊢
  by_cases h0 : sslPtr = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    sym =>
      fsteps_nogrp; ftactic =>
        refine wpRoInd_call_m hMemzero ?_
        dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
        refine ⟨R, by simpa using hm, fun m1 hm1 => ?_⟩
        let zeroSsl := BSSL_SSL.fromBytes (List.replicate 3016 0)
        have hm1Rec : (Eq (zeroSsl.At sslPtr) ⋆ R) m1 := by
          dsimp only [zeroSsl, BSSL_SSL.At]
          rwa [BSSL_SSL.toBytes_fromBytes (List.replicate 3016 0) List.length_replicate]
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2; framecalc using hm2

#assert_std3 bssl_ssl_init_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
