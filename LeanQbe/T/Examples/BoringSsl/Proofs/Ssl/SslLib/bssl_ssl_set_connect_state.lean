/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_ssl_set_connect_state`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_ssl_set_connect_state` against `bsslSslSetConnectStateSpec`. -/
public theorem bssl_ssl_set_connect_state_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {hsInitSpec : Spec [i64, i16, i64, i64, i64, i64] [i32]}
    (hHsInit : Γ.Has "bssl_ssl_handshake_init" hsInitSpec)
    (hHsInitMono : hsInitSpec.Mono) :
    ∀ xs m Q X, bsslSslSetConnectStateSpec hsInitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_set_connect_state_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_set_connect_state_body, bsslSslSetConnectStateSpec] at hpre ⊢
  by_cases hs0 : sslPtr = 0#64
  · subst hs0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right hs0] at hpre; rcases hpre with ⟨ssl, R, hm, hrest⟩
    by_cases htr0 : ssl.srv.hs.transcript.buffer = 0#64
    · rw [ite_eq_left htr0] at hrest; sym => fsteps
    · rw [ite_eq_right htr0] at hrest
      sym =>
        fsteps; ftactic =>
          refine wpRoInd_call_m hHsInit
            (hHsInitMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hrest)
          rintro ⟨rc, ⟨⟩⟩ m1 h1
          by_cases hrc : rc = 0#32
          · subst hrc; rw [ite_eq_left rfl] at h1; sym => fsteps
          · rw [ite_eq_right hrc] at h1; rcases h1 with ⟨ssl1, R1, hm1, hQ⟩
            sym => fsteps_nogrp; ftactic =>
              rename_i m2 hm2; framecalc using hm2

#assert_std3 bssl_ssl_set_connect_state_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
