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
# FrameCalc V2.9 WP Proof of `bssl_ssl_connect`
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
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bssl_ssl_connect` against `bsslSslConnectSpec`. -/
public theorem bssl_ssl_connect_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {setConnSpec : Spec [i64] [i32]} {doHsSpec : Spec [i64] [i32]}
    (hSetConn : Γ.Has "bssl_ssl_set_connect_state" setConnSpec)
    (hSetConnMono : setConnSpec.Mono)
    (hDoHs : Γ.Has "bssl_ssl_do_handshake" doHsSpec)
    (hDoHsMono : doHsSpec.Mono) :
    ∀ xs m Q X, bsslSslConnectSpec setConnSpec doHsSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_connect_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_ssl_connect_body, bsslSslConnectSpec] at hpre ⊢
  by_cases h0 : sslPtr = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨ssl, R, hm, hrest⟩
    by_cases hm0 : ssl.mode_set = 0#8
    · rw [ite_eq_left hm0] at hrest
      have hm0' : BitVec.setWidth 32 ssl.mode_set = 0#32 := by rw [hm0]; decide
      sym =>
        fsteps; ftactic =>
          refine wpRoInd_call_m hSetConn
            (hSetConnMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hrest)
          rintro ⟨rc, ⟨⟩⟩ m1 h1
          by_cases hrc : rc = 0#32
          · subst hrc; rw [ite_eq_left rfl] at h1; sym => fsteps
          · rw [ite_eq_right hrc] at h1
            sym => fsteps; ftactic =>
              exact FC.Head.head_wpRoInd_call_ret rfl rfl
                (hDoHs _ m1 Q X (hDoHsMono _ _ _ _ _ _ (fun _ _ h => h)
                  (fun _ _ _ _ hf => False.elim hf) h1))
    · rw [ite_eq_right hm0] at hrest
      have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
      sym => fsteps; ftactic =>
        exact FC.Head.head_wpRoInd_call_ret rfl rfl
          (hDoHs _ m Q X (hDoHsMono _ _ _ _ _ _ (fun _ _ h => h)
            (fun _ _ _ _ hf => False.elim hf) hrest))

#assert_std3 bssl_ssl_connect_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
