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
# FrameCalc V2.9 WP Proof of `ssl_rand_bytes_nonzero` (Retiring `BSSL-DEV-011`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

/-- WP soundness proof for fail-closed CSPRNG draw `ssl_rand_bytes_nonzero` against
`sslRandBytesNonzeroSpec` (rejecting null `ssl`, null `rand_fn`, `rc ≠ 1`, and all-zero output,
scrubbing `out` on every failure). -/
public theorem ssl_rand_bytes_nonzero_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAllZero : Γ.Has "ssl_ct_is_all_zero" (sslCtIsAllZeroSpec ro))
    (hRand : ∀ fnPtr, RandFnDispatch Ψ fnPtr) :
    ∀ xs m Q X, sslRandBytesNonzeroSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_rand_bytes_nonzero_body xs m Q X := by
  rintro ⟨sslPtr, outPtr, len, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, ssl_rand_bytes_nonzero_body, sslRandBytesNonzeroSpec] at hpre ⊢
  by_cases hs0 : sslPtr = 0#64
  · subst hs0; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right hs0] at hpre; rcases hpre with ⟨ssl, R0, hm0, hrest⟩
    by_cases hbad : ssl.rand_fn = 0#64 ∨ outPtr = 0#64 ∨ len = 0#64
    · rw [ite_eq_left hbad] at hrest
      sym =>
        fsteps
        all_goals ftactic =>
          exfalso; rcases hbad with h | h | h <;> contradiction
    · rw [ite_eq_right hbad] at hrest
      rcases hrest with ⟨R, hm, hOk, hErr⟩
      have hfnNe : ssl.rand_fn ≠ 0#64 := fun h => hbad (Or.inl h)
      have houtNe : outPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
      have hlenNe : len ≠ 0#64 := fun h => hbad (Or.inr (Or.inr h))
      clear hm0
      sym =>
        fsteps; ftactic =>
          refine wpRoInd_call_m hMemzero ⟨Eq (ssl.At sslPtr) ⋆ R, by fperm hm, fun m1 hm1 => ?_⟩
          have hm1' : (Eq (ssl.toBytes.At sslPtr) ⋆ region outPtr len.toNat ⋆ R) m1 := by
            have h1 := eq_At_to_region_sep List.length_replicate hm1
            dsimp only [BSSL_SSL.At, Arg.val] at h1; fperm h1
          clear hm1
          sym =>
            fsteps_nogrp; ftactic =>
              apply FC.Head.head_wpRoInd_callInd rfl rfl
              refine hRand ssl.rand_fn hfnNe (ssl.rand_ctx, outPtr, len, ()) m1 _ _
                ⟨Eq (ssl.At sslPtr) ⋆ R, by dsimp only [BSSL_SSL.At]; fperm hm1', ?_, ?_⟩
              · intro ent m2 hentL hm2
                sym =>
                  fsteps_nogrp; ftactic =>
                    refine wpRoInd_call_m hAllZero ⟨ent, hentL,
                      Or.inl ⟨Eq (ssl.At sslPtr) ⋆ R, hm2⟩, ?_⟩
                    cases hz : isAllZeroBytes ent with
                    | false =>
                      sym => fsteps; ftactic =>
                        exact hOk ent m2 hentL hz (by fperm hm2)
                    | true =>
                      sym =>
                        fsteps; ftactic =>
                          refine wpRoInd_call_m hMemzero
                            ⟨Eq (ssl.At sslPtr) ⋆ R, eq_At_to_region_sep hentL hm2,
                              fun m3 hm3 => ?_⟩
                          sym => fsteps_nogrp; ftactic =>
                            exact hErr m3 (by fperm hm3)
              · intro rc junk m2 hrcNe hjunkL hm2
                sym =>
                  fsteps; ftactic =>
                    refine wpRoInd_call_m hMemzero
                      ⟨Eq (ssl.At sslPtr) ⋆ R, eq_At_to_region_sep hjunkL hm2, fun m3 hm3 => ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                      exact hErr m3 (by fperm hm3)

#assert_std3 ssl_rand_bytes_nonzero_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
