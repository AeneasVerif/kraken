/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl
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
# FrameCalc V2.9 WP Proof of `bio_ssl_ctrl`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bio_ssl_ctrl` against `bioSslCtrlCoreSpec`. -/
public theorem bio_ssl_ctrl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {pendingSpec : Spec [i64] [i32]}
    (hPend : Γ.Has "bssl_ssl_pending" pendingSpec)
    (hPendMono : pendingSpec.Mono) :
    ∀ xs m Q X, bioSslCtrlCoreSpec pendingSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bio_ssl_ctrl_body xs m Q X := by
  rintro ⟨b, cmd, num, ptr, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bio_ssl_ctrl_body, bioSslCtrlCoreSpec] at hpre ⊢
  by_cases hb : b = 0#64
  · subst hb; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right hb] at hpre; rcases hpre with ⟨bio, R, hm, hrest⟩
    rw [bsslBio_At_eq_cells] at hm
    by_cases h109 : cmd = 109#32
    · subst h109; rw [ite_eq_right (by intro h; exact h.2 rfl), ite_eq_left rfl] at hrest
      by_cases hp : bio.ptr = 0#64
      · rw [ite_eq_right (by simp [hp])] at hrest
        sym => fsteps; ftactic =>
          rename_i m' hm'; rw [bsslBio_At_eq_cells]; fperm hm'
      · rw [ite_eq_left hp] at hrest; sym => fsteps
    · by_cases hp : bio.ptr = 0#64
      · rw [ite_eq_left ⟨hp, h109⟩] at hrest; sym => fsteps
      · rw [ite_eq_right (by intro h; exact hp h.1), ite_eq_right h109] at hrest
        by_cases h8 : cmd = 8#32
        · subst h8; rw [ite_eq_left rfl] at hrest; sym => fsteps
        · rw [ite_eq_right h8] at hrest
          by_cases h9 : cmd = 9#32
          · subst h9; rw [ite_eq_left rfl] at hrest
            sym => fsteps; ftactic =>
              rename_i m' hm'; rw [bsslBio_At_eq_cells]; fperm hm'
          · rw [ite_eq_right h9] at hrest
            by_cases h10 : cmd = 10#32
            · subst h10; rw [ite_eq_left rfl] at hrest
              sym =>
                fsteps; ftactic =>
                  refine wpRoInd_call_m hPend
                    (hPendMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hrest)
                  rintro ⟨p, ⟨⟩⟩ m1 hQ; sym => fsteps_nogrp
            · rw [ite_eq_right h10] at hrest
              by_cases h1311 : cmd ≠ 13#32 ∧ cmd ≠ 11#32
              · rw [ite_eq_left h1311] at hrest
                have h13 : cmd ≠ 13#32 := h1311.1
                have h11 : cmd ≠ 11#32 := h1311.2
                sym => fsteps
              · rw [ite_eq_right h1311] at hrest; exact False.elim hrest

#assert_std3 bio_ssl_ctrl_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl
