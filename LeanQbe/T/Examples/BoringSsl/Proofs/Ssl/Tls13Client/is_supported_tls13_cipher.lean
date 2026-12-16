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
# WP Soundness Proof for `is_supported_tls13_cipher`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open scoped LeanQbe.T.FC

/-- `is_supported_tls13_cipher(c)` returns `1#32` iff `c ∈ {0x1301, 0x1302, 0x1303}`. -/
public theorem is_supported_tls13_cipher_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, isSupportedTls13CipherSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ is_supported_tls13_cipher_body xs m Q X := by
  rintro ⟨cid, ⟨⟩⟩ m Q X hQ
  dsimp only [isSupportedTls13CipherSpec] at hQ
  unfold Func.wpRoInd is_supported_tls13_cipher_body
  sym =>
    fsteps_nogrp
    all_goals tactic =>
      first
      | (have hc : cid = 0x1301#16 := (bv16_zext32_eq_iff cid 0x1301#16).mp ‹_›
         rw [ite_eq_left (Or.inl hc)] at hQ; exact hQ)
      | (have hc : cid = 0x1302#16 := (bv16_zext32_eq_iff cid 0x1302#16).mp ‹_›
         rw [ite_eq_left (Or.inr (Or.inl hc))] at hQ; exact hQ)
      | (have hc : cid = 0x1303#16 := (bv16_zext32_eq_iff cid 0x1303#16).mp ‹_›
         rw [ite_eq_left (Or.inr (Or.inr hc))] at hQ; exact hQ)
      | (have hnot : ¬ (cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16) := by
           rintro (rfl | rfl | rfl) <;> contradiction
         rw [ite_eq_right hnot] at hQ; exact hQ)

#assert_std3 is_supported_tls13_cipher_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
