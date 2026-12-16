/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_x509_check_ca` (`Proofs.Ssl.SslX509.bssl_x509_check_ca`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_x509_check_ca(hs)` returns `0` for `NULL`, else `(hs->has_trusted_root != 0) ? 1 : 0`. -/
public theorem bssl_x509_check_ca_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslX509CheckCaSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x509_check_ca_body a m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslX509CheckCaSpec] at hpre
  unfold Func.wpRoInd bssl_x509_check_ca_body
  by_cases h0 : hsPtr = 0#64
  · rw [ite_eq_left h0] at hpre; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at hpre
    rcases hpre with ⟨hs, R, hm, hQ⟩
    sym =>
      fsteps
      · tactic =>
          have hne : hs.has_trusted_root ≠ 0#8 := (bv8_zext32_ne_zero _).mp ‹_›
          simpa [hne] using hQ
      · tactic =>
          have hz : hs.has_trusted_root = 0#8 :=
            Classical.byContradiction fun hne =>
              ‹¬¬BitVec.setWidth 32 hs.has_trusted_root = 0#32› ((bv8_zext32_ne_zero _).mpr hne)
          simpa [hz] using hQ

#assert_std3 bssl_x509_check_ca_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509
