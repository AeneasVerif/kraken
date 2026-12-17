/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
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
# FrameCalc V2.9 WP Proof of `bssl_rsa_tls13_scheme_to_hash`

Proves `bssl_rsa_tls13_scheme_to_hash_wp` against `bsslRsaTls13SchemeToHashSpec`: maps TLS 1.3
`0x0804`/`0x0805`/`0x0806` to `0`/`1`/`2` and rejects all other signature schemes.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open scoped LeanQbe.T.FC

/-- FrameCalc V2.9 WP proof for `bssl_rsa_tls13_scheme_to_hash`. -/
public theorem bssl_rsa_tls13_scheme_to_hash_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslRsaTls13SchemeToHashSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_tls13_scheme_to_hash_body a m Q X := by
  rintro ⟨sigAlg, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_rsa_tls13_scheme_to_hash_body
  dsimp only [bsslRsaTls13SchemeToHashSpec] at hspec
  by_cases hp0 : outPtr = 0#64
  · subst hp0; rw [ite_eq_left rfl] at hspec
    sym => fsteps_nogrp
  · rw [ite_eq_right hp0] at hspec
    by_cases h4 : sigAlg = 0x0804#16
    · subst h4
      obtain ⟨R, hm, hQ⟩ := hspec
      sym => fsteps_nogrp; tactic =>
        rename_i hpost; dsimp only [RsaHashAlg.toId, cell]; exact hpost
    · by_cases h5 : sigAlg = 0x0805#16
      · subst h5
        obtain ⟨R, hm, hQ⟩ := hspec
        sym => fsteps_nogrp; tactic =>
          rename_i hpost; dsimp only [RsaHashAlg.toId, cell]; exact hpost
      · by_cases h6 : sigAlg = 0x0806#16
        · subst h6
          obtain ⟨R, hm, hQ⟩ := hspec
          sym => fsteps_nogrp; tactic =>
            rename_i hpost; dsimp only [RsaHashAlg.toId, cell]; exact hpost
        · have hnone : rsaPssHashAlgOfTlsScheme (UInt16.ofBitVec sigAlg) = none := by
            unfold rsaPssHashAlgOfTlsScheme
            have b4 : (UInt16.ofBitVec sigAlg == sigAlgRsaPssRsaeSha256Id) = false :=
              beq_eq_false_iff_ne.mpr fun h => h4 (congrArg UInt16.toBitVec h)
            have b5 : (UInt16.ofBitVec sigAlg == sigAlgRsaPssRsaeSha384Id) = false :=
              beq_eq_false_iff_ne.mpr fun h => h5 (congrArg UInt16.toBitVec h)
            have b6 : (UInt16.ofBitVec sigAlg == sigAlgRsaPssRsaeSha512Id) = false :=
              beq_eq_false_iff_ne.mpr fun h => h6 (congrArg UInt16.toBitVec h)
            simp [b4, b5, b6]
          rw [hnone] at hspec; dsimp only at hspec
          sym => fsteps_nogrp

#assert_std3 bssl_rsa_tls13_scheme_to_hash_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
