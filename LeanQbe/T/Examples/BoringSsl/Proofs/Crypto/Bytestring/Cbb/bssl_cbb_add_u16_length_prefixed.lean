/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `bssl_cbb_add_u16_length_prefixed`

Proves `bssl_cbb_add_u16_length_prefixed_wp` against
`Spec.Crypto.Bytestring.Cbb.bsslCbbAddU16LenPrefixedSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb

/-- `bssl_cbb_add_u16_length_prefixed(cbb, out)` opens a 2-byte length-prefixed child `CBB`. -/
public theorem bssl_cbb_add_u16_length_prefixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAddLp : Γ.Has "cbb_add_length_prefixed" bsslCbbAddLenPrefixedSpec) :
    ∀ a m Q X, bsslCbbAddU16LenPrefixedSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_add_u16_length_prefixed_body a m Q X := by
  rintro ⟨cbbPtr, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_add_u16_length_prefixed_body
  sym => fsteps; ftactic => exact FC.Head.head_wpRoInd_call_ret rfl rfl (hAddLp _ m Q X hspec)

#assert_std3 bssl_cbb_add_u16_length_prefixed_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
