/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_tls13_set_write_state`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc

/-- WP soundness proof for `bssl_tls13_set_write_state` against `bsslTls13SetWriteStateSpec ro`.
-/
public theorem bssl_tls13_set_write_state_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSet : Γ.Has "bssl_tls13_set_traffic_key" (bsslTls13SetTrafficKeySpec ro)) :
    ∀ a m Q X, bsslTls13SetWriteStateSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_set_write_state_body a m Q X := by
  rintro ⟨hsPtr, secPtr, secLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_tls13_set_write_state_body
  exact FC.Head.head_wpRoInd_call rfl (hSet _ _ _ _ hspec)

#assert_std3 bssl_tls13_set_write_state_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
