/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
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
# FrameCalc V2.9 WP Proof of `cw_fail` (`Proofs.Ssl.Tls13Both.cw_fail`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Both
open scoped LeanQbe.T.FC

/-- `cw_fail(hs, alert)` calls `bssl_tls13_fail_closed(hs, alert)` and returns `-alert`. -/
public theorem cw_fail_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "bssl_tls13_fail_closed" (bsslTls13FailClosedSpec ro)) :
    ∀ a m Q X, cwFailSpec ro a m Q X → Func.wpRoInd ro Γ Ψ cw_fail_body a m Q X := by
  rintro ⟨hsPtr, alert, ⟨⟩⟩ m Q X hpre
  dsimp only [cwFailSpec] at hpre
  unfold Func.wpRoInd cw_fail_body
  refine wpRoInd_call_post hFail hpre fun () m' hm' => ?_
  dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32]
  exact hm'

#assert_std3 cw_fail_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
