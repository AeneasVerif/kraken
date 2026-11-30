/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.rt_scratch
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `rt_scratch` (`Runtime.Proofs.BigNum.rt_scratch`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-- `Γ`-parametric WP soundness proof for `rt_scratch` against `rtScratchSpec`. -/
public theorem rt_scratch_wp (Γ : Env) :
    ∀ xs m Q X, rtScratchSpec xs m Q X → Func.wp Γ rt_scratch.body xs m Q X := by
  rintro ⟨rt, ⟨⟩⟩ m Q X ⟨scr, R, hm, hQ⟩
  dsimp only [Func.wp, rt_scratch, rt_scratch_body]
  sym =>
    fsteps

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
