/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.rt_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.rt_scratch_cap
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bn_require_scratch` (`Runtime.Proofs.BigNum.bn_require_scratch`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-- `Γ`-parametric WP soundness proof for `bn_require_scratch` against
`bnRequireScratchSpec`. -/
public theorem bn_require_scratch_wp (Γ : Env) :
    ∀ xs m Q X, bnRequireScratchSpec xs m Q X →
      Func.wp Γ bn_require_scratch.body xs m Q X := by
  rintro ⟨rt, need, ⟨⟩⟩ m Q X ⟨scr, cap, R, hscr, hneed, hm, hQ⟩
  dsimp only [Func.wp, bn_require_scratch, bn_require_scratch_body]
  sym =>
    fsteps

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
