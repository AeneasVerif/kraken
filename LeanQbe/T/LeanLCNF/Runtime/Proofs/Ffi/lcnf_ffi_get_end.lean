/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_get_end
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_get_end` (`Runtime.Proofs.Ffi.lcnf_ffi_get_end`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open scoped LeanQbe.T.FC LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
  LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_get_end`. -/
public theorem lcnf_ffi_get_end_wp (Γ : Env) :
    ∀ xs m Q X, ffiGetEndSpec xs m Q X →
      Func.wp Γ lcnf_ffi_get_end_body xs m Q X := by
  intro ⟨rt, ⟨⟩⟩ m Q X ⟨st, R, hm, hQ⟩
  dsimp only [Func.wp, lcnf_ffi_get_end_body]
  change LeanQbe.T.wp _ _ _ _ _
  sym => fsteps

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
