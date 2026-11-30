/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_oob
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_inc_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_oob` (`Runtime.Proofs.Containers.lcnf_oob`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

/-- `Γ`-parametric WP soundness proof for `lcnf_oob` against `lcnfOobSpec`. -/
public theorem lcnf_oob_wp (Γ : Env) (hr2_inc_obj : Γ.Has "r2_inc_obj" r2IncObjSpec) :
    ∀ xs m Q X, lcnfOobSpec xs m Q X → Func.wp Γ lcnf_oob_body xs m Q X := by
  intro ⟨rt, dv, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_oob_body, lcnfOobSpec] at hPre ⊢
  sym =>
    fcall hr2_inc_obj
    tactic =>
      by_cases hnull : dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hnull] at hPre ⊢; exact hPre
      · rw [ite_eq_right hnull] at hPre ⊢
        rcases hPre with ⟨obj, R, rfl, hwf, hm, hk⟩
        exact ⟨obj, R, rfl, hwf, hm, fun m' hm' => hk m' hm'⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
