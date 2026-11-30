/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend_stack
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_unpermute_model
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Soundness Proof for `kissat_extend` (`Proofs.Extend.kissat_extend`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Src.Extend

public theorem kissat_extend_wp (Γ : Env)
    (hStack : Γ.Has "kissat_extend_stack" extendStackSpec)
    (hUnperm : Γ.Has "kissat_unpermute_model" unpermuteModelSpec) :
    ∀ xs m Q X, extendSpec xs m Q X → Func.wp Γ kissat_extend_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, fl, ext, R, hok, hm, hQ⟩
  unfold Func.wp kissat_extend_body
  sym =>
    fsteps
    ftactic =>
      c0_hcall hStack
      refine ⟨h, vals, fl, ext, R, hok, hm, fun vals1 m1 hlen1 hm1 => ?_⟩
      c0_hcall hUnperm
      refine ⟨h, vals1, ext, array (t := i32) h.flags fl ⋆ R,
        ⟨hlen1 ▸ hok.vals_len, hok.ext_len, hok.el_le, hok.mv_bound, hok.ec_bound⟩,
        by framecalc using hm1, fun vals2 m2 hlen2 hm2 => ?_⟩
      sym =>
        fsteps
        ftactic =>
          exact hQ vals2 m2 (hlen2.trans hlen1) (by framecalc using hm2)

end LeanQbe.T.Examples.Kissat.Proofs.Extend
