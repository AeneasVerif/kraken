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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `kissat_extend` (`Proofs.Extend.kissat_extend`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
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
    fcall hStack
    ftactic =>
      dsimp only [LeanQbe.T.wp, LeanQbe.T.vals, Arg.val]
      refine ⟨_, X, ?_, fun ⟨⟩ _ h => h, fun _ _ _ _ h => h⟩
      apply hUnperm
      refine ⟨h, _, ext, array (t := i32) h.flags fl ⋆ R,
        ⟨(by assumption : List.length _ = _).symm ▸ hok.vals_len,
          hok.ext_len, hok.el_le, hok.mv_bound, hok.ec_bound⟩,
        by framecalc, fun vals2 m2 hlen2 hm2 => ?_⟩
      sym =>
        fsteps
        tactic =>
          exact hQ vals2 m2 (hlen2.trans (by assumption)) (by framecalc using hm2)

end LeanQbe.T.Examples.Kissat.Proofs.Extend
