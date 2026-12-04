/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proof for `bv_lits_release` (`Proofs.Aig.bv_lits_release`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.Aig

private theorem bv_lits_release_hdr_eq (hdr : BVHdrState) :
    { hdr with lits_len := hdr.lits_len } = hdr := by
  cases hdr; rfl

/-- WP soundness proof for `bv_lits_release` against `bvLitsReleaseSpec`. -/
public theorem bv_lits_release_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsReleaseSpec xs m Q X → Func.wp Γ bv_lits_release_body xs m Q X := by
  rintro ⟨h, mark, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  c0_hsteps
  · rw [aig_ite_t (by c0_bv_omega [hc])] at hQ
    exact hQ m hm
  · rw [aig_ite_f (by c0_bv_omega [hc]), bv_lits_release_hdr_eq hdr] at hQ
    exact hQ m hm

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
