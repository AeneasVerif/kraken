/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_umod
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv_umod
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# WP Soundness Proof for `bv_blast_umod` (`Proofs.OpsDivCpop.bv_blast_umod`)

Proves `bv_blast_umod_wp` (`bvBlastUmodSpec.Le (Func.wp Γ bv_blast_umod_body)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop

/-- WP soundness proof for `bv_blast_umod` against `bvBlastUmodSpec`. -/
public theorem bv_blast_umod_wp (Γ : Env)
    (hudiv : Γ.Has "bv_blast_udiv_umod" bvBlastUdivUmodSpec) :
    bvBlastUmodSpec.Le (Func.wp Γ bv_blast_umod_body) := by
  unfold bvBlastUmodSpec
  intro x m Q X hpre
  rcases x with ⟨h, n_off, d_off, w, _⟩
  dsimp only [Func.wp]
  unfold bv_blast_umod_body
  c0_hcall hudiv
  simpa using hpre

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
