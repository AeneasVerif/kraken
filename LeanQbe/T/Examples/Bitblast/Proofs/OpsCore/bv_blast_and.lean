/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_and
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_bin_bitwise
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.Basic
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_blast_and` (`Proofs.OpsCore.bv_blast_and`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Src.OpsCore
open scoped LeanQbe.T.FC

/-- WP soundness proof for `bv_blast_and` against `bvBlastAndSpec`. -/
public theorem bv_blast_and_wp (Γ : Env)
    (hBin : Γ.Has "bv_blast_bin_bitwise" bvBlastBinBitwiseSpec) :
    ∀ xs m Q X, bvBlastAndSpec xs m Q X → Func.wp Γ bv_blast_and_body xs m Q X := by
  rintro ⟨h, a_off, b_off, w, ⟨⟩⟩ m Q X hspec
  sym =>
    fsteps
    tactic =>
      c0_hcall hBin
      exact bitwise_spec_adapter (op := 3#32) (by decide) rfl rfl hspec

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
