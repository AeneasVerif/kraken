/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_xor
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_bin_bitwise
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_xor` (`Proofs.OpsCore.bv_blast_xor`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

/-- WP soundness proof for `bv_blast_xor` against `bvBlastXorSpec`. -/
public theorem bv_blast_xor_wp (Γ : Env)
    (hBin : Γ.Has "bv_blast_bin_bitwise" bvBlastBinBitwiseSpec) :
    ∀ xs m Q X, bvBlastXorSpec xs m Q X → Func.wp Γ bv_blast_xor_body xs m Q X := by
  rintro ⟨h, a_off, b_off, w, ⟨⟩⟩ m Q X hspec
  have hbin := bitwise_spec_adapter (op := 5#32) (by decide) rfl rfl hspec
  sym =>
    fsteps
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only at hbin; simp only [wp_ret, vals, Arg.val]
      have hQeq : (fun (r : Tup Val [i32]) m' => Q (r.fst, ()) m') = Q := by
        funext ⟨_, ⟨⟩⟩ _; rfl
      rw [hQeq]; exact hBin _ _ _ _ hbin

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
