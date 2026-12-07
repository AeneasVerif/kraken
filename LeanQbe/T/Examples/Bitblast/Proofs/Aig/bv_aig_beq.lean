/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_beq
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_aig_beq` (`Proofs.Aig.bv_aig_beq`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig

private theorem aigBin_eval_beq (a b : Bool) : (!(a ^^ b)) = (a == b) := by
  cases a <;> cases b <;> rfl

/-- WP soundness proof for `bv_aig_beq` against `bvAigBeqSpec`. -/
public theorem bv_aig_beq_wp (Γ : Env)
    (hXor : Γ.Has "bv_aig_xor" bvAigXorSpec) :
    ∀ xs m Q X, bvAigBeqSpec xs m Q X → Func.wp Γ bv_aig_beq_body xs m Q X := by
  rintro ⟨h, a, b, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  rw [Func.wp]
  delta bv_aig_beq_body
  sym =>
    fsteps
    ftactic =>
      fcall hXor
      sym =>
        fsteps
        ftactic =>
          rename_i _hmOld ret hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 heval
          refine hQ (ret ^^^ 1#32) hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 ?_ ?_
          · intro h0'
            have ⟨hret, hev⟩ := heval h0'
            rw [bv32_xor1_shr1_toNat]
            refine ⟨hret, fun ρ => ?_⟩
            rw [evalLit_ofBv_xor1, hev ρ]
            dsimp only
            rw [aigBin_eval_beq]
          · framecalc

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
