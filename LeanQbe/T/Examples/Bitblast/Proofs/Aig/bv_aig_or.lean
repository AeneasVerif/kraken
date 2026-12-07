/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_aig_or` (`Proofs.Aig.bv_aig_or`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig

private theorem aigBin_eval_or (a b : Bool) : (!((!a) && (!b))) = (a || b) := by
  cases a <;> cases b <;> rfl

/-- WP soundness proof for `bv_aig_or` against `bvAigOrSpec`. -/
public theorem bv_aig_or_wp (Γ : Env)
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec) :
    ∀ xs m Q X, bvAigOrSpec xs m Q X → Func.wp Γ bv_aig_or_body xs m Q X := by
  rintro ⟨h, a, b, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  rw [Func.wp]
  sym =>
    fsteps
    ftactic =>
      refine bv_mk_and_step hMkAnd (a ^^^ 1#32) (b ^^^ 1#32) hinv (fun h0 => by
        have ⟨ha, hb⟩ := hbd h0
        rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
        exact ⟨ha, hb⟩) hm
        (fun ret hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 heval hm' => ?_)
      sym =>
        fsteps
        ftactic =>
          refine hQ (ret ^^^ 1#32) hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0
            (fun h0' => ?_) hm'
          have ⟨hret, hev⟩ := heval h0'
          rw [bv32_xor1_shr1_toNat]
          refine ⟨hret, fun ρ => ?_⟩
          rw [evalLit_ofBv_xor1, hev ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1]
          dsimp only
          rw [aigBin_eval_or]

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
