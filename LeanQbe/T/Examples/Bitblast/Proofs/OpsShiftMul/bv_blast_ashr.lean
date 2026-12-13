/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_shift_var
public import LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
import LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul.ShiftHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_blast_ashr` (`Proofs.OpsShiftMul.bv_blast_ashr`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Src.OpsShiftMul
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-- FrameCalc WP soundness proof for `bv_blast_ashr` against `bvBlastAshrSpec`. -/
public theorem bv_blast_ashr_wp (Γ : Env)
    (hSV : Γ.Has "bv_blast_shift_var" bvBlastShiftVarSpec) :
    ∀ xs m Q X, bvBlastAshrSpec xs m Q X → Func.wp Γ bv_blast_ashr_body xs m Q X := by
  rintro ⟨h, aOff, w, bOff, nw, ⟨⟩⟩ m0 Q X
    ⟨hdr0, g0, aw0, ht0, lp0, R, haig0, hcap0, _hreq, hwf0, hm0, hQ⟩
  unfold Func.wp bv_blast_ashr_body
  sym =>
    fsteps
    ftactic =>
      fcall hSV
      sym =>
        fsteps
        ftactic =>
          exact shiftVar_wrap_close (op := 21#32) (by decide) (fun _ _ => by simp [bvShiftSem])
            ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (by framecalc) hQ

end LeanQbe.T.Examples.Bitblast.Proofs.OpsShiftMul
