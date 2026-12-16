/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `cbb_on_error`

Proves `cbb_on_error_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbOnErrorSpec` (covering root and
child `CBB`s as well as detached `basePtr = 0#64`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open scoped LeanQbe.T.FC

/-- `cbb_on_error(cbb)` latches `base.error = 1#1` (if `basePtr ≠ 0`) and clears `cbb->child = 0`.
-/
public theorem cbb_on_error_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec) :
    ∀ a m Q X, bsslCbbOnErrorSpec a m Q X → Func.wpRoInd ro Γ Ψ cbb_on_error_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨kind, nextChild, R, hbody⟩
  unfold Func.wpRoInd cbb_on_error_body
  by_cases hbZ : kind.basePtr cbbPtr = 0#64
  · rw [ite_eq_left hbZ] at hbody; rcases hbody with ⟨hm, hQ⟩
    sym =>
      fsteps; fcall hGetBase
      ftactic =>
        rw [CbbHeadMem_eq cbbPtr nextChild kind] at hm
        rw [CbbHeadMem_eq cbbPtr 0#64 kind] at hQ
      fsteps; framecalc
  · rw [ite_eq_right hbZ] at hbody; rcases hbody with ⟨base, hm, hQ⟩
    sym =>
      fsteps; fcall hGetBase
      ftactic =>
        rw [CbbHeadMem_eq cbbPtr nextChild kind] at hm
        rw [CbbHeadMem_eq cbbPtr 0#64 kind] at hQ
      fsteps; tactic =>
        dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one base._bf_24]; framecalc

#assert_std3 cbb_on_error_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
