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
# FrameCalc V2.9 Functional Proof for `cbb_get_base`

Proves `cbb_get_base_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbGetBaseSpec` (covering both
root `CBB` and child `CBB` via `CbbKind`).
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

/-- `cbb_get_base(cbb)` returns `cbb + 16` for `.root` or `st.base` for `.child st`. -/
public theorem cbb_get_base_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbbGetBaseSpec a m Q X → Func.wpRoInd ro Γ Ψ cbb_get_base_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨kind, nextChild, R, hm, hQ⟩
  unfold Func.wpRoInd cbb_get_base_body
  cases kind with
  | root =>
    simp only [CbbHeadMem, bsslCbbRootHdr] at hm
    simp only [CbbKind.basePtr] at hQ
    sym => fsteps
  | child st =>
    simp only [CbbHeadMem] at hm
    simp only [CbbKind.basePtr] at hQ
    sym => fsteps

#assert_std3 cbb_get_base_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
