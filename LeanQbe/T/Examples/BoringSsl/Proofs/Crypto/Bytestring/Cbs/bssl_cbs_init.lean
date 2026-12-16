/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.Basic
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
# FrameCalc V2.9 Functional Proof for `bssl_cbs_init`

Proves `bssl_cbs_init_wp` against `Spec.Crypto.Bytestring.Cbs.bsslCbsInitSpec` (accepting arbitrary
16-byte `region cbsPtr 16`) and `bssl_cbs_init_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open scoped LeanQbe.T.FC

/-- `bssl_cbs_init(cbs, data, len)` initializes `region cbsPtr 16` with `{ data, len }`. -/
public theorem bssl_cbs_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsInitSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbs_init_body a m Q X := by
  rintro ⟨cbsPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨cbs0, hm0⟩ := region16_to_cbs cbsPtr hm; clear hm
  unfold Func.wpRoInd bssl_cbs_init_body; sym => fsteps; framecalc

/-- Non-vacuous witness: `bssl_cbs_init` initializes a 16-byte region at `0x10000`. -/
public theorem bssl_cbs_init_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ bssl_cbs_init_body (0x10000#64, 0x20000#64, 4#64, ())
      ((List.replicate 16 (0 : UInt8)).At 0x10000#64)
      (fun () m' => m' = ({ data := 0x20000#64, len := 4#64 } : CBS).At 0x10000#64)
      (fun _ _ _ _ => False) := by
  refine bssl_cbs_init_wp ro Γ Ψ _ _ _ _
    ⟨emp, by rw [sep_emp]; exact ⟨List.replicate 16 0, rfl, rfl⟩,
      fun m' hm' => by rw [sep_emp] at hm'; exact hm'.symm⟩

#assert_std3 bssl_cbs_init_wp
#assert_std3 bssl_cbs_init_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
