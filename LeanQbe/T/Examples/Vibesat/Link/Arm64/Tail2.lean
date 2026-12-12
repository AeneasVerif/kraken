/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Examples.Kissat.Build.Arm64.BrCondToExprElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle

/-! # Vibesat Arm64 Tail Slice 2 (`vg_check_deriv_steps..vibesat_card_refute`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail2

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
open scoped LeanQbe.T

/-- XorGauss slice (`f13..f17`) of `TailInl.s2Fns`. -/
@[expose] noncomputable def fns : List Fn :=
  LeanQbe.T.Examples.Vibesat.Link.TailInl.s2Fns.take 5

/-- Oracle hints for `Tail2.fns`. -/
@[expose] def hints : List armIsa.Hints :=
  [hint_vg_check_deriv_steps, hint_vibesat_verify_vxg1, hint_vibesat_commit_vxg1,
   hint_vibesat_xorgauss_wasm_fuel, hint_vibesat_xorgauss_wasm]

/-- External callee bounds for `Tail2.fns`. -/
@[expose] def ext : List (SigEntry × Nat) :=
  Oracle.ext ++ Oracle.vgHelperExt ++ Oracle.vgPhase3Ext

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean fns
  (hints := hints) (ext := ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail2
