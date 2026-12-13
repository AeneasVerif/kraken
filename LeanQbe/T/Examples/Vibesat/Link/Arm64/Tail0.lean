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

/-! # Vibesat Arm64 Tail Slice 0 (`vg_rd32..vg_clear_marks`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail0

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
open scoped LeanQbe.T

/-- Oracle hints for `TailInl.s0Fns`. -/
@[expose] def hints : List armIsa.Hints :=
  [hint_vg_rd32, hint_vg_wr32, hint_vg_rd16, hint_vg_wr16, hint_vg_rd8,
   hint_vg_wr8, hint_vg_popcnt32, hint_vg_expected_mask, hint_vg_clear_marks]

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Vibesat.Link.TailInl.s0Fns
  (hints := hints) (ext := []) (chunkSize := 9) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail0
