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

/-! # Vibesat Arm64 Tail Slice 1 (`vibesat_export_vin1..vg_check_bin_evs`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail1

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
open scoped LeanQbe.T

/-- Oracle hints for `TailInl.s1Fns`. -/
@[expose] def hints : List armIsa.Hints :=
  [hint_vibesat_export_vin1, hint_vg_check_base_recs,
   hint_vg_check_clause_evs, hint_vg_check_bin_evs]

/-- External callee bounds for `TailInl.s1Fns`. -/
@[expose] def ext : List (SigEntry × Nat) :=
  Oracle.ext ++ Oracle.vgHelperExt

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Vibesat.Link.TailInl.s1Fns
  (hints := hints) (ext := ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail1
