/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle

/-! # Vibesat x64 Tail Slice 1 (`vibesat_export_vin1..vg_check_bin_evs`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail1

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle
open scoped LeanQbe.T

/-- Oracle hints for `TailInl.s1Fns`. -/
@[expose] def hints : List x64Isa.Hints :=
  [hint_vibesat_export_vin1, hint_vg_check_base_recs,
   hint_vg_check_clause_evs, hint_vg_check_bin_evs]

/-- External callee bounds for `TailInl.s1Fns`. -/
@[expose] def ext : List (SigEntry × Nat) :=
  Oracle.ext ++ Oracle.vgHelperExt

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Vibesat.Link.TailInl.s1Fns
  (hints := hints) (ext := ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail1
