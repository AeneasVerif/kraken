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

/-! # Vibesat Arm64 Tail Slice 3 (`vibesat_preprocess_m6..vibesat_solve_bytes`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail3

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Vibesat.Link.Arm64.Oracle
open scoped LeanQbe.T

/-- Oracle hints for `TailInl.s3Fns`. -/
@[expose] def hints : List armIsa.Hints :=
  [hint_vibesat_preprocess_m6, hint_vibesat_simplify_m6, hint_vibesat_search_m6,
   hint_vibesat_solve_bytes_wasm, hint_vibesat_solve_bytes]

/-- External callee bounds for `TailInl.s3Fns`. -/
@[expose] def ext : List (SigEntry × Nat) :=
  Oracle.ext ++
    [(("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1136),
     (("vibesat_card_refute", [i64], [i64]), 144)]

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Vibesat.Link.TailInl.s3Fns
  (hints := hints) (ext := ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail3
