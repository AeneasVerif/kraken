/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle

/-! # Vibesat x64 Tail Slice 3 (`vibesat_preprocess_m6..vibesat_solve_bytes`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail3

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Vibesat.Link.Amd64.Oracle
open scoped LeanQbe.T

/-- Oracle hints for `TailInl.s3Fns`. -/
@[expose] def hints : List x64Isa.Hints :=
  [hint_vibesat_preprocess_m6, hint_vibesat_simplify_m6, hint_vibesat_search_m6,
   hint_vibesat_solve_bytes_wasm, hint_vibesat_solve_bytes]

/-- External callee bounds for `TailInl.s3Fns`. -/
@[expose] def ext : List (SigEntry × Nat) :=
  Oracle.ext ++
    [(("vibesat_xorgauss_wasm", [i64, i64], [i64]), 1272),
     (("vibesat_card_refute", [i64], [i64]), 160)]

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Vibesat.Link.TailInl.s3Fns
  (hints := hints) (ext := ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail3
