/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS05

/-! # `arisca_certgen_cpp.wasm` Amd64 Staged Certificate Slice S25 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestS25

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  GuestFlatS25.fns
  (hints := WasmGuestS05.hintsS25) (ext := WasmGuestS05.extS25)
  (chunkSize := 4) (maxDirs := 600) (maxBound := 30720) (pruneExt := true)
  (staged := true)
  (exclude := ["wasm_fn_284", "wasm_fn_283", "wasm_fn_281", "arisca_wasm_solve_aig"])

end LeanQbe.T.Amd64.AriscaCertWasmGuestS25
