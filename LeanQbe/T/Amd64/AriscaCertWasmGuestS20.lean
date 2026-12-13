/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS20
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS04

/-! # `arisca_certgen_cpp.wasm` Amd64 Staged Certificate Slice S20 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestS20

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  GuestFlatS20.fns
  (hints := WasmGuestS04.hintsS20) (ext := WasmGuestS04.extS20)
  (chunkSize := 4) (maxDirs := 600) (maxBound := 30720) (pruneExt := true)
  (staged := true)
  (exclude := ["wasm_fn_260", "wasm_fn_189", "wasm_fn_196", "wasm_fn_214", "wasm_fn_213"])

end LeanQbe.T.Amd64.AriscaCertWasmGuestS20
