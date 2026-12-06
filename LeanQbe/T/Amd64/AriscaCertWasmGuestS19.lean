/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS19
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS19

/-! # `arisca_certgen_cpp.wasm` Amd64 Staged Certificate Slice S19 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestS19

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  GuestFlatS19.fns
  (hints := WasmGuestS19.hints) (ext := WasmGuestS19.ext)
  (chunkSize := 4) (maxDirs := 600) (maxBound := 30720) (pruneExt := true)
  (staged := true)
  (exclude := ["wasm_fn_274", "wasm_fn_271", "wasm_fn_272", "wasm_fn_266", "wasm_fn_267",
      "wasm_fn_264"])

end LeanQbe.T.Amd64.AriscaCertWasmGuestS19
