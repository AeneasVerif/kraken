/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS17
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS03

/-! # `arisca_certgen_cpp.wasm` Arm64 Staged Certificate Slice S17 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestS17

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  GuestFlatS17.fns
  (hints := WasmGuestS03.hintsS17) (ext := WasmGuestS03.extS17)
  (chunkSize := 4) (maxDirs := 600) (maxBound := 30720) (pruneExt := true)
  (staged := true)
  (exclude := ["wasm_fn_234", "wasm_fn_228", "wasm_fn_220", "wasm_fn_226", "wasm_fn_255",
      "wasm_fn_254"])

end LeanQbe.T.Arm64.AriscaCertWasmGuestS17
