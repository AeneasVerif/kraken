/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS23
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS05

/-! # `arisca_certgen_cpp.wasm` Arm64 Staged Certificate Slice S23 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestS23

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  GuestFlatS23.fns
  (hints := WasmGuestS05.hintsS23) (ext := WasmGuestS05.extS23)
  (chunkSize := 4) (maxDirs := 600) (maxBound := 30720) (pruneExt := true)
  (staged := true)
  (exclude := ["wasm_fn_170", "wasm_fn_180", "wasm_fn_184", "wasm_fn_179", "wasm_fn_178",
      "wasm_fn_163"])

end LeanQbe.T.Arm64.AriscaCertWasmGuestS23
