/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS13
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS13

/-! # `arisca_certgen_cpp.wasm` Amd64 Staged Certificate Slice S13 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestS13

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  GuestFlatS13.fns
  (hints := WasmGuestS13.hints) (ext := WasmGuestS13.ext)
  (chunkSize := 4) (maxDirs := 600) (maxBound := 30720) (pruneExt := true)
  (staged := true)
  (exclude := ["wasm_fn_134", "wasm_fn_130", "wasm_fn_138", "wasm_fn_139", "wasm_fn_142"])

end LeanQbe.T.Amd64.AriscaCertWasmGuestS13
