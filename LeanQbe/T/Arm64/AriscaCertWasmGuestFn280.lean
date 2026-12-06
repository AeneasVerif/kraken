/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS23
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS23

/-! # Isolated Arm64 `fn_cert!` for `wasm_fn_184` (`topo[280]`, `1056` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestFn280

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS23
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean
  GuestFlatS23.flat.f4
  (hints := hint_wasm_fn_184) (ext := ext_wasm_fn_184)
  (maxBound := 30720) (pruneExt := true) (staged := true)

end LeanQbe.T.Arm64.AriscaCertWasmGuestFn280
