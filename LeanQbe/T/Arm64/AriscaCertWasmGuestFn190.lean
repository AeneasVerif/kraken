/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS15
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS15

/-! # Isolated Arm64 `fn_cert!` for `wasm_fn_230` (`topo[190]`, `1308` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestFn190

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS15
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean
  GuestFlatS15.flat.f10
  (hints := hint_wasm_fn_230) (ext := ext_wasm_fn_230)
  (maxBound := 30720) (pruneExt := true) (staged := true)

end LeanQbe.T.Arm64.AriscaCertWasmGuestFn190
