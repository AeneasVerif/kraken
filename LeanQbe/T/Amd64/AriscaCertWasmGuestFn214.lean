/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS17
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS17

/-! # Isolated Amd64 `fn_cert!` for `wasm_fn_255` (`topo[214]`, `736` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestFn214

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS17
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  GuestFlatS17.flat.f10
  (hints := hint_wasm_fn_255) (ext := ext_wasm_fn_255)
  (maxBound := 30720) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64.AriscaCertWasmGuestFn214
