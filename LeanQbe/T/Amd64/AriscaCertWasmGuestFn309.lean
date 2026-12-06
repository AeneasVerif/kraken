/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS25

/-! # Isolated Amd64 `fn_cert!` for `arisca_wasm_solve_aig` (`topo[309]`, `813` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestFn309

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS25
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  GuestFlatS25.flat.f9
  (hints := hint_arisca_wasm_solve_aig) (ext := ext_arisca_wasm_solve_aig)
  (maxBound := 30720) (pruneExt := true) (staged := true)

end LeanQbe.T.Amd64.AriscaCertWasmGuestFn309
