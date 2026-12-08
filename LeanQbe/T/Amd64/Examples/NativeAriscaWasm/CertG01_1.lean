/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS01
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG01

/-! # Amd64 Guest Cert Sub-Shard G01_1 (`2` fn(s), `788` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_1

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG01

set_option maxRecDepth 2048 in
guest_o0_cert! f2 GuestFlatS01.flat.f2
  (hints := hint_wasm_fn_1) (ext := ext_wasm_fn_1)

set_option maxRecDepth 2048 in
guest_o0_cert! f3 GuestFlatS01.flat.f3
  (hints := hint_wasm_fn_288) (ext := ext_wasm_fn_288)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_1
