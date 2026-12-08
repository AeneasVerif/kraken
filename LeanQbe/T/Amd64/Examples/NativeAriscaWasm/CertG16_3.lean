/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS16
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG16

/-! # Amd64 Guest Cert Sub-Shard G16_3 (`2` fn(s), `1055` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_3

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG16

set_option maxRecDepth 2048 in
guest_o0_cert! f3 GuestFlatS16.flat.f3
  (hints := hint_wasm_fn_243) (ext := ext_wasm_fn_243)

set_option maxRecDepth 2048 in
guest_o0_cert! f4 GuestFlatS16.flat.f4
  (hints := hint_wasm_fn_247) (ext := ext_wasm_fn_247)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_3
