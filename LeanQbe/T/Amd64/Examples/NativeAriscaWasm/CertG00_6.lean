/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS00
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG00

/-! # Amd64 Guest Cert Sub-Shard G00_6 (`2` fn(s), `365` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00_6

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG00

set_option maxRecDepth 2048 in
guest_o0_cert! f10 GuestFlatS00.flat.f10
  (hints := hint_wasm_fn_297) (ext := ext_wasm_fn_297)

set_option maxRecDepth 2048 in
guest_o0_cert! f11 GuestFlatS00.flat.f11
  (hints := hint_wasm_fn_302) (ext := ext_wasm_fn_302)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00_6
