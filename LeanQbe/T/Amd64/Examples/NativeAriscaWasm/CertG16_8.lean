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

/-! # Amd64 Guest Cert Sub-Shard G16_8 (`2` fn(s), `680` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_8

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG16

set_option maxRecDepth 2048 in
guest_o0_cert! f9 GuestFlatS16.flat.f9
  (hints := hint_wasm_fn_235) (ext := ext_wasm_fn_235)

set_option maxRecDepth 2048 in
guest_o0_cert! f10 GuestFlatS16.flat.f10
  (hints := hint_wasm_fn_241) (ext := ext_wasm_fn_241)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_8
