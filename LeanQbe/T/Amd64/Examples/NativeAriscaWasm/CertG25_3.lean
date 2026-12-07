/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG25

/-! # Amd64 Guest Cert Sub-Shard G25_3 (`3` fn(s), `292` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_3

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG25

set_option maxRecDepth 2048 in
guest_o0_cert! f3 GuestFlatS25.flat.f3
  (hints := hint_wasm_fn_285) (ext := ext_wasm_fn_285)

set_option maxRecDepth 2048 in
guest_o0_cert! f4 GuestFlatS25.flat.f4
  (hints := hint_wasm_fn_295) (ext := ext_wasm_fn_295)

set_option maxRecDepth 2048 in
guest_o0_cert! f5 GuestFlatS25.flat.f5
  (hints := hint_arisca_wasm_heap_base) (ext := ext_arisca_wasm_heap_base)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_3
