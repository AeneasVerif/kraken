/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS24
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG24

/-! # Amd64 Guest Cert Sub-Shard G24_3 (`3` fn(s), `519` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_3

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG24

set_option maxRecDepth 2048 in
guest_o0_cert! f3 GuestFlatS24.flat.f3
  (hints := hint_wasm_fn_160) (ext := ext_wasm_fn_160)

set_option maxRecDepth 2048 in
guest_o0_cert! f4 GuestFlatS24.flat.f4
  (hints := hint_wasm_fn_215) (ext := ext_wasm_fn_215)

set_option maxRecDepth 2048 in
guest_o0_cert! f5 GuestFlatS24.flat.f5
  (hints := hint_wasm_fn_279) (ext := ext_wasm_fn_279)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_3
