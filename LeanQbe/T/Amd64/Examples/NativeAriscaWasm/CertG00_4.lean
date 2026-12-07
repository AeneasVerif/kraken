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

/-! # Amd64 Guest Cert Sub-Shard G00_4 (`3` fn(s), `782` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00_4

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG00

set_option maxRecDepth 2048 in
guest_o0_cert! f5 GuestFlatS00.flat.f5
  (hints := hint_wasm_fn_289) (ext := ext_wasm_fn_289)

set_option maxRecDepth 2048 in
guest_o0_cert! f6 GuestFlatS00.flat.f6
  (hints := hint_wasm_fn_293) (ext := ext_wasm_fn_293)

set_option maxRecDepth 2048 in
guest_o0_cert! f7 GuestFlatS00.flat.f7
  (hints := hint_wasm_fn_298) (ext := ext_wasm_fn_298)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00_4
