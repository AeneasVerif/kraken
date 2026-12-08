/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS18
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG18

/-! # Amd64 Guest Cert Sub-Shard G18_4 (`2` fn(s), `693` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_4

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG18

set_option maxRecDepth 2048 in
guest_o0_cert! f4 GuestFlatS18.flat.f4
  (hints := hint_wasm_fn_197) (ext := ext_wasm_fn_197)

set_option maxRecDepth 2048 in
guest_o0_cert! f5 GuestFlatS18.flat.f5
  (hints := hint_wasm_fn_202) (ext := ext_wasm_fn_202)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_4
