/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS08
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG08

/-! # Amd64 Guest Cert Sub-Shard G08_4 (`2` fn(s), `815` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_4

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG08

set_option maxRecDepth 2048 in
guest_o0_cert! f5 GuestFlatS08.flat.f5
  (hints := hint_wasm_fn_99) (ext := ext_wasm_fn_99)

set_option maxRecDepth 2048 in
guest_o0_cert! f6 GuestFlatS08.flat.f6
  (hints := hint_wasm_fn_103) (ext := ext_wasm_fn_103)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_4
