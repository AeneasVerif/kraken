/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS22
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG22

/-! # Amd64 Guest Cert Sub-Shard G22_5 (`1` fn(s), `2877` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG22_5

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG22

set_option maxRecDepth 2048 in
guest_o0_cert! f5 GuestFlatS22.flat.f5
  (hints := hint_wasm_fn_173) (ext := ext_wasm_fn_173)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG22_5
