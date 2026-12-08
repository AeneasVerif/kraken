/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS03
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG03

/-! # Amd64 Guest Cert Sub-Shard G03_4 (`2` fn(s), `1057` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG03_4

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG03

set_option maxRecDepth 2048 in
guest_o0_cert! f4 GuestFlatS03.flat.f4
  (hints := hint_wasm_fn_43) (ext := ext_wasm_fn_43)

set_option maxRecDepth 2048 in
guest_o0_cert! f5 GuestFlatS03.flat.f5
  (hints := hint_wasm_fn_44) (ext := ext_wasm_fn_44)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG03_4
