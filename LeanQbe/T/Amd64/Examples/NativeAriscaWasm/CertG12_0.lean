/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS12
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG12

/-! # Amd64 Guest Cert Sub-Shard G12_0 (`2` fn(s), `989` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG12_0

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG12

set_option maxRecDepth 2048 in
guest_o0_cert! f0 GuestFlatS12.flat.f0
  (hints := hint_wasm_fn_148) (ext := ext_wasm_fn_148)

set_option maxRecDepth 2048 in
guest_o0_cert! f1 GuestFlatS12.flat.f1
  (hints := hint_wasm_fn_147) (ext := ext_wasm_fn_147)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG12_0
