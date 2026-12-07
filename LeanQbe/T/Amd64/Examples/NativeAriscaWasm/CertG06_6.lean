/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS06
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG06

/-! # Amd64 Guest Cert Sub-Shard G06_6 (`2` fn(s), `912` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG06_6

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG06

set_option maxRecDepth 2048 in
guest_o0_cert! f6 GuestFlatS06.flat.f6
  (hints := hint_wasm_fn_17) (ext := ext_wasm_fn_17)

set_option maxRecDepth 2048 in
guest_o0_cert! f7 GuestFlatS06.flat.f7
  (hints := hint_wasm_fn_15) (ext := ext_wasm_fn_15)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG06_6
