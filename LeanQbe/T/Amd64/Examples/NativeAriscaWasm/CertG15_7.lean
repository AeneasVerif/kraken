/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS15
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG15

/-! # Amd64 Guest Cert Sub-Shard G15_7 (`2` fn(s), `848` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG15_7

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG15

set_option maxRecDepth 2048 in
guest_o0_cert! f7 GuestFlatS15.flat.f7
  (hints := hint_wasm_fn_276) (ext := ext_wasm_fn_276)

set_option maxRecDepth 2048 in
guest_o0_cert! f8 GuestFlatS15.flat.f8
  (hints := hint_wasm_fn_223) (ext := ext_wasm_fn_223)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG15_7
