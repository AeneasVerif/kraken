/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS13
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG13

/-! # Amd64 Guest Cert Sub-Shard G13_4 (`1` fn(s), `1453` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_4

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG13

set_option maxRecDepth 2048 in
guest_o0_cert! f4 GuestFlatS13.flat.f4
  (hints := hint_wasm_fn_130) (ext := ext_wasm_fn_130)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_4
