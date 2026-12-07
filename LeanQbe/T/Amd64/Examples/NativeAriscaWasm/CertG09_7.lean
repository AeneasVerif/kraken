/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS09
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG09

/-! # Amd64 Guest Cert Sub-Shard G09_7 (`3` fn(s), `958` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG09_7

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG09

set_option maxRecDepth 2048 in
guest_o0_cert! f7 GuestFlatS09.flat.f7
  (hints := hint_wasm_fn_95) (ext := ext_wasm_fn_95)

set_option maxRecDepth 2048 in
guest_o0_cert! f8 GuestFlatS09.flat.f8
  (hints := hint_wasm_fn_97) (ext := ext_wasm_fn_97)

set_option maxRecDepth 2048 in
guest_o0_cert! f9 GuestFlatS09.flat.f9
  (hints := hint_wasm_fn_98) (ext := ext_wasm_fn_98)

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG09_7
