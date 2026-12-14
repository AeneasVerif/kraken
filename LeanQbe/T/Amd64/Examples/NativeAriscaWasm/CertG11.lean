/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS11
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG11

/-! # Amd64 Guest Cert Shard G11 (`GuestFlatS11`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG11

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG11

guest_o0_cert! f0 GuestFlatS11.flat.f0
  (hints := hint_wasm_fn_116) (ext := ext_wasm_fn_116)

guest_o0_cert! f1 GuestFlatS11.flat.f1
  (hints := hint_wasm_fn_119) (ext := ext_wasm_fn_119)

guest_o0_cert! f2 GuestFlatS11.flat.f2
  (hints := hint_wasm_fn_120) (ext := ext_wasm_fn_120)

guest_o0_cert! f3 GuestFlatS11.flat.f3
  (hints := hint_wasm_fn_121) (ext := ext_wasm_fn_121)

guest_o0_cert! f4 GuestFlatS11.flat.f4
  (hints := hint_wasm_fn_123) (ext := ext_wasm_fn_123)

guest_o0_cert! f5 GuestFlatS11.flat.f5
  (hints := hint_wasm_fn_122) (ext := ext_wasm_fn_122)

guest_o0_cert! f6 GuestFlatS11.flat.f6
  (hints := hint_wasm_fn_124) (ext := ext_wasm_fn_124)

guest_o0_cert! f7 GuestFlatS11.flat.f7
  (hints := hint_wasm_fn_125) (ext := ext_wasm_fn_125)

guest_o0_cert! f8 GuestFlatS11.flat.f8
  (hints := hint_wasm_fn_128) (ext := ext_wasm_fn_128)

guest_o0_cert! f9 GuestFlatS11.flat.f9
  (hints := hint_wasm_fn_127) (ext := ext_wasm_fn_127)

guest_o0_cert! f10 GuestFlatS11.flat.f10
  (hints := hint_wasm_fn_126) (ext := ext_wasm_fn_126)

guest_o0_cert! f11 GuestFlatS11.flat.f11
  (hints := hint_wasm_fn_129) (ext := ext_wasm_fn_129)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS11.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG11
