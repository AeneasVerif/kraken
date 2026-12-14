/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS14
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG14

/-! # Amd64 Guest Cert Shard G14 (`GuestFlatS14`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG14

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG14

guest_o0_cert! f0 GuestFlatS14.flat.f0
  (hints := hint_wasm_fn_159) (ext := ext_wasm_fn_159)

guest_o0_cert! f1 GuestFlatS14.flat.f1
  (hints := hint_wasm_fn_143) (ext := ext_wasm_fn_143)

guest_o0_cert! f2 GuestFlatS14.flat.f2
  (hints := hint_wasm_fn_144) (ext := ext_wasm_fn_144)

guest_o0_cert! f3 GuestFlatS14.flat.f3
  (hints := hint_wasm_fn_145) (ext := ext_wasm_fn_145)

guest_o0_cert! f4 GuestFlatS14.flat.f4
  (hints := hint_wasm_fn_146) (ext := ext_wasm_fn_146)

guest_o0_cert! f5 GuestFlatS14.flat.f5
  (hints := hint_wasm_fn_156) (ext := ext_wasm_fn_156)

guest_o0_cert! f6 GuestFlatS14.flat.f6
  (hints := hint_wasm_fn_296) (ext := ext_wasm_fn_296)

guest_o0_cert! f7 GuestFlatS14.flat.f7
  (hints := hint_wasm_fn_167) (ext := ext_wasm_fn_167)

guest_o0_cert! f8 GuestFlatS14.flat.f8
  (hints := hint_wasm_fn_166) (ext := ext_wasm_fn_166)

guest_o0_cert! f9 GuestFlatS14.flat.f9
  (hints := hint_wasm_fn_193) (ext := ext_wasm_fn_193)

guest_o0_cert! f10 GuestFlatS14.flat.f10
  (hints := hint_wasm_fn_217) (ext := ext_wasm_fn_217)

guest_o0_cert! f11 GuestFlatS14.flat.f11
  (hints := hint_wasm_fn_188) (ext := ext_wasm_fn_188)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS14.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG14
