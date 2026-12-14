/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS20
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG20

/-! # Amd64 Guest Cert Shard G20 (`GuestFlatS20`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG20

guest_o0_cert! f0 GuestFlatS20.flat.f0
  (hints := hint_wasm_fn_260) (ext := ext_wasm_fn_260)

guest_o0_cert! f1 GuestFlatS20.flat.f1
  (hints := hint_wasm_fn_172) (ext := ext_wasm_fn_172)

guest_o0_cert! f2 GuestFlatS20.flat.f2
  (hints := hint_wasm_fn_189) (ext := ext_wasm_fn_189)

guest_o0_cert! f3 GuestFlatS20.flat.f3
  (hints := hint_wasm_fn_174) (ext := ext_wasm_fn_174)

guest_o0_cert! f4 GuestFlatS20.flat.f4
  (hints := hint_wasm_fn_196) (ext := ext_wasm_fn_196)

guest_o0_cert! f5 GuestFlatS20.flat.f5
  (hints := hint_wasm_fn_195) (ext := ext_wasm_fn_195)

guest_o0_cert! f6 GuestFlatS20.flat.f6
  (hints := hint_wasm_fn_187) (ext := ext_wasm_fn_187)

guest_o0_cert! f7 GuestFlatS20.flat.f7
  (hints := hint_wasm_fn_194) (ext := ext_wasm_fn_194)

guest_o0_cert! f8 GuestFlatS20.flat.f8
  (hints := hint_wasm_fn_181) (ext := ext_wasm_fn_181)

guest_o0_cert! f9 GuestFlatS20.flat.f9
  (hints := hint_wasm_fn_219) (ext := ext_wasm_fn_219)

guest_o0_cert! f10 GuestFlatS20.flat.f10
  (hints := hint_wasm_fn_214) (ext := ext_wasm_fn_214)

guest_o0_cert! f11 GuestFlatS20.flat.f11
  (hints := hint_wasm_fn_213) (ext := ext_wasm_fn_213)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS20.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20
