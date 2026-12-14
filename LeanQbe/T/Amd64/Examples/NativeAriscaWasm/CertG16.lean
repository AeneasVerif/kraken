/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS16
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG16

/-! # Amd64 Guest Cert Shard G16 (`GuestFlatS16`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG16

guest_o0_cert! f0 GuestFlatS16.flat.f0
  (hints := hint_wasm_fn_185) (ext := ext_wasm_fn_185)

guest_o0_cert! f1 GuestFlatS16.flat.f1
  (hints := hint_wasm_fn_246) (ext := ext_wasm_fn_246)

guest_o0_cert! f2 GuestFlatS16.flat.f2
  (hints := hint_wasm_fn_249) (ext := ext_wasm_fn_249)

guest_o0_cert! f3 GuestFlatS16.flat.f3
  (hints := hint_wasm_fn_243) (ext := ext_wasm_fn_243)

guest_o0_cert! f4 GuestFlatS16.flat.f4
  (hints := hint_wasm_fn_247) (ext := ext_wasm_fn_247)

guest_o0_cert! f5 GuestFlatS16.flat.f5
  (hints := hint_wasm_fn_245) (ext := ext_wasm_fn_245)

guest_o0_cert! f6 GuestFlatS16.flat.f6
  (hints := hint_wasm_fn_242) (ext := ext_wasm_fn_242)

guest_o0_cert! f7 GuestFlatS16.flat.f7
  (hints := hint_wasm_fn_238) (ext := ext_wasm_fn_238)

guest_o0_cert! f8 GuestFlatS16.flat.f8
  (hints := hint_wasm_fn_239) (ext := ext_wasm_fn_239)

guest_o0_cert! f9 GuestFlatS16.flat.f9
  (hints := hint_wasm_fn_235) (ext := ext_wasm_fn_235)

guest_o0_cert! f10 GuestFlatS16.flat.f10
  (hints := hint_wasm_fn_241) (ext := ext_wasm_fn_241)

guest_sg_cert! f11 GuestFlatS16.flat.f11
  (hints := hint_wasm_fn_237) (ext := ext_wasm_fn_237)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS16.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16
