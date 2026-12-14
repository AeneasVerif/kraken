/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS24
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG24

/-! # Amd64 Guest Cert Shard G24 (`GuestFlatS24`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG24

guest_o0_cert! f0 GuestFlatS24.flat.f0
  (hints := hint_wasm_fn_169) (ext := ext_wasm_fn_169)

guest_o0_cert! f1 GuestFlatS24.flat.f1
  (hints := hint_wasm_fn_162) (ext := ext_wasm_fn_162)

guest_o0_cert! f2 GuestFlatS24.flat.f2
  (hints := hint_wasm_fn_161) (ext := ext_wasm_fn_161)

guest_o0_cert! f3 GuestFlatS24.flat.f3
  (hints := hint_wasm_fn_160) (ext := ext_wasm_fn_160)

guest_o0_cert! f4 GuestFlatS24.flat.f4
  (hints := hint_wasm_fn_215) (ext := ext_wasm_fn_215)

guest_o0_cert! f5 GuestFlatS24.flat.f5
  (hints := hint_wasm_fn_279) (ext := ext_wasm_fn_279)

guest_o0_cert! f6 GuestFlatS24.flat.f6
  (hints := hint_wasm_fn_280) (ext := ext_wasm_fn_280)

guest_o0_cert! f7 GuestFlatS24.flat.f7
  (hints := hint_wasm_fn_278) (ext := ext_wasm_fn_278)

guest_o0_cert! f8 GuestFlatS24.flat.f8
  (hints := hint_wasm_fn_277) (ext := ext_wasm_fn_277)

guest_o0_cert! f9 GuestFlatS24.flat.f9
  (hints := hint_wasm_fn_282) (ext := ext_wasm_fn_282)

guest_o0_cert! f10 GuestFlatS24.flat.f10
  (hints := hint_wasm_fn_286) (ext := ext_wasm_fn_286)

guest_o0_cert! f11 GuestFlatS24.flat.f11
  (hints := hint_wasm_fn_287) (ext := ext_wasm_fn_287)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS24.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24
