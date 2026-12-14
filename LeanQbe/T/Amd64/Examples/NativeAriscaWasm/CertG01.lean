/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS01
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG01

/-! # Amd64 Guest Cert Shard G01 (`GuestFlatS01`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG01

guest_o0_cert! f0 GuestFlatS01.flat.f0
  (hints := hint_wasm_fn_0) (ext := ext_wasm_fn_0)

guest_o0_cert! f1 GuestFlatS01.flat.f1
  (hints := hint_wasm_fn_2) (ext := ext_wasm_fn_2)

guest_o0_cert! f2 GuestFlatS01.flat.f2
  (hints := hint_wasm_fn_1) (ext := ext_wasm_fn_1)

guest_o0_cert! f3 GuestFlatS01.flat.f3
  (hints := hint_wasm_fn_288) (ext := ext_wasm_fn_288)

guest_o0_cert! f4 GuestFlatS01.flat.f4
  (hints := hint_wasm_fn_291) (ext := ext_wasm_fn_291)

guest_o0_cert! f5 GuestFlatS01.flat.f5
  (hints := hint_wasm_fn_3) (ext := ext_wasm_fn_3)

guest_o0_cert! f6 GuestFlatS01.flat.f6
  (hints := hint_wasm_fn_5) (ext := ext_wasm_fn_5)

guest_o0_cert! f7 GuestFlatS01.flat.f7
  (hints := hint_wasm_fn_4) (ext := ext_wasm_fn_4)

guest_o0_cert! f8 GuestFlatS01.flat.f8
  (hints := hint_wasm_fn_6) (ext := ext_wasm_fn_6)

guest_o0_cert! f9 GuestFlatS01.flat.f9
  (hints := hint_wasm_fn_7) (ext := ext_wasm_fn_7)

guest_o0_cert! f10 GuestFlatS01.flat.f10
  (hints := hint_wasm_fn_12) (ext := ext_wasm_fn_12)

guest_o0_cert! f11 GuestFlatS01.flat.f11
  (hints := hint_wasm_fn_22) (ext := ext_wasm_fn_22)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS01.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01
