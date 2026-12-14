/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS02
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG02

/-! # Amd64 Guest Cert Shard G02 (`GuestFlatS02`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG02

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG02

guest_o0_cert! f0 GuestFlatS02.flat.f0
  (hints := hint_wasm_fn_13) (ext := ext_wasm_fn_13)

guest_o0_cert! f1 GuestFlatS02.flat.f1
  (hints := hint_wasm_fn_21) (ext := ext_wasm_fn_21)

guest_o0_cert! f2 GuestFlatS02.flat.f2
  (hints := hint_wasm_fn_11) (ext := ext_wasm_fn_11)

guest_o0_cert! f3 GuestFlatS02.flat.f3
  (hints := hint_wasm_fn_9) (ext := ext_wasm_fn_9)

guest_o0_cert! f4 GuestFlatS02.flat.f4
  (hints := hint_wasm_fn_10) (ext := ext_wasm_fn_10)

guest_o0_cert! f5 GuestFlatS02.flat.f5
  (hints := hint_wasm_fn_8) (ext := ext_wasm_fn_8)

guest_o0_cert! f6 GuestFlatS02.flat.f6
  (hints := hint_wasm_fn_14) (ext := ext_wasm_fn_14)

guest_o0_cert! f7 GuestFlatS02.flat.f7
  (hints := hint_wasm_fn_16) (ext := ext_wasm_fn_16)

guest_o0_cert! f8 GuestFlatS02.flat.f8
  (hints := hint_wasm_fn_18) (ext := ext_wasm_fn_18)

guest_o0_cert! f9 GuestFlatS02.flat.f9
  (hints := hint_wasm_fn_61) (ext := ext_wasm_fn_61)

guest_o0_cert! f10 GuestFlatS02.flat.f10
  (hints := hint_wasm_fn_64) (ext := ext_wasm_fn_64)

guest_o0_cert! f11 GuestFlatS02.flat.f11
  (hints := hint_wasm_fn_65) (ext := ext_wasm_fn_65)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS02.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG02
