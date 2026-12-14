/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS04
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG04

/-! # Amd64 Guest Cert Shard G04 (`GuestFlatS04`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG04

guest_o0_cert! f0 GuestFlatS04.flat.f0
  (hints := hint_wasm_fn_45) (ext := ext_wasm_fn_45)

guest_o0_cert! f1 GuestFlatS04.flat.f1
  (hints := hint_wasm_fn_59) (ext := ext_wasm_fn_59)

guest_o0_cert! f2 GuestFlatS04.flat.f2
  (hints := hint_wasm_fn_49) (ext := ext_wasm_fn_49)

guest_o0_cert! f3 GuestFlatS04.flat.f3
  (hints := hint_wasm_fn_58) (ext := ext_wasm_fn_58)

guest_o0_cert! f4 GuestFlatS04.flat.f4
  (hints := hint_wasm_fn_57) (ext := ext_wasm_fn_57)

guest_o0_cert! f5 GuestFlatS04.flat.f5
  (hints := hint_wasm_fn_48) (ext := ext_wasm_fn_48)

guest_o0_cert! f6 GuestFlatS04.flat.f6
  (hints := hint_wasm_fn_36) (ext := ext_wasm_fn_36)

guest_o0_cert! f7 GuestFlatS04.flat.f7
  (hints := hint_wasm_fn_33) (ext := ext_wasm_fn_33)

guest_o0_cert! f8 GuestFlatS04.flat.f8
  (hints := hint_wasm_fn_32) (ext := ext_wasm_fn_32)

guest_o0_cert! f9 GuestFlatS04.flat.f9
  (hints := hint_wasm_fn_51) (ext := ext_wasm_fn_51)

guest_o0_cert! f10 GuestFlatS04.flat.f10
  (hints := hint_wasm_fn_54) (ext := ext_wasm_fn_54)

guest_o0_cert! f11 GuestFlatS04.flat.f11
  (hints := hint_wasm_fn_56) (ext := ext_wasm_fn_56)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS04.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04
