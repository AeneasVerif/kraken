/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS08
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG08

/-! # Amd64 Guest Cert Shard G08 (`GuestFlatS08`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG08

guest_o0_cert! f0 GuestFlatS08.flat.f0
  (hints := hint_wasm_fn_91) (ext := ext_wasm_fn_91)

guest_o0_cert! f1 GuestFlatS08.flat.f1
  (hints := hint_wasm_fn_94) (ext := ext_wasm_fn_94)

guest_o0_cert! f2 GuestFlatS08.flat.f2
  (hints := hint_wasm_fn_101) (ext := ext_wasm_fn_101)

guest_o0_cert! f3 GuestFlatS08.flat.f3
  (hints := hint_wasm_fn_100) (ext := ext_wasm_fn_100)

guest_o0_cert! f4 GuestFlatS08.flat.f4
  (hints := hint_wasm_fn_84) (ext := ext_wasm_fn_84)

guest_o0_cert! f5 GuestFlatS08.flat.f5
  (hints := hint_wasm_fn_99) (ext := ext_wasm_fn_99)

guest_o0_cert! f6 GuestFlatS08.flat.f6
  (hints := hint_wasm_fn_103) (ext := ext_wasm_fn_103)

guest_o0_cert! f7 GuestFlatS08.flat.f7
  (hints := hint_wasm_fn_93) (ext := ext_wasm_fn_93)

guest_o0_cert! f8 GuestFlatS08.flat.f8
  (hints := hint_wasm_fn_90) (ext := ext_wasm_fn_90)

guest_o0_cert! f9 GuestFlatS08.flat.f9
  (hints := hint_wasm_fn_92) (ext := ext_wasm_fn_92)

guest_o0_cert! f10 GuestFlatS08.flat.f10
  (hints := hint_wasm_fn_102) (ext := ext_wasm_fn_102)

guest_o0_cert! f11 GuestFlatS08.flat.f11
  (hints := hint_wasm_fn_85) (ext := ext_wasm_fn_85)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS08.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08
