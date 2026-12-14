/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS05
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG05

/-! # Amd64 Guest Cert Shard G05 (`GuestFlatS05`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG05

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG05

guest_o0_cert! f0 GuestFlatS05.flat.f0
  (hints := hint_wasm_fn_53) (ext := ext_wasm_fn_53)

guest_o0_cert! f1 GuestFlatS05.flat.f1
  (hints := hint_wasm_fn_55) (ext := ext_wasm_fn_55)

guest_o0_cert! f2 GuestFlatS05.flat.f2
  (hints := hint_wasm_fn_52) (ext := ext_wasm_fn_52)

guest_o0_cert! f3 GuestFlatS05.flat.f3
  (hints := hint_wasm_fn_50) (ext := ext_wasm_fn_50)

guest_o0_cert! f4 GuestFlatS05.flat.f4
  (hints := hint_wasm_fn_47) (ext := ext_wasm_fn_47)

guest_o0_cert! f5 GuestFlatS05.flat.f5
  (hints := hint_wasm_fn_31) (ext := ext_wasm_fn_31)

guest_o0_cert! f6 GuestFlatS05.flat.f6
  (hints := hint_wasm_fn_24) (ext := ext_wasm_fn_24)

guest_o0_cert! f7 GuestFlatS05.flat.f7
  (hints := hint_wasm_fn_25) (ext := ext_wasm_fn_25)

guest_o0_cert! f8 GuestFlatS05.flat.f8
  (hints := hint_wasm_fn_46) (ext := ext_wasm_fn_46)

guest_o0_cert! f9 GuestFlatS05.flat.f9
  (hints := hint_wasm_fn_41) (ext := ext_wasm_fn_41)

guest_o0_cert! f10 GuestFlatS05.flat.f10
  (hints := hint_wasm_fn_30) (ext := ext_wasm_fn_30)

guest_o0_cert! f11 GuestFlatS05.flat.f11
  (hints := hint_wasm_fn_40) (ext := ext_wasm_fn_40)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS05.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG05
