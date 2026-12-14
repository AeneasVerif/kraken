/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS00
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG00

/-! # Amd64 Guest Cert Shard G00 (`GuestFlatS00`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG00

guest_o0_cert! f0 GuestFlatS00.flat.f0
  (hints := hint___init_data) (ext := ext___init_data)

guest_o0_cert! f1 GuestFlatS00.flat.f1
  (hints := hint_wasm_fn_292) (ext := ext_wasm_fn_292)

guest_o0_cert! f2 GuestFlatS00.flat.f2
  (hints := hint_wasm_fn_294) (ext := ext_wasm_fn_294)

guest_o0_cert! f3 GuestFlatS00.flat.f3
  (hints := hint_wasm_fn_301) (ext := ext_wasm_fn_301)

guest_o0_cert! f4 GuestFlatS00.flat.f4
  (hints := hint_wasm_fn_290) (ext := ext_wasm_fn_290)

guest_o0_cert! f5 GuestFlatS00.flat.f5
  (hints := hint_wasm_fn_289) (ext := ext_wasm_fn_289)

guest_o0_cert! f6 GuestFlatS00.flat.f6
  (hints := hint_wasm_fn_293) (ext := ext_wasm_fn_293)

guest_o0_cert! f7 GuestFlatS00.flat.f7
  (hints := hint_wasm_fn_298) (ext := ext_wasm_fn_298)

guest_o0_cert! f8 GuestFlatS00.flat.f8
  (hints := hint_wasm_fn_299) (ext := ext_wasm_fn_299)

guest_o0_cert! f9 GuestFlatS00.flat.f9
  (hints := hint_wasm_fn_300) (ext := ext_wasm_fn_300)

guest_o0_cert! f10 GuestFlatS00.flat.f10
  (hints := hint_wasm_fn_297) (ext := ext_wasm_fn_297)

guest_o0_cert! f11 GuestFlatS00.flat.f11
  (hints := hint_wasm_fn_302) (ext := ext_wasm_fn_302)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS00.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00
