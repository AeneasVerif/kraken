/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS10
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG10

/-! # Amd64 Guest Cert Shard G10 (`GuestFlatS10`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG10

guest_o0_cert! f0 GuestFlatS10.flat.f0
  (hints := hint_wasm_fn_106) (ext := ext_wasm_fn_106)

guest_o0_cert! f1 GuestFlatS10.flat.f1
  (hints := hint_wasm_fn_105) (ext := ext_wasm_fn_105)

guest_o0_cert! f2 GuestFlatS10.flat.f2
  (hints := hint_wasm_fn_108) (ext := ext_wasm_fn_108)

guest_o0_cert! f3 GuestFlatS10.flat.f3
  (hints := hint_wasm_fn_109) (ext := ext_wasm_fn_109)

guest_o0_cert! f4 GuestFlatS10.flat.f4
  (hints := hint_wasm_fn_110) (ext := ext_wasm_fn_110)

guest_o0_cert! f5 GuestFlatS10.flat.f5
  (hints := hint_wasm_fn_112) (ext := ext_wasm_fn_112)

guest_o0_cert! f6 GuestFlatS10.flat.f6
  (hints := hint_wasm_fn_113) (ext := ext_wasm_fn_113)

guest_o0_cert! f7 GuestFlatS10.flat.f7
  (hints := hint_wasm_fn_111) (ext := ext_wasm_fn_111)

guest_o0_cert! f8 GuestFlatS10.flat.f8
  (hints := hint_wasm_fn_114) (ext := ext_wasm_fn_114)

guest_o0_cert! f9 GuestFlatS10.flat.f9
  (hints := hint_wasm_fn_115) (ext := ext_wasm_fn_115)

guest_o0_cert! f10 GuestFlatS10.flat.f10
  (hints := hint_wasm_fn_117) (ext := ext_wasm_fn_117)

guest_o0_cert! f11 GuestFlatS10.flat.f11
  (hints := hint_wasm_fn_118) (ext := ext_wasm_fn_118)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS10.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10
