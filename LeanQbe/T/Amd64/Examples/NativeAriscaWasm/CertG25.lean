/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG25

/-! # Amd64 Guest Cert Shard G25 (`GuestFlatS25`, `10` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG25

guest_o0_cert! f0 GuestFlatS25.flat.f0
  (hints := hint_wasm_fn_284) (ext := ext_wasm_fn_284)

guest_o0_cert! f1 GuestFlatS25.flat.f1
  (hints := hint_wasm_fn_283) (ext := ext_wasm_fn_283)

guest_o0_cert! f2 GuestFlatS25.flat.f2
  (hints := hint_wasm_fn_281) (ext := ext_wasm_fn_281)

guest_o0_cert! f3 GuestFlatS25.flat.f3
  (hints := hint_wasm_fn_285) (ext := ext_wasm_fn_285)

guest_o0_cert! f4 GuestFlatS25.flat.f4
  (hints := hint_wasm_fn_295) (ext := ext_wasm_fn_295)

guest_o0_cert! f5 GuestFlatS25.flat.f5
  (hints := hint_arisca_wasm_heap_base) (ext := ext_arisca_wasm_heap_base)

guest_o0_cert! f6 GuestFlatS25.flat.f6
  (hints := hint_wasm_fn_306) (ext := ext_wasm_fn_306)

guest_o0_cert! f7 GuestFlatS25.flat.f7
  (hints := hint_wasm_fn_307) (ext := ext_wasm_fn_307)

guest_o0_cert! f8 GuestFlatS25.flat.f8
  (hints := hint_wasm_fn_308) (ext := ext_wasm_fn_308)

guest_o0_cert! f9 GuestFlatS25.flat.f9
  (hints := hint_arisca_wasm_solve_aig) (ext := ext_arisca_wasm_solve_aig)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS25.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25
