/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS22
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG22

/-! # Amd64 Guest Cert Shard G22 (`GuestFlatS22`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG22

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG22

guest_o0_cert! f0 GuestFlatS22.flat.f0
  (hints := hint_wasm_fn_191) (ext := ext_wasm_fn_191)

guest_o0_cert! f1 GuestFlatS22.flat.f1
  (hints := hint_wasm_fn_199) (ext := ext_wasm_fn_199)

guest_o0_cert! f2 GuestFlatS22.flat.f2
  (hints := hint_wasm_fn_198) (ext := ext_wasm_fn_198)

guest_o0_cert! f3 GuestFlatS22.flat.f3
  (hints := hint_wasm_fn_190) (ext := ext_wasm_fn_190)

guest_o0_cert! f4 GuestFlatS22.flat.f4
  (hints := hint_wasm_fn_186) (ext := ext_wasm_fn_186)

guest_o0_cert! f5 GuestFlatS22.flat.f5
  (hints := hint_wasm_fn_173) (ext := ext_wasm_fn_173)

guest_o0_cert! f6 GuestFlatS22.flat.f6
  (hints := hint_wasm_fn_263) (ext := ext_wasm_fn_263)

guest_o0_cert! f7 GuestFlatS22.flat.f7
  (hints := hint_wasm_fn_259) (ext := ext_wasm_fn_259)

guest_o0_cert! f8 GuestFlatS22.flat.f8
  (hints := hint_wasm_fn_175) (ext := ext_wasm_fn_175)

guest_o0_cert! f9 GuestFlatS22.flat.f9
  (hints := hint_wasm_fn_303) (ext := ext_wasm_fn_303)

guest_o0_cert! f10 GuestFlatS22.flat.f10
  (hints := hint_wasm_fn_165) (ext := ext_wasm_fn_165)

guest_o0_cert! f11 GuestFlatS22.flat.f11
  (hints := hint_wasm_fn_164) (ext := ext_wasm_fn_164)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS22.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG22
