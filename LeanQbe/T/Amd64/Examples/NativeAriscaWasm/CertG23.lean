/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS23
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG23

/-! # Amd64 Guest Cert Shard G23 (`GuestFlatS23`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG23

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG23

guest_o0_cert! f0 GuestFlatS23.flat.f0
  (hints := hint_wasm_fn_177) (ext := ext_wasm_fn_177)

guest_o0_cert! f1 GuestFlatS23.flat.f1
  (hints := hint_wasm_fn_170) (ext := ext_wasm_fn_170)

guest_o0_cert! f2 GuestFlatS23.flat.f2
  (hints := hint_wasm_fn_180) (ext := ext_wasm_fn_180)

guest_o0_cert! f3 GuestFlatS23.flat.f3
  (hints := hint_wasm_fn_183) (ext := ext_wasm_fn_183)

guest_o0_cert! f4 GuestFlatS23.flat.f4
  (hints := hint_wasm_fn_184) (ext := ext_wasm_fn_184)

guest_o0_cert! f5 GuestFlatS23.flat.f5
  (hints := hint_wasm_fn_182) (ext := ext_wasm_fn_182)

guest_o0_cert! f6 GuestFlatS23.flat.f6
  (hints := hint_wasm_fn_179) (ext := ext_wasm_fn_179)

guest_o0_cert! f7 GuestFlatS23.flat.f7
  (hints := hint_wasm_fn_178) (ext := ext_wasm_fn_178)

guest_o0_cert! f8 GuestFlatS23.flat.f8
  (hints := hint_wasm_fn_171) (ext := ext_wasm_fn_171)

guest_o0_cert! f9 GuestFlatS23.flat.f9
  (hints := hint_wasm_fn_163) (ext := ext_wasm_fn_163)

guest_o0_cert! f10 GuestFlatS23.flat.f10
  (hints := hint_wasm_fn_176) (ext := ext_wasm_fn_176)

guest_o0_cert! f11 GuestFlatS23.flat.f11
  (hints := hint_wasm_fn_168) (ext := ext_wasm_fn_168)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS23.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG23
