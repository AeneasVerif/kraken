/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS06
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG06

/-! # Amd64 Guest Cert Shard G06 (`GuestFlatS06`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG06

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG06

guest_o0_cert! f0 GuestFlatS06.flat.f0
  (hints := hint_wasm_fn_29) (ext := ext_wasm_fn_29)

guest_o0_cert! f1 GuestFlatS06.flat.f1
  (hints := hint_wasm_fn_39) (ext := ext_wasm_fn_39)

guest_o0_cert! f2 GuestFlatS06.flat.f2
  (hints := hint_wasm_fn_38) (ext := ext_wasm_fn_38)

guest_o0_cert! f3 GuestFlatS06.flat.f3
  (hints := hint_wasm_fn_28) (ext := ext_wasm_fn_28)

guest_o0_cert! f4 GuestFlatS06.flat.f4
  (hints := hint_wasm_fn_23) (ext := ext_wasm_fn_23)

guest_o0_cert! f5 GuestFlatS06.flat.f5
  (hints := hint_wasm_fn_19) (ext := ext_wasm_fn_19)

guest_o0_cert! f6 GuestFlatS06.flat.f6
  (hints := hint_wasm_fn_17) (ext := ext_wasm_fn_17)

guest_o0_cert! f7 GuestFlatS06.flat.f7
  (hints := hint_wasm_fn_15) (ext := ext_wasm_fn_15)

guest_o0_cert! f8 GuestFlatS06.flat.f8
  (hints := hint_wasm_fn_66) (ext := ext_wasm_fn_66)

guest_o0_cert! f9 GuestFlatS06.flat.f9
  (hints := hint_wasm_fn_67) (ext := ext_wasm_fn_67)

guest_o0_cert! f10 GuestFlatS06.flat.f10
  (hints := hint_wasm_fn_68) (ext := ext_wasm_fn_68)

guest_o0_cert! f11 GuestFlatS06.flat.f11
  (hints := hint_wasm_fn_69) (ext := ext_wasm_fn_69)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS06.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG06
