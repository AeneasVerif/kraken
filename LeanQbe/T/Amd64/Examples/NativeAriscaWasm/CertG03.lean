/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS03
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG03

/-! # Amd64 Guest Cert Shard G03 (`GuestFlatS03`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG03

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG03

guest_o0_cert! f0 GuestFlatS03.flat.f0
  (hints := hint_wasm_fn_62) (ext := ext_wasm_fn_62)

guest_o0_cert! f1 GuestFlatS03.flat.f1
  (hints := hint_wasm_fn_63) (ext := ext_wasm_fn_63)

guest_o0_cert! f2 GuestFlatS03.flat.f2
  (hints := hint_wasm_fn_60) (ext := ext_wasm_fn_60)

guest_o0_cert! f3 GuestFlatS03.flat.f3
  (hints := hint_wasm_fn_27) (ext := ext_wasm_fn_27)

guest_o0_cert! f4 GuestFlatS03.flat.f4
  (hints := hint_wasm_fn_43) (ext := ext_wasm_fn_43)

guest_o0_cert! f5 GuestFlatS03.flat.f5
  (hints := hint_wasm_fn_44) (ext := ext_wasm_fn_44)

guest_o0_cert! f6 GuestFlatS03.flat.f6
  (hints := hint_wasm_fn_42) (ext := ext_wasm_fn_42)

guest_o0_cert! f7 GuestFlatS03.flat.f7
  (hints := hint_wasm_fn_37) (ext := ext_wasm_fn_37)

guest_o0_cert! f8 GuestFlatS03.flat.f8
  (hints := hint_wasm_fn_26) (ext := ext_wasm_fn_26)

guest_o0_cert! f9 GuestFlatS03.flat.f9
  (hints := hint_wasm_fn_20) (ext := ext_wasm_fn_20)

guest_o0_cert! f10 GuestFlatS03.flat.f10
  (hints := hint_wasm_fn_34) (ext := ext_wasm_fn_34)

guest_o0_cert! f11 GuestFlatS03.flat.f11
  (hints := hint_wasm_fn_35) (ext := ext_wasm_fn_35)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS03.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG03
