/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS07
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG07

/-! # Amd64 Guest Cert Shard G07 (`GuestFlatS07`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG07

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG07

guest_o0_cert! f0 GuestFlatS07.flat.f0
  (hints := hint_wasm_fn_70) (ext := ext_wasm_fn_70)

guest_o0_cert! f1 GuestFlatS07.flat.f1
  (hints := hint_wasm_fn_74) (ext := ext_wasm_fn_74)

guest_o0_cert! f2 GuestFlatS07.flat.f2
  (hints := hint_wasm_fn_78) (ext := ext_wasm_fn_78)

guest_o0_cert! f3 GuestFlatS07.flat.f3
  (hints := hint_wasm_fn_72) (ext := ext_wasm_fn_72)

guest_o0_cert! f4 GuestFlatS07.flat.f4
  (hints := hint_wasm_fn_73) (ext := ext_wasm_fn_73)

guest_o0_cert! f5 GuestFlatS07.flat.f5
  (hints := hint_wasm_fn_71) (ext := ext_wasm_fn_71)

guest_o0_cert! f6 GuestFlatS07.flat.f6
  (hints := hint_wasm_fn_75) (ext := ext_wasm_fn_75)

guest_o0_cert! f7 GuestFlatS07.flat.f7
  (hints := hint_wasm_fn_77) (ext := ext_wasm_fn_77)

guest_o0_cert! f8 GuestFlatS07.flat.f8
  (hints := hint_wasm_fn_76) (ext := ext_wasm_fn_76)

guest_o0_cert! f9 GuestFlatS07.flat.f9
  (hints := hint_wasm_fn_79) (ext := ext_wasm_fn_79)

guest_o0_cert! f10 GuestFlatS07.flat.f10
  (hints := hint_wasm_fn_80) (ext := ext_wasm_fn_80)

guest_o0_cert! f11 GuestFlatS07.flat.f11
  (hints := hint_wasm_fn_82) (ext := ext_wasm_fn_82)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS07.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG07
