/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS09
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG09

/-! # Amd64 Guest Cert Shard G09 (`GuestFlatS09`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG09

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG09

guest_o0_cert! f0 GuestFlatS09.flat.f0
  (hints := hint_wasm_fn_83) (ext := ext_wasm_fn_83)

guest_o0_cert! f1 GuestFlatS09.flat.f1
  (hints := hint_wasm_fn_81) (ext := ext_wasm_fn_81)

guest_o0_cert! f2 GuestFlatS09.flat.f2
  (hints := hint_wasm_fn_86) (ext := ext_wasm_fn_86)

guest_o0_cert! f3 GuestFlatS09.flat.f3
  (hints := hint_wasm_fn_89) (ext := ext_wasm_fn_89)

guest_o0_cert! f4 GuestFlatS09.flat.f4
  (hints := hint_wasm_fn_88) (ext := ext_wasm_fn_88)

guest_o0_cert! f5 GuestFlatS09.flat.f5
  (hints := hint_wasm_fn_87) (ext := ext_wasm_fn_87)

guest_o0_cert! f6 GuestFlatS09.flat.f6
  (hints := hint_wasm_fn_96) (ext := ext_wasm_fn_96)

guest_o0_cert! f7 GuestFlatS09.flat.f7
  (hints := hint_wasm_fn_95) (ext := ext_wasm_fn_95)

guest_o0_cert! f8 GuestFlatS09.flat.f8
  (hints := hint_wasm_fn_97) (ext := ext_wasm_fn_97)

guest_o0_cert! f9 GuestFlatS09.flat.f9
  (hints := hint_wasm_fn_98) (ext := ext_wasm_fn_98)

guest_o0_cert! f10 GuestFlatS09.flat.f10
  (hints := hint_wasm_fn_104) (ext := ext_wasm_fn_104)

guest_o0_cert! f11 GuestFlatS09.flat.f11
  (hints := hint_wasm_fn_107) (ext := ext_wasm_fn_107)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS09.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG09
