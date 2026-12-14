/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS13
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG13

/-! # Amd64 Guest Cert Shard G13 (`GuestFlatS13`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG13

guest_o0_cert! f0 GuestFlatS13.flat.f0
  (hints := hint_wasm_fn_135) (ext := ext_wasm_fn_135)

guest_o0_cert! f1 GuestFlatS13.flat.f1
  (hints := hint_wasm_fn_134) (ext := ext_wasm_fn_134)

guest_o0_cert! f2 GuestFlatS13.flat.f2
  (hints := hint_wasm_fn_132) (ext := ext_wasm_fn_132)

guest_sg_cert! f3 GuestFlatS13.flat.f3
  (hints := hint_wasm_fn_131) (ext := ext_wasm_fn_131)

guest_o0_cert! f4 GuestFlatS13.flat.f4
  (hints := hint_wasm_fn_130) (ext := ext_wasm_fn_130)

guest_o0_cert! f5 GuestFlatS13.flat.f5
  (hints := hint_wasm_fn_136) (ext := ext_wasm_fn_136)

guest_o0_cert! f6 GuestFlatS13.flat.f6
  (hints := hint_wasm_fn_137) (ext := ext_wasm_fn_137)

guest_o0_cert! f7 GuestFlatS13.flat.f7
  (hints := hint_wasm_fn_138) (ext := ext_wasm_fn_138)

guest_o0_cert! f8 GuestFlatS13.flat.f8
  (hints := hint_wasm_fn_139) (ext := ext_wasm_fn_139)

guest_o0_cert! f9 GuestFlatS13.flat.f9
  (hints := hint_wasm_fn_141) (ext := ext_wasm_fn_141)

guest_o0_cert! f10 GuestFlatS13.flat.f10
  (hints := hint_wasm_fn_140) (ext := ext_wasm_fn_140)

guest_o0_cert! f11 GuestFlatS13.flat.f11
  (hints := hint_wasm_fn_142) (ext := ext_wasm_fn_142)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS13.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13
