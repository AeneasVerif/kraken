/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS12
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG12

/-! # Amd64 Guest Cert Shard G12 (`GuestFlatS12`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG12

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG12

guest_o0_cert! f0 GuestFlatS12.flat.f0
  (hints := hint_wasm_fn_148) (ext := ext_wasm_fn_148)

guest_o0_cert! f1 GuestFlatS12.flat.f1
  (hints := hint_wasm_fn_147) (ext := ext_wasm_fn_147)

guest_o0_cert! f2 GuestFlatS12.flat.f2
  (hints := hint_wasm_fn_149) (ext := ext_wasm_fn_149)

guest_o0_cert! f3 GuestFlatS12.flat.f3
  (hints := hint_wasm_fn_133) (ext := ext_wasm_fn_133)

guest_o0_cert! f4 GuestFlatS12.flat.f4
  (hints := hint_wasm_fn_155) (ext := ext_wasm_fn_155)

guest_o0_cert! f5 GuestFlatS12.flat.f5
  (hints := hint_wasm_fn_158) (ext := ext_wasm_fn_158)

guest_sg_cert! f6 GuestFlatS12.flat.f6
  (hints := hint_wasm_fn_157) (ext := ext_wasm_fn_157)

guest_o0_cert! f7 GuestFlatS12.flat.f7
  (hints := hint_wasm_fn_154) (ext := ext_wasm_fn_154)

guest_o0_cert! f8 GuestFlatS12.flat.f8
  (hints := hint_wasm_fn_152) (ext := ext_wasm_fn_152)

guest_o0_cert! f9 GuestFlatS12.flat.f9
  (hints := hint_wasm_fn_153) (ext := ext_wasm_fn_153)

guest_sg_cert! f10 GuestFlatS12.flat.f10
  (hints := hint_wasm_fn_151) (ext := ext_wasm_fn_151)

guest_o0_cert! f11 GuestFlatS12.flat.f11
  (hints := hint_wasm_fn_150) (ext := ext_wasm_fn_150)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS12.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG12
