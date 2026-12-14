/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS18
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG18

/-! # Amd64 Guest Cert Shard G18 (`GuestFlatS18`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG18

guest_o0_cert! f0 GuestFlatS18.flat.f0
  (hints := hint_wasm_fn_253) (ext := ext_wasm_fn_253)

guest_o0_cert! f1 GuestFlatS18.flat.f1
  (hints := hint_wasm_fn_225) (ext := ext_wasm_fn_225)

guest_o0_cert! f2 GuestFlatS18.flat.f2
  (hints := hint_wasm_fn_257) (ext := ext_wasm_fn_257)

guest_o0_cert! f3 GuestFlatS18.flat.f3
  (hints := hint_wasm_fn_256) (ext := ext_wasm_fn_256)

guest_o0_cert! f4 GuestFlatS18.flat.f4
  (hints := hint_wasm_fn_197) (ext := ext_wasm_fn_197)

guest_o0_cert! f5 GuestFlatS18.flat.f5
  (hints := hint_wasm_fn_202) (ext := ext_wasm_fn_202)

guest_o0_cert! f6 GuestFlatS18.flat.f6
  (hints := hint_wasm_fn_252) (ext := ext_wasm_fn_252)

guest_o0_cert! f7 GuestFlatS18.flat.f7
  (hints := hint_wasm_fn_224) (ext := ext_wasm_fn_224)

guest_o0_cert! f8 GuestFlatS18.flat.f8
  (hints := hint_wasm_fn_221) (ext := ext_wasm_fn_221)

guest_o0_cert! f9 GuestFlatS18.flat.f9
  (hints := hint_wasm_fn_216) (ext := ext_wasm_fn_216)

guest_o0_cert! f10 GuestFlatS18.flat.f10
  (hints := hint_wasm_fn_212) (ext := ext_wasm_fn_212)

guest_o0_cert! f11 GuestFlatS18.flat.f11
  (hints := hint_wasm_fn_275) (ext := ext_wasm_fn_275)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS18.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18
