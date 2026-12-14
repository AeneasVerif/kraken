/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS17
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG17

/-! # Amd64 Guest Cert Shard G17 (`GuestFlatS17`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG17

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG17

guest_o0_cert! f0 GuestFlatS17.flat.f0
  (hints := hint_wasm_fn_236) (ext := ext_wasm_fn_236)

guest_o0_cert! f1 GuestFlatS17.flat.f1
  (hints := hint_wasm_fn_234) (ext := ext_wasm_fn_234)

guest_o0_cert! f2 GuestFlatS17.flat.f2
  (hints := hint_wasm_fn_232) (ext := ext_wasm_fn_232)

guest_o0_cert! f3 GuestFlatS17.flat.f3
  (hints := hint_wasm_fn_229) (ext := ext_wasm_fn_229)

guest_o0_cert! f4 GuestFlatS17.flat.f4
  (hints := hint_wasm_fn_231) (ext := ext_wasm_fn_231)

guest_o0_cert! f5 GuestFlatS17.flat.f5
  (hints := hint_wasm_fn_228) (ext := ext_wasm_fn_228)

guest_o0_cert! f6 GuestFlatS17.flat.f6
  (hints := hint_wasm_fn_222) (ext := ext_wasm_fn_222)

guest_o0_cert! f7 GuestFlatS17.flat.f7
  (hints := hint_wasm_fn_220) (ext := ext_wasm_fn_220)

guest_o0_cert! f8 GuestFlatS17.flat.f8
  (hints := hint_wasm_fn_226) (ext := ext_wasm_fn_226)

guest_o0_cert! f9 GuestFlatS17.flat.f9
  (hints := hint_wasm_fn_258) (ext := ext_wasm_fn_258)

guest_sg_cert! f10 GuestFlatS17.flat.f10
  (hints := hint_wasm_fn_255) (ext := ext_wasm_fn_255)

guest_o0_cert! f11 GuestFlatS17.flat.f11
  (hints := hint_wasm_fn_254) (ext := ext_wasm_fn_254)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS17.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG17
