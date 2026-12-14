/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS19
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG19

/-! # Amd64 Guest Cert Shard G19 (`GuestFlatS19`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG19

guest_o0_cert! f0 GuestFlatS19.flat.f0
  (hints := hint_wasm_fn_274) (ext := ext_wasm_fn_274)

guest_o0_cert! f1 GuestFlatS19.flat.f1
  (hints := hint_wasm_fn_273) (ext := ext_wasm_fn_273)

guest_o0_cert! f2 GuestFlatS19.flat.f2
  (hints := hint_wasm_fn_271) (ext := ext_wasm_fn_271)

guest_o0_cert! f3 GuestFlatS19.flat.f3
  (hints := hint_wasm_fn_272) (ext := ext_wasm_fn_272)

guest_o0_cert! f4 GuestFlatS19.flat.f4
  (hints := hint_wasm_fn_270) (ext := ext_wasm_fn_270)

guest_o0_cert! f5 GuestFlatS19.flat.f5
  (hints := hint_wasm_fn_269) (ext := ext_wasm_fn_269)

guest_o0_cert! f6 GuestFlatS19.flat.f6
  (hints := hint_wasm_fn_265) (ext := ext_wasm_fn_265)

guest_o0_cert! f7 GuestFlatS19.flat.f7
  (hints := hint_wasm_fn_261) (ext := ext_wasm_fn_261)

guest_o0_cert! f8 GuestFlatS19.flat.f8
  (hints := hint_wasm_fn_268) (ext := ext_wasm_fn_268)

guest_sg_cert! f9 GuestFlatS19.flat.f9
  (hints := hint_wasm_fn_266) (ext := ext_wasm_fn_266)

guest_o0_cert! f10 GuestFlatS19.flat.f10
  (hints := hint_wasm_fn_267) (ext := ext_wasm_fn_267)

guest_o0_cert! f11 GuestFlatS19.flat.f11
  (hints := hint_wasm_fn_264) (ext := ext_wasm_fn_264)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS19.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19
