/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS15
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG15

/-! # Amd64 Guest Cert Shard G15 (`GuestFlatS15`, `12` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG15

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleG15

guest_o0_cert! f0 GuestFlatS15.flat.f0
  (hints := hint_wasm_fn_218) (ext := ext_wasm_fn_218)

guest_o0_cert! f1 GuestFlatS15.flat.f1
  (hints := hint_wasm_fn_227) (ext := ext_wasm_fn_227)

guest_o0_cert! f2 GuestFlatS15.flat.f2
  (hints := hint_wasm_fn_262) (ext := ext_wasm_fn_262)

guest_o0_cert! f3 GuestFlatS15.flat.f3
  (hints := hint_wasm_fn_250) (ext := ext_wasm_fn_250)

guest_o0_cert! f4 GuestFlatS15.flat.f4
  (hints := hint_wasm_fn_240) (ext := ext_wasm_fn_240)

guest_o0_cert! f5 GuestFlatS15.flat.f5
  (hints := hint_wasm_fn_244) (ext := ext_wasm_fn_244)

guest_o0_cert! f6 GuestFlatS15.flat.f6
  (hints := hint_wasm_fn_248) (ext := ext_wasm_fn_248)

guest_o0_cert! f7 GuestFlatS15.flat.f7
  (hints := hint_wasm_fn_276) (ext := ext_wasm_fn_276)

guest_o0_cert! f8 GuestFlatS15.flat.f8
  (hints := hint_wasm_fn_223) (ext := ext_wasm_fn_223)

guest_o0_cert! f9 GuestFlatS15.flat.f9
  (hints := hint_wasm_fn_233) (ext := ext_wasm_fn_233)

guest_o0_cert! f10 GuestFlatS15.flat.f10
  (hints := hint_wasm_fn_230) (ext := ext_wasm_fn_230)

guest_o0_cert! f11 GuestFlatS15.flat.f11
  (hints := hint_wasm_fn_251) (ext := ext_wasm_fn_251)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS15.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG15
