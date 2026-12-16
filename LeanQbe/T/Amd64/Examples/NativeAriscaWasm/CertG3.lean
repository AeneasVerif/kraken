/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS14
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS15
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS16
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS17
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Guest Cert Batch 3/6 (`CertG14..CertG17`, `48` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG14

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS14.flat.f0
  (hints := live) (ext := ext_wasm_fn_159)

guest_o0_cert! f1 GuestFlatS14.flat.f1
  (hints := live) (ext := ext_wasm_fn_143)

guest_o0_cert! f2 GuestFlatS14.flat.f2
  (hints := live) (ext := ext_wasm_fn_144)

guest_o0_cert! f3 GuestFlatS14.flat.f3
  (hints := live) (ext := ext_wasm_fn_145)

guest_o0_cert! f4 GuestFlatS14.flat.f4
  (hints := live) (ext := ext_wasm_fn_146)

guest_o0_cert! f5 GuestFlatS14.flat.f5
  (hints := live) (ext := ext_wasm_fn_156)

guest_o0_cert! f6 GuestFlatS14.flat.f6
  (hints := live) (ext := ext_wasm_fn_296)

guest_o0_cert! f7 GuestFlatS14.flat.f7
  (hints := live) (ext := ext_wasm_fn_167)

guest_o0_cert! f8 GuestFlatS14.flat.f8
  (hints := live) (ext := ext_wasm_fn_166)

guest_o0_cert! f9 GuestFlatS14.flat.f9
  (hints := live) (ext := ext_wasm_fn_193)

guest_o0_cert! f10 GuestFlatS14.flat.f10
  (hints := live) (ext := ext_wasm_fn_217)

guest_o0_cert! f11 GuestFlatS14.flat.f11
  (hints := live) (ext := ext_wasm_fn_188)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS14.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG14

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG15

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS15.flat.f0
  (hints := live) (ext := ext_wasm_fn_218)

guest_o0_cert! f1 GuestFlatS15.flat.f1
  (hints := live) (ext := ext_wasm_fn_227)

guest_o0_cert! f2 GuestFlatS15.flat.f2
  (hints := live) (ext := ext_wasm_fn_262)

guest_o0_cert! f3 GuestFlatS15.flat.f3
  (hints := live) (ext := ext_wasm_fn_250)

guest_o0_cert! f4 GuestFlatS15.flat.f4
  (hints := live) (ext := ext_wasm_fn_240)

guest_o0_cert! f5 GuestFlatS15.flat.f5
  (hints := live) (ext := ext_wasm_fn_244)

guest_o0_cert! f6 GuestFlatS15.flat.f6
  (hints := live) (ext := ext_wasm_fn_248)

guest_o0_cert! f7 GuestFlatS15.flat.f7
  (hints := live) (ext := ext_wasm_fn_276)

guest_o0_cert! f8 GuestFlatS15.flat.f8
  (hints := live) (ext := ext_wasm_fn_223)

guest_o0_cert! f9 GuestFlatS15.flat.f9
  (hints := live) (ext := ext_wasm_fn_233)

guest_o0_cert! f10 GuestFlatS15.flat.f10
  (hints := live) (ext := ext_wasm_fn_230)

guest_o0_cert! f11 GuestFlatS15.flat.f11
  (hints := live) (ext := ext_wasm_fn_251)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS15.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG15

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS16.flat.f0
  (hints := live) (ext := ext_wasm_fn_185)

guest_o0_cert! f1 GuestFlatS16.flat.f1
  (hints := live) (ext := ext_wasm_fn_246)

guest_o0_cert! f2 GuestFlatS16.flat.f2
  (hints := live) (ext := ext_wasm_fn_249)

guest_o0_cert! f3 GuestFlatS16.flat.f3
  (hints := live) (ext := ext_wasm_fn_243)

guest_o0_cert! f4 GuestFlatS16.flat.f4
  (hints := live) (ext := ext_wasm_fn_247)

guest_o0_cert! f5 GuestFlatS16.flat.f5
  (hints := live) (ext := ext_wasm_fn_245)

guest_o0_cert! f6 GuestFlatS16.flat.f6
  (hints := live) (ext := ext_wasm_fn_242)

guest_o0_cert! f7 GuestFlatS16.flat.f7
  (hints := live) (ext := ext_wasm_fn_238)

guest_o0_cert! f8 GuestFlatS16.flat.f8
  (hints := live) (ext := ext_wasm_fn_239)

guest_o0_cert! f9 GuestFlatS16.flat.f9
  (hints := live) (ext := ext_wasm_fn_235)

guest_o0_cert! f10 GuestFlatS16.flat.f10
  (hints := live) (ext := ext_wasm_fn_241)

guest_sg_cert! f11 GuestFlatS16.flat.f11
  (hints := live) (ext := ext_wasm_fn_237)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS16.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG17

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS17.flat.f0
  (hints := live) (ext := ext_wasm_fn_236)

guest_o0_cert! f1 GuestFlatS17.flat.f1
  (hints := live) (ext := ext_wasm_fn_234)

guest_o0_cert! f2 GuestFlatS17.flat.f2
  (hints := live) (ext := ext_wasm_fn_232)

guest_o0_cert! f3 GuestFlatS17.flat.f3
  (hints := live) (ext := ext_wasm_fn_229)

guest_o0_cert! f4 GuestFlatS17.flat.f4
  (hints := live) (ext := ext_wasm_fn_231)

guest_o0_cert! f5 GuestFlatS17.flat.f5
  (hints := live) (ext := ext_wasm_fn_228)

guest_o0_cert! f6 GuestFlatS17.flat.f6
  (hints := live) (ext := ext_wasm_fn_222)

guest_o0_cert! f7 GuestFlatS17.flat.f7
  (hints := live) (ext := ext_wasm_fn_220)

guest_o0_cert! f8 GuestFlatS17.flat.f8
  (hints := live) (ext := ext_wasm_fn_226)

guest_o0_cert! f9 GuestFlatS17.flat.f9
  (hints := live) (ext := ext_wasm_fn_258)

guest_sg_cert! f10 GuestFlatS17.flat.f10
  (hints := live) (ext := ext_wasm_fn_255)

guest_o0_cert! f11 GuestFlatS17.flat.f11
  (hints := live) (ext := ext_wasm_fn_254)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS17.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG17

end
