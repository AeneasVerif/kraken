/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS22
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS23
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS24
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Guest Cert Batch 5/6 (`CertG22..CertG25`, `46` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG22

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS22.flat.f0
  (hints := live) (ext := ext_wasm_fn_191)

guest_o0_cert! f1 GuestFlatS22.flat.f1
  (hints := live) (ext := ext_wasm_fn_199)

guest_o0_cert! f2 GuestFlatS22.flat.f2
  (hints := live) (ext := ext_wasm_fn_198)

guest_o0_cert! f3 GuestFlatS22.flat.f3
  (hints := live) (ext := ext_wasm_fn_190)

guest_o0_cert! f4 GuestFlatS22.flat.f4
  (hints := live) (ext := ext_wasm_fn_186)

guest_o0_cert! f5 GuestFlatS22.flat.f5
  (hints := live) (ext := ext_wasm_fn_173)

guest_o0_cert! f6 GuestFlatS22.flat.f6
  (hints := live) (ext := ext_wasm_fn_263)

guest_o0_cert! f7 GuestFlatS22.flat.f7
  (hints := live) (ext := ext_wasm_fn_259)

guest_o0_cert! f8 GuestFlatS22.flat.f8
  (hints := live) (ext := ext_wasm_fn_175)

guest_o0_cert! f9 GuestFlatS22.flat.f9
  (hints := live) (ext := ext_wasm_fn_303)

guest_o0_cert! f10 GuestFlatS22.flat.f10
  (hints := live) (ext := ext_wasm_fn_165)

guest_o0_cert! f11 GuestFlatS22.flat.f11
  (hints := live) (ext := ext_wasm_fn_164)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS22.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG22

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG23

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS23.flat.f0
  (hints := live) (ext := ext_wasm_fn_177)

guest_o0_cert! f1 GuestFlatS23.flat.f1
  (hints := live) (ext := ext_wasm_fn_170)

guest_o0_cert! f2 GuestFlatS23.flat.f2
  (hints := live) (ext := ext_wasm_fn_180)

guest_o0_cert! f3 GuestFlatS23.flat.f3
  (hints := live) (ext := ext_wasm_fn_183)

guest_o0_cert! f4 GuestFlatS23.flat.f4
  (hints := live) (ext := ext_wasm_fn_184)

guest_o0_cert! f5 GuestFlatS23.flat.f5
  (hints := live) (ext := ext_wasm_fn_182)

guest_o0_cert! f6 GuestFlatS23.flat.f6
  (hints := live) (ext := ext_wasm_fn_179)

guest_o0_cert! f7 GuestFlatS23.flat.f7
  (hints := live) (ext := ext_wasm_fn_178)

guest_o0_cert! f8 GuestFlatS23.flat.f8
  (hints := live) (ext := ext_wasm_fn_171)

guest_o0_cert! f9 GuestFlatS23.flat.f9
  (hints := live) (ext := ext_wasm_fn_163)

guest_o0_cert! f10 GuestFlatS23.flat.f10
  (hints := live) (ext := ext_wasm_fn_176)

guest_o0_cert! f11 GuestFlatS23.flat.f11
  (hints := live) (ext := ext_wasm_fn_168)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS23.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG23

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS24.flat.f0
  (hints := live) (ext := ext_wasm_fn_169)

guest_o0_cert! f1 GuestFlatS24.flat.f1
  (hints := live) (ext := ext_wasm_fn_162)

guest_o0_cert! f2 GuestFlatS24.flat.f2
  (hints := live) (ext := ext_wasm_fn_161)

guest_o0_cert! f3 GuestFlatS24.flat.f3
  (hints := live) (ext := ext_wasm_fn_160)

guest_o0_cert! f4 GuestFlatS24.flat.f4
  (hints := live) (ext := ext_wasm_fn_215)

guest_o0_cert! f5 GuestFlatS24.flat.f5
  (hints := live) (ext := ext_wasm_fn_279)

guest_o0_cert! f6 GuestFlatS24.flat.f6
  (hints := live) (ext := ext_wasm_fn_280)

guest_o0_cert! f7 GuestFlatS24.flat.f7
  (hints := live) (ext := ext_wasm_fn_278)

guest_o0_cert! f8 GuestFlatS24.flat.f8
  (hints := live) (ext := ext_wasm_fn_277)

guest_o0_cert! f9 GuestFlatS24.flat.f9
  (hints := live) (ext := ext_wasm_fn_282)

guest_o0_cert! f10 GuestFlatS24.flat.f10
  (hints := live) (ext := ext_wasm_fn_286)

guest_o0_cert! f11 GuestFlatS24.flat.f11
  (hints := live) (ext := ext_wasm_fn_287)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS24.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS25.flat.f0
  (hints := live) (ext := ext_wasm_fn_284)

guest_o0_cert! f1 GuestFlatS25.flat.f1
  (hints := live) (ext := ext_wasm_fn_283)

guest_o0_cert! f2 GuestFlatS25.flat.f2
  (hints := live) (ext := ext_wasm_fn_281)

guest_o0_cert! f3 GuestFlatS25.flat.f3
  (hints := live) (ext := ext_wasm_fn_285)

guest_o0_cert! f4 GuestFlatS25.flat.f4
  (hints := live) (ext := ext_wasm_fn_295)

guest_o0_cert! f5 GuestFlatS25.flat.f5
  (hints := live) (ext := ext_arisca_wasm_heap_base)

guest_o0_cert! f6 GuestFlatS25.flat.f6
  (hints := live) (ext := ext_wasm_fn_306)

guest_o0_cert! f7 GuestFlatS25.flat.f7
  (hints := live) (ext := ext_wasm_fn_307)

guest_o0_cert! f8 GuestFlatS25.flat.f8
  (hints := live) (ext := ext_wasm_fn_308)

guest_o0_cert! f9 GuestFlatS25.flat.f9
  (hints := live) (ext := ext_arisca_wasm_solve_aig)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS25.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25

end
