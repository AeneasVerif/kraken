/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS18
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS19
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS20
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS21
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Guest Cert Batch 4/6 (`CertG18..CertG21`, `48` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS18.flat.f0
  (hints := live) (ext := ext_wasm_fn_253)

guest_o0_cert! f1 GuestFlatS18.flat.f1
  (hints := live) (ext := ext_wasm_fn_225)

guest_o0_cert! f2 GuestFlatS18.flat.f2
  (hints := live) (ext := ext_wasm_fn_257)

guest_o0_cert! f3 GuestFlatS18.flat.f3
  (hints := live) (ext := ext_wasm_fn_256)

guest_o0_cert! f4 GuestFlatS18.flat.f4
  (hints := live) (ext := ext_wasm_fn_197)

guest_o0_cert! f5 GuestFlatS18.flat.f5
  (hints := live) (ext := ext_wasm_fn_202)

guest_o0_cert! f6 GuestFlatS18.flat.f6
  (hints := live) (ext := ext_wasm_fn_252)

guest_o0_cert! f7 GuestFlatS18.flat.f7
  (hints := live) (ext := ext_wasm_fn_224)

guest_o0_cert! f8 GuestFlatS18.flat.f8
  (hints := live) (ext := ext_wasm_fn_221)

guest_o0_cert! f9 GuestFlatS18.flat.f9
  (hints := live) (ext := ext_wasm_fn_216)

guest_o0_cert! f10 GuestFlatS18.flat.f10
  (hints := live) (ext := ext_wasm_fn_212)

guest_o0_cert! f11 GuestFlatS18.flat.f11
  (hints := live) (ext := ext_wasm_fn_275)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS18.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS19.flat.f0
  (hints := live) (ext := ext_wasm_fn_274)

guest_o0_cert! f1 GuestFlatS19.flat.f1
  (hints := live) (ext := ext_wasm_fn_273)

guest_o0_cert! f2 GuestFlatS19.flat.f2
  (hints := live) (ext := ext_wasm_fn_271)

guest_o0_cert! f3 GuestFlatS19.flat.f3
  (hints := live) (ext := ext_wasm_fn_272)

guest_o0_cert! f4 GuestFlatS19.flat.f4
  (hints := live) (ext := ext_wasm_fn_270)

guest_o0_cert! f5 GuestFlatS19.flat.f5
  (hints := live) (ext := ext_wasm_fn_269)

guest_o0_cert! f6 GuestFlatS19.flat.f6
  (hints := live) (ext := ext_wasm_fn_265)

guest_o0_cert! f7 GuestFlatS19.flat.f7
  (hints := live) (ext := ext_wasm_fn_261)

guest_o0_cert! f8 GuestFlatS19.flat.f8
  (hints := live) (ext := ext_wasm_fn_268)

guest_sg_cert! f9 GuestFlatS19.flat.f9
  (hints := live) (ext := ext_wasm_fn_266)

guest_o0_cert! f10 GuestFlatS19.flat.f10
  (hints := live) (ext := ext_wasm_fn_267)

guest_o0_cert! f11 GuestFlatS19.flat.f11
  (hints := live) (ext := ext_wasm_fn_264)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS19.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS20.flat.f0
  (hints := live) (ext := ext_wasm_fn_260)

guest_o0_cert! f1 GuestFlatS20.flat.f1
  (hints := live) (ext := ext_wasm_fn_172)

guest_o0_cert! f2 GuestFlatS20.flat.f2
  (hints := live) (ext := ext_wasm_fn_189)

guest_o0_cert! f3 GuestFlatS20.flat.f3
  (hints := live) (ext := ext_wasm_fn_174)

guest_o0_cert! f4 GuestFlatS20.flat.f4
  (hints := live) (ext := ext_wasm_fn_196)

guest_o0_cert! f5 GuestFlatS20.flat.f5
  (hints := live) (ext := ext_wasm_fn_195)

guest_o0_cert! f6 GuestFlatS20.flat.f6
  (hints := live) (ext := ext_wasm_fn_187)

guest_o0_cert! f7 GuestFlatS20.flat.f7
  (hints := live) (ext := ext_wasm_fn_194)

guest_o0_cert! f8 GuestFlatS20.flat.f8
  (hints := live) (ext := ext_wasm_fn_181)

guest_o0_cert! f9 GuestFlatS20.flat.f9
  (hints := live) (ext := ext_wasm_fn_219)

guest_o0_cert! f10 GuestFlatS20.flat.f10
  (hints := live) (ext := ext_wasm_fn_214)

guest_o0_cert! f11 GuestFlatS20.flat.f11
  (hints := live) (ext := ext_wasm_fn_213)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS20.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG21

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS21.flat.f0
  (hints := live) (ext := ext_wasm_fn_207)

guest_o0_cert! f1 GuestFlatS21.flat.f1
  (hints := live) (ext := ext_wasm_fn_203)

guest_o0_cert! f2 GuestFlatS21.flat.f2
  (hints := live) (ext := ext_wasm_fn_211)

guest_o0_cert! f3 GuestFlatS21.flat.f3
  (hints := live) (ext := ext_wasm_fn_210)

guest_o0_cert! f4 GuestFlatS21.flat.f4
  (hints := live) (ext := ext_wasm_fn_209)

guest_o0_cert! f5 GuestFlatS21.flat.f5
  (hints := live) (ext := ext_wasm_fn_208)

guest_o0_cert! f6 GuestFlatS21.flat.f6
  (hints := live) (ext := ext_wasm_fn_206)

guest_o0_cert! f7 GuestFlatS21.flat.f7
  (hints := live) (ext := ext_wasm_fn_204)

guest_o0_cert! f8 GuestFlatS21.flat.f8
  (hints := live) (ext := ext_wasm_fn_205)

guest_o0_cert! f9 GuestFlatS21.flat.f9
  (hints := live) (ext := ext_wasm_fn_201)

guest_o0_cert! f10 GuestFlatS21.flat.f10
  (hints := live) (ext := ext_wasm_fn_200)

guest_o0_cert! f11 GuestFlatS21.flat.f11
  (hints := live) (ext := ext_wasm_fn_192)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS21.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG21

end
