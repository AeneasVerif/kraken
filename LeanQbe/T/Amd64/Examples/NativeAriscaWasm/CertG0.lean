/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS00
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS01
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS02
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS03
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS04
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Guest Cert Batch 0/6 (`CertG00..CertG04`, `60` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS00.flat.f0
  (hints := live) (ext := ext___init_data)

guest_o0_cert! f1 GuestFlatS00.flat.f1
  (hints := live) (ext := ext_wasm_fn_292)

guest_o0_cert! f2 GuestFlatS00.flat.f2
  (hints := live) (ext := ext_wasm_fn_294)

guest_o0_cert! f3 GuestFlatS00.flat.f3
  (hints := live) (ext := ext_wasm_fn_301)

guest_o0_cert! f4 GuestFlatS00.flat.f4
  (hints := live) (ext := ext_wasm_fn_290)

guest_o0_cert! f5 GuestFlatS00.flat.f5
  (hints := live) (ext := ext_wasm_fn_289)

guest_o0_cert! f6 GuestFlatS00.flat.f6
  (hints := live) (ext := ext_wasm_fn_293)

guest_o0_cert! f7 GuestFlatS00.flat.f7
  (hints := live) (ext := ext_wasm_fn_298)

guest_o0_cert! f8 GuestFlatS00.flat.f8
  (hints := live) (ext := ext_wasm_fn_299)

guest_o0_cert! f9 GuestFlatS00.flat.f9
  (hints := live) (ext := ext_wasm_fn_300)

guest_o0_cert! f10 GuestFlatS00.flat.f10
  (hints := live) (ext := ext_wasm_fn_297)

guest_o0_cert! f11 GuestFlatS00.flat.f11
  (hints := live) (ext := ext_wasm_fn_302)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS00.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS01.flat.f0
  (hints := live) (ext := ext_wasm_fn_0)

guest_o0_cert! f1 GuestFlatS01.flat.f1
  (hints := live) (ext := ext_wasm_fn_2)

guest_o0_cert! f2 GuestFlatS01.flat.f2
  (hints := live) (ext := ext_wasm_fn_1)

guest_o0_cert! f3 GuestFlatS01.flat.f3
  (hints := live) (ext := ext_wasm_fn_288)

guest_o0_cert! f4 GuestFlatS01.flat.f4
  (hints := live) (ext := ext_wasm_fn_291)

guest_o0_cert! f5 GuestFlatS01.flat.f5
  (hints := live) (ext := ext_wasm_fn_3)

guest_o0_cert! f6 GuestFlatS01.flat.f6
  (hints := live) (ext := ext_wasm_fn_5)

guest_o0_cert! f7 GuestFlatS01.flat.f7
  (hints := live) (ext := ext_wasm_fn_4)

guest_o0_cert! f8 GuestFlatS01.flat.f8
  (hints := live) (ext := ext_wasm_fn_6)

guest_o0_cert! f9 GuestFlatS01.flat.f9
  (hints := live) (ext := ext_wasm_fn_7)

guest_o0_cert! f10 GuestFlatS01.flat.f10
  (hints := live) (ext := ext_wasm_fn_12)

guest_o0_cert! f11 GuestFlatS01.flat.f11
  (hints := live) (ext := ext_wasm_fn_22)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS01.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG02

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS02.flat.f0
  (hints := live) (ext := ext_wasm_fn_13)

guest_o0_cert! f1 GuestFlatS02.flat.f1
  (hints := live) (ext := ext_wasm_fn_21)

guest_o0_cert! f2 GuestFlatS02.flat.f2
  (hints := live) (ext := ext_wasm_fn_11)

guest_o0_cert! f3 GuestFlatS02.flat.f3
  (hints := live) (ext := ext_wasm_fn_9)

guest_o0_cert! f4 GuestFlatS02.flat.f4
  (hints := live) (ext := ext_wasm_fn_10)

guest_o0_cert! f5 GuestFlatS02.flat.f5
  (hints := live) (ext := ext_wasm_fn_8)

guest_o0_cert! f6 GuestFlatS02.flat.f6
  (hints := live) (ext := ext_wasm_fn_14)

guest_o0_cert! f7 GuestFlatS02.flat.f7
  (hints := live) (ext := ext_wasm_fn_16)

guest_o0_cert! f8 GuestFlatS02.flat.f8
  (hints := live) (ext := ext_wasm_fn_18)

guest_o0_cert! f9 GuestFlatS02.flat.f9
  (hints := live) (ext := ext_wasm_fn_61)

guest_o0_cert! f10 GuestFlatS02.flat.f10
  (hints := live) (ext := ext_wasm_fn_64)

guest_o0_cert! f11 GuestFlatS02.flat.f11
  (hints := live) (ext := ext_wasm_fn_65)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS02.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG02

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG03

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS03.flat.f0
  (hints := live) (ext := ext_wasm_fn_62)

guest_o0_cert! f1 GuestFlatS03.flat.f1
  (hints := live) (ext := ext_wasm_fn_63)

guest_o0_cert! f2 GuestFlatS03.flat.f2
  (hints := live) (ext := ext_wasm_fn_60)

guest_o0_cert! f3 GuestFlatS03.flat.f3
  (hints := live) (ext := ext_wasm_fn_27)

guest_o0_cert! f4 GuestFlatS03.flat.f4
  (hints := live) (ext := ext_wasm_fn_43)

guest_o0_cert! f5 GuestFlatS03.flat.f5
  (hints := live) (ext := ext_wasm_fn_44)

guest_o0_cert! f6 GuestFlatS03.flat.f6
  (hints := live) (ext := ext_wasm_fn_42)

guest_o0_cert! f7 GuestFlatS03.flat.f7
  (hints := live) (ext := ext_wasm_fn_37)

guest_o0_cert! f8 GuestFlatS03.flat.f8
  (hints := live) (ext := ext_wasm_fn_26)

guest_o0_cert! f9 GuestFlatS03.flat.f9
  (hints := live) (ext := ext_wasm_fn_20)

guest_o0_cert! f10 GuestFlatS03.flat.f10
  (hints := live) (ext := ext_wasm_fn_34)

guest_o0_cert! f11 GuestFlatS03.flat.f11
  (hints := live) (ext := ext_wasm_fn_35)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS03.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG03

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS04.flat.f0
  (hints := live) (ext := ext_wasm_fn_45)

guest_o0_cert! f1 GuestFlatS04.flat.f1
  (hints := live) (ext := ext_wasm_fn_59)

guest_o0_cert! f2 GuestFlatS04.flat.f2
  (hints := live) (ext := ext_wasm_fn_49)

guest_o0_cert! f3 GuestFlatS04.flat.f3
  (hints := live) (ext := ext_wasm_fn_58)

guest_o0_cert! f4 GuestFlatS04.flat.f4
  (hints := live) (ext := ext_wasm_fn_57)

guest_o0_cert! f5 GuestFlatS04.flat.f5
  (hints := live) (ext := ext_wasm_fn_48)

guest_o0_cert! f6 GuestFlatS04.flat.f6
  (hints := live) (ext := ext_wasm_fn_36)

guest_o0_cert! f7 GuestFlatS04.flat.f7
  (hints := live) (ext := ext_wasm_fn_33)

guest_o0_cert! f8 GuestFlatS04.flat.f8
  (hints := live) (ext := ext_wasm_fn_32)

guest_o0_cert! f9 GuestFlatS04.flat.f9
  (hints := live) (ext := ext_wasm_fn_51)

guest_o0_cert! f10 GuestFlatS04.flat.f10
  (hints := live) (ext := ext_wasm_fn_54)

guest_o0_cert! f11 GuestFlatS04.flat.f11
  (hints := live) (ext := ext_wasm_fn_56)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS04.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04

end
