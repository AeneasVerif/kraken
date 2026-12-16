/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS05
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS06
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS07
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS08
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS09
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Guest Cert Batch 1/6 (`CertG05..CertG09`, `60` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG05

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS05.flat.f0
  (hints := live) (ext := ext_wasm_fn_53)

guest_o0_cert! f1 GuestFlatS05.flat.f1
  (hints := live) (ext := ext_wasm_fn_55)

guest_o0_cert! f2 GuestFlatS05.flat.f2
  (hints := live) (ext := ext_wasm_fn_52)

guest_o0_cert! f3 GuestFlatS05.flat.f3
  (hints := live) (ext := ext_wasm_fn_50)

guest_o0_cert! f4 GuestFlatS05.flat.f4
  (hints := live) (ext := ext_wasm_fn_47)

guest_o0_cert! f5 GuestFlatS05.flat.f5
  (hints := live) (ext := ext_wasm_fn_31)

guest_o0_cert! f6 GuestFlatS05.flat.f6
  (hints := live) (ext := ext_wasm_fn_24)

guest_o0_cert! f7 GuestFlatS05.flat.f7
  (hints := live) (ext := ext_wasm_fn_25)

guest_o0_cert! f8 GuestFlatS05.flat.f8
  (hints := live) (ext := ext_wasm_fn_46)

guest_o0_cert! f9 GuestFlatS05.flat.f9
  (hints := live) (ext := ext_wasm_fn_41)

guest_o0_cert! f10 GuestFlatS05.flat.f10
  (hints := live) (ext := ext_wasm_fn_30)

guest_o0_cert! f11 GuestFlatS05.flat.f11
  (hints := live) (ext := ext_wasm_fn_40)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS05.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG05

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG06

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS06.flat.f0
  (hints := live) (ext := ext_wasm_fn_29)

guest_o0_cert! f1 GuestFlatS06.flat.f1
  (hints := live) (ext := ext_wasm_fn_39)

guest_o0_cert! f2 GuestFlatS06.flat.f2
  (hints := live) (ext := ext_wasm_fn_38)

guest_o0_cert! f3 GuestFlatS06.flat.f3
  (hints := live) (ext := ext_wasm_fn_28)

guest_o0_cert! f4 GuestFlatS06.flat.f4
  (hints := live) (ext := ext_wasm_fn_23)

guest_o0_cert! f5 GuestFlatS06.flat.f5
  (hints := live) (ext := ext_wasm_fn_19)

guest_o0_cert! f6 GuestFlatS06.flat.f6
  (hints := live) (ext := ext_wasm_fn_17)

guest_o0_cert! f7 GuestFlatS06.flat.f7
  (hints := live) (ext := ext_wasm_fn_15)

guest_o0_cert! f8 GuestFlatS06.flat.f8
  (hints := live) (ext := ext_wasm_fn_66)

guest_o0_cert! f9 GuestFlatS06.flat.f9
  (hints := live) (ext := ext_wasm_fn_67)

guest_o0_cert! f10 GuestFlatS06.flat.f10
  (hints := live) (ext := ext_wasm_fn_68)

guest_o0_cert! f11 GuestFlatS06.flat.f11
  (hints := live) (ext := ext_wasm_fn_69)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS06.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG06

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG07

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS07.flat.f0
  (hints := live) (ext := ext_wasm_fn_70)

guest_o0_cert! f1 GuestFlatS07.flat.f1
  (hints := live) (ext := ext_wasm_fn_74)

guest_o0_cert! f2 GuestFlatS07.flat.f2
  (hints := live) (ext := ext_wasm_fn_78)

guest_o0_cert! f3 GuestFlatS07.flat.f3
  (hints := live) (ext := ext_wasm_fn_72)

guest_o0_cert! f4 GuestFlatS07.flat.f4
  (hints := live) (ext := ext_wasm_fn_73)

guest_o0_cert! f5 GuestFlatS07.flat.f5
  (hints := live) (ext := ext_wasm_fn_71)

guest_o0_cert! f6 GuestFlatS07.flat.f6
  (hints := live) (ext := ext_wasm_fn_75)

guest_o0_cert! f7 GuestFlatS07.flat.f7
  (hints := live) (ext := ext_wasm_fn_77)

guest_o0_cert! f8 GuestFlatS07.flat.f8
  (hints := live) (ext := ext_wasm_fn_76)

guest_o0_cert! f9 GuestFlatS07.flat.f9
  (hints := live) (ext := ext_wasm_fn_79)

guest_o0_cert! f10 GuestFlatS07.flat.f10
  (hints := live) (ext := ext_wasm_fn_80)

guest_o0_cert! f11 GuestFlatS07.flat.f11
  (hints := live) (ext := ext_wasm_fn_82)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS07.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG07

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS08.flat.f0
  (hints := live) (ext := ext_wasm_fn_91)

guest_o0_cert! f1 GuestFlatS08.flat.f1
  (hints := live) (ext := ext_wasm_fn_94)

guest_o0_cert! f2 GuestFlatS08.flat.f2
  (hints := live) (ext := ext_wasm_fn_101)

guest_o0_cert! f3 GuestFlatS08.flat.f3
  (hints := live) (ext := ext_wasm_fn_100)

guest_o0_cert! f4 GuestFlatS08.flat.f4
  (hints := live) (ext := ext_wasm_fn_84)

guest_o0_cert! f5 GuestFlatS08.flat.f5
  (hints := live) (ext := ext_wasm_fn_99)

guest_o0_cert! f6 GuestFlatS08.flat.f6
  (hints := live) (ext := ext_wasm_fn_103)

guest_o0_cert! f7 GuestFlatS08.flat.f7
  (hints := live) (ext := ext_wasm_fn_93)

guest_o0_cert! f8 GuestFlatS08.flat.f8
  (hints := live) (ext := ext_wasm_fn_90)

guest_o0_cert! f9 GuestFlatS08.flat.f9
  (hints := live) (ext := ext_wasm_fn_92)

guest_o0_cert! f10 GuestFlatS08.flat.f10
  (hints := live) (ext := ext_wasm_fn_102)

guest_o0_cert! f11 GuestFlatS08.flat.f11
  (hints := live) (ext := ext_wasm_fn_85)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS08.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG09

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS09.flat.f0
  (hints := live) (ext := ext_wasm_fn_83)

guest_o0_cert! f1 GuestFlatS09.flat.f1
  (hints := live) (ext := ext_wasm_fn_81)

guest_o0_cert! f2 GuestFlatS09.flat.f2
  (hints := live) (ext := ext_wasm_fn_86)

guest_o0_cert! f3 GuestFlatS09.flat.f3
  (hints := live) (ext := ext_wasm_fn_89)

guest_o0_cert! f4 GuestFlatS09.flat.f4
  (hints := live) (ext := ext_wasm_fn_88)

guest_o0_cert! f5 GuestFlatS09.flat.f5
  (hints := live) (ext := ext_wasm_fn_87)

guest_o0_cert! f6 GuestFlatS09.flat.f6
  (hints := live) (ext := ext_wasm_fn_96)

guest_o0_cert! f7 GuestFlatS09.flat.f7
  (hints := live) (ext := ext_wasm_fn_95)

guest_o0_cert! f8 GuestFlatS09.flat.f8
  (hints := live) (ext := ext_wasm_fn_97)

guest_o0_cert! f9 GuestFlatS09.flat.f9
  (hints := live) (ext := ext_wasm_fn_98)

guest_o0_cert! f10 GuestFlatS09.flat.f10
  (hints := live) (ext := ext_wasm_fn_104)

guest_o0_cert! f11 GuestFlatS09.flat.f11
  (hints := live) (ext := ext_wasm_fn_107)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS09.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG09

end
