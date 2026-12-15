/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS10
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS11
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS12
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS13
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

/-! # Amd64 Guest Cert Batch 2/6 (`CertG10..CertG13`, `48` fns) -/

set_option autoImplicit false
set_option maxRecDepth 2048

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS10.flat.f0
  (hints := live) (ext := ext_wasm_fn_106)

guest_o0_cert! f1 GuestFlatS10.flat.f1
  (hints := live) (ext := ext_wasm_fn_105)

guest_o0_cert! f2 GuestFlatS10.flat.f2
  (hints := live) (ext := ext_wasm_fn_108)

guest_o0_cert! f3 GuestFlatS10.flat.f3
  (hints := live) (ext := ext_wasm_fn_109)

guest_o0_cert! f4 GuestFlatS10.flat.f4
  (hints := live) (ext := ext_wasm_fn_110)

guest_o0_cert! f5 GuestFlatS10.flat.f5
  (hints := live) (ext := ext_wasm_fn_112)

guest_o0_cert! f6 GuestFlatS10.flat.f6
  (hints := live) (ext := ext_wasm_fn_113)

guest_o0_cert! f7 GuestFlatS10.flat.f7
  (hints := live) (ext := ext_wasm_fn_111)

guest_o0_cert! f8 GuestFlatS10.flat.f8
  (hints := live) (ext := ext_wasm_fn_114)

guest_o0_cert! f9 GuestFlatS10.flat.f9
  (hints := live) (ext := ext_wasm_fn_115)

guest_o0_cert! f10 GuestFlatS10.flat.f10
  (hints := live) (ext := ext_wasm_fn_117)

guest_o0_cert! f11 GuestFlatS10.flat.f11
  (hints := live) (ext := ext_wasm_fn_118)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS10.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG11

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS11.flat.f0
  (hints := live) (ext := ext_wasm_fn_116)

guest_o0_cert! f1 GuestFlatS11.flat.f1
  (hints := live) (ext := ext_wasm_fn_119)

guest_o0_cert! f2 GuestFlatS11.flat.f2
  (hints := live) (ext := ext_wasm_fn_120)

guest_o0_cert! f3 GuestFlatS11.flat.f3
  (hints := live) (ext := ext_wasm_fn_121)

guest_o0_cert! f4 GuestFlatS11.flat.f4
  (hints := live) (ext := ext_wasm_fn_123)

guest_o0_cert! f5 GuestFlatS11.flat.f5
  (hints := live) (ext := ext_wasm_fn_122)

guest_o0_cert! f6 GuestFlatS11.flat.f6
  (hints := live) (ext := ext_wasm_fn_124)

guest_o0_cert! f7 GuestFlatS11.flat.f7
  (hints := live) (ext := ext_wasm_fn_125)

guest_o0_cert! f8 GuestFlatS11.flat.f8
  (hints := live) (ext := ext_wasm_fn_128)

guest_o0_cert! f9 GuestFlatS11.flat.f9
  (hints := live) (ext := ext_wasm_fn_127)

guest_o0_cert! f10 GuestFlatS11.flat.f10
  (hints := live) (ext := ext_wasm_fn_126)

guest_o0_cert! f11 GuestFlatS11.flat.f11
  (hints := live) (ext := ext_wasm_fn_129)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS11.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG11

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG12

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS12.flat.f0
  (hints := live) (ext := ext_wasm_fn_148)

guest_o0_cert! f1 GuestFlatS12.flat.f1
  (hints := live) (ext := ext_wasm_fn_147)

guest_o0_cert! f2 GuestFlatS12.flat.f2
  (hints := live) (ext := ext_wasm_fn_149)

guest_o0_cert! f3 GuestFlatS12.flat.f3
  (hints := live) (ext := ext_wasm_fn_133)

guest_o0_cert! f4 GuestFlatS12.flat.f4
  (hints := live) (ext := ext_wasm_fn_155)

guest_o0_cert! f5 GuestFlatS12.flat.f5
  (hints := live) (ext := ext_wasm_fn_158)

guest_sg_cert! f6 GuestFlatS12.flat.f6
  (hints := live) (ext := ext_wasm_fn_157)

guest_o0_cert! f7 GuestFlatS12.flat.f7
  (hints := live) (ext := ext_wasm_fn_154)

guest_o0_cert! f8 GuestFlatS12.flat.f8
  (hints := live) (ext := ext_wasm_fn_152)

guest_o0_cert! f9 GuestFlatS12.flat.f9
  (hints := live) (ext := ext_wasm_fn_153)

guest_sg_cert! f10 GuestFlatS12.flat.f10
  (hints := live) (ext := ext_wasm_fn_151)

guest_o0_cert! f11 GuestFlatS12.flat.f11
  (hints := live) (ext := ext_wasm_fn_150)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS12.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG12

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

guest_o0_cert! f0 GuestFlatS13.flat.f0
  (hints := live) (ext := ext_wasm_fn_135)

guest_o0_cert! f1 GuestFlatS13.flat.f1
  (hints := live) (ext := ext_wasm_fn_134)

guest_o0_cert! f2 GuestFlatS13.flat.f2
  (hints := live) (ext := ext_wasm_fn_132)

guest_sg_cert! f3 GuestFlatS13.flat.f3
  (hints := live) (ext := ext_wasm_fn_131)

guest_o0_cert! f4 GuestFlatS13.flat.f4
  (hints := live) (ext := ext_wasm_fn_130)

guest_o0_cert! f5 GuestFlatS13.flat.f5
  (hints := live) (ext := ext_wasm_fn_136)

guest_o0_cert! f6 GuestFlatS13.flat.f6
  (hints := live) (ext := ext_wasm_fn_137)

guest_o0_cert! f7 GuestFlatS13.flat.f7
  (hints := live) (ext := ext_wasm_fn_138)

guest_o0_cert! f8 GuestFlatS13.flat.f8
  (hints := live) (ext := ext_wasm_fn_139)

guest_o0_cert! f9 GuestFlatS13.flat.f9
  (hints := live) (ext := ext_wasm_fn_141)

guest_o0_cert! f10 GuestFlatS13.flat.f10
  (hints := live) (ext := ext_wasm_fn_140)

guest_o0_cert! f11 GuestFlatS13.flat.f11
  (hints := live) (ext := ext_wasm_fn_142)

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS13.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13

end
