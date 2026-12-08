/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS01
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01_8

/-! # Amd64 Guest Cert Shard G01 (`GuestFlatS01`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG01_0.f0
noncomputable abbrev f1 := CertG01_0.f1
noncomputable abbrev f2 := CertG01_1.f2
noncomputable abbrev f3 := CertG01_1.f3
noncomputable abbrev f4 := CertG01_2.f4
noncomputable abbrev f5 := CertG01_3.f5
noncomputable abbrev f6 := CertG01_4.f6
noncomputable abbrev f7 := CertG01_5.f7
noncomputable abbrev f8 := CertG01_6.f8
noncomputable abbrev f9 := CertG01_7.f9
noncomputable abbrev f10 := CertG01_7.f10
noncomputable abbrev f11 := CertG01_8.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS01.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01
