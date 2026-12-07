/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS24
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24_8

/-! # Amd64 Guest Cert Shard G24 (`GuestFlatS24`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG24_0.f0
noncomputable abbrev f1 := CertG24_1.f1
noncomputable abbrev f2 := CertG24_2.f2
noncomputable abbrev f3 := CertG24_3.f3
noncomputable abbrev f4 := CertG24_3.f4
noncomputable abbrev f5 := CertG24_3.f5
noncomputable abbrev f6 := CertG24_4.f6
noncomputable abbrev f7 := CertG24_5.f7
noncomputable abbrev f8 := CertG24_6.f8
noncomputable abbrev f9 := CertG24_6.f9
noncomputable abbrev f10 := CertG24_7.f10
noncomputable abbrev f11 := CertG24_8.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS24.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24
