/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS16
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_8
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16_9

/-! # Amd64 Guest Cert Shard G16 (`GuestFlatS16`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG16_0.f0
noncomputable abbrev f1 := CertG16_1.f1
noncomputable abbrev f2 := CertG16_2.f2
noncomputable abbrev f3 := CertG16_3.f3
noncomputable abbrev f4 := CertG16_3.f4
noncomputable abbrev f5 := CertG16_4.f5
noncomputable abbrev f6 := CertG16_5.f6
noncomputable abbrev f7 := CertG16_6.f7
noncomputable abbrev f8 := CertG16_7.f8
noncomputable abbrev f9 := CertG16_8.f9
noncomputable abbrev f10 := CertG16_8.f10
noncomputable abbrev f11 := CertG16_9.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS16.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16
