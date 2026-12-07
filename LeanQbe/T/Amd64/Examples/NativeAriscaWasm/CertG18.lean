/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS18
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_8
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_9
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18_10

/-! # Amd64 Guest Cert Shard G18 (`GuestFlatS18`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG18_0.f0
noncomputable abbrev f1 := CertG18_1.f1
noncomputable abbrev f2 := CertG18_2.f2
noncomputable abbrev f3 := CertG18_3.f3
noncomputable abbrev f4 := CertG18_4.f4
noncomputable abbrev f5 := CertG18_4.f5
noncomputable abbrev f6 := CertG18_5.f6
noncomputable abbrev f7 := CertG18_6.f7
noncomputable abbrev f8 := CertG18_7.f8
noncomputable abbrev f9 := CertG18_8.f9
noncomputable abbrev f10 := CertG18_9.f10
noncomputable abbrev f11 := CertG18_10.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS18.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18
