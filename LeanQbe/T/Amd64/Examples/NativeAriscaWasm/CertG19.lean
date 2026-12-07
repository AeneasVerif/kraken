/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS19
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_8
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19_9

/-! # Amd64 Guest Cert Shard G19 (`GuestFlatS19`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG19_0.f0
noncomputable abbrev f1 := CertG19_1.f1
noncomputable abbrev f2 := CertG19_2.f2
noncomputable abbrev f3 := CertG19_3.f3
noncomputable abbrev f4 := CertG19_4.f4
noncomputable abbrev f5 := CertG19_4.f5
noncomputable abbrev f6 := CertG19_5.f6
noncomputable abbrev f7 := CertG19_6.f7
noncomputable abbrev f8 := CertG19_6.f8
noncomputable abbrev f9 := CertG19_7.f9
noncomputable abbrev f10 := CertG19_8.f10
noncomputable abbrev f11 := CertG19_9.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS19.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19
