/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS08
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08_8

/-! # Amd64 Guest Cert Shard G08 (`GuestFlatS08`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG08_0.f0
noncomputable abbrev f1 := CertG08_1.f1
noncomputable abbrev f2 := CertG08_2.f2
noncomputable abbrev f3 := CertG08_2.f3
noncomputable abbrev f4 := CertG08_3.f4
noncomputable abbrev f5 := CertG08_4.f5
noncomputable abbrev f6 := CertG08_4.f6
noncomputable abbrev f7 := CertG08_5.f7
noncomputable abbrev f8 := CertG08_5.f8
noncomputable abbrev f9 := CertG08_6.f9
noncomputable abbrev f10 := CertG08_7.f10
noncomputable abbrev f11 := CertG08_8.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS08.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08
