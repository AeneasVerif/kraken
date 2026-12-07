/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS04
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_8
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_9
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_10
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04_11

/-! # Amd64 Guest Cert Shard G04 (`GuestFlatS04`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG04_0.f0
noncomputable abbrev f1 := CertG04_1.f1
noncomputable abbrev f2 := CertG04_2.f2
noncomputable abbrev f3 := CertG04_3.f3
noncomputable abbrev f4 := CertG04_4.f4
noncomputable abbrev f5 := CertG04_5.f5
noncomputable abbrev f6 := CertG04_6.f6
noncomputable abbrev f7 := CertG04_7.f7
noncomputable abbrev f8 := CertG04_8.f8
noncomputable abbrev f9 := CertG04_9.f9
noncomputable abbrev f10 := CertG04_10.f10
noncomputable abbrev f11 := CertG04_11.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS04.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04
