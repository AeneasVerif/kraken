/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS20
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_8
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_9
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_10
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20_11

/-! # Amd64 Guest Cert Shard G20 (`GuestFlatS20`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG20_0.f0
noncomputable abbrev f1 := CertG20_1.f1
noncomputable abbrev f2 := CertG20_2.f2
noncomputable abbrev f3 := CertG20_3.f3
noncomputable abbrev f4 := CertG20_4.f4
noncomputable abbrev f5 := CertG20_5.f5
noncomputable abbrev f6 := CertG20_6.f6
noncomputable abbrev f7 := CertG20_7.f7
noncomputable abbrev f8 := CertG20_8.f8
noncomputable abbrev f9 := CertG20_9.f9
noncomputable abbrev f10 := CertG20_10.f10
noncomputable abbrev f11 := CertG20_11.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS20.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20
