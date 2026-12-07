/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS10
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_8
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_9
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_10
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10_11

/-! # Amd64 Guest Cert Shard G10 (`GuestFlatS10`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG10_0.f0
noncomputable abbrev f1 := CertG10_1.f1
noncomputable abbrev f2 := CertG10_2.f2
noncomputable abbrev f3 := CertG10_3.f3
noncomputable abbrev f4 := CertG10_4.f4
noncomputable abbrev f5 := CertG10_5.f5
noncomputable abbrev f6 := CertG10_6.f6
noncomputable abbrev f7 := CertG10_7.f7
noncomputable abbrev f8 := CertG10_8.f8
noncomputable abbrev f9 := CertG10_9.f9
noncomputable abbrev f10 := CertG10_10.f10
noncomputable abbrev f11 := CertG10_11.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS10.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10
