/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS13
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_8
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_9
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_10
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13_11

/-! # Amd64 Guest Cert Shard G13 (`GuestFlatS13`, `12` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG13_0.f0
noncomputable abbrev f1 := CertG13_1.f1
noncomputable abbrev f2 := CertG13_2.f2
noncomputable abbrev f3 := CertG13_3.f3
noncomputable abbrev f4 := CertG13_4.f4
noncomputable abbrev f5 := CertG13_5.f5
noncomputable abbrev f6 := CertG13_6.f6
noncomputable abbrev f7 := CertG13_7.f7
noncomputable abbrev f8 := CertG13_8.f8
noncomputable abbrev f9 := CertG13_9.f9
noncomputable abbrev f10 := CertG13_10.f10
noncomputable abbrev f11 := CertG13_11.f11

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS13.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13
