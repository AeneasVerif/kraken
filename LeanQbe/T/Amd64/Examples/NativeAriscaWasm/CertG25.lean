/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25_6

/-! # Amd64 Guest Cert Shard G25 (`GuestFlatS25`, `10` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

noncomputable abbrev f0 := CertG25_0.f0
noncomputable abbrev f1 := CertG25_1.f1
noncomputable abbrev f2 := CertG25_2.f2
noncomputable abbrev f3 := CertG25_3.f3
noncomputable abbrev f4 := CertG25_3.f4
noncomputable abbrev f5 := CertG25_3.f5
noncomputable abbrev f6 := CertG25_4.f6
noncomputable abbrev f7 := CertG25_4.f7
noncomputable abbrev f8 := CertG25_5.f8
noncomputable abbrev f9 := CertG25_6.f9

@[expose] noncomputable def certs : List GuestFnCert :=
  [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]

theorem flats_eq : certs.map GuestFnCert.flat = GuestFlatS25.flats := rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25
