/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG07
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG09
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG11
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG12

/-! # Guest Program Slices G1 (`ds37..ds70`, `34` slices, `73320` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

@[expose] noncomputable def certsG1 : List GuestFnCert :=
  CertG07.certs ++ CertG08.certs ++ CertG09.certs ++ CertG10.certs ++ CertG11.certs ++
  CertG12.certs

@[expose] noncomputable def bin37 : List GuestFnCert :=
  [ CertG07.f0 ]
@[expose] noncomputable def ds37 : _root_.Program :=
  (bin37.map GuestFnCert.code).flatten

@[expose] noncomputable def bin38 : List GuestFnCert :=
  [ CertG07.f1, CertG07.f2, CertG07.f3 ]
@[expose] noncomputable def ds38 : _root_.Program :=
  (bin38.map GuestFnCert.code).flatten

@[expose] noncomputable def bin39 : List GuestFnCert :=
  [ CertG07.f4 ]
@[expose] noncomputable def ds39 : _root_.Program :=
  (bin39.map GuestFnCert.code).flatten

@[expose] noncomputable def bin40 : List GuestFnCert :=
  [ CertG07.f5, CertG07.f6, CertG07.f7 ]
@[expose] noncomputable def ds40 : _root_.Program :=
  (bin40.map GuestFnCert.code).flatten

@[expose] noncomputable def bin41 : List GuestFnCert :=
  [ CertG07.f8, CertG07.f9, CertG07.f10, CertG07.f11 ]
@[expose] noncomputable def ds41 : _root_.Program :=
  (bin41.map GuestFnCert.code).flatten

@[expose] noncomputable def bin42 : List GuestFnCert :=
  [ CertG08.f0, CertG08.f1 ]
@[expose] noncomputable def ds42 : _root_.Program :=
  (bin42.map GuestFnCert.code).flatten

@[expose] noncomputable def bin43 : List GuestFnCert :=
  [ CertG08.f2, CertG08.f3, CertG08.f4, CertG08.f5, CertG08.f6 ]
@[expose] noncomputable def ds43 : _root_.Program :=
  (bin43.map GuestFnCert.code).flatten

@[expose] noncomputable def bin44 : List GuestFnCert :=
  [ CertG08.f7, CertG08.f8, CertG08.f9 ]
@[expose] noncomputable def ds44 : _root_.Program :=
  (bin44.map GuestFnCert.code).flatten

@[expose] noncomputable def bin45 : List GuestFnCert :=
  [ CertG08.f10, CertG08.f11 ]
@[expose] noncomputable def ds45 : _root_.Program :=
  (bin45.map GuestFnCert.code).flatten

@[expose] noncomputable def bin46 : List GuestFnCert :=
  [ CertG09.f0, CertG09.f1 ]
@[expose] noncomputable def ds46 : _root_.Program :=
  (bin46.map GuestFnCert.code).flatten

@[expose] noncomputable def bin47 : List GuestFnCert :=
  [ CertG09.f2, CertG09.f3, CertG09.f4 ]
@[expose] noncomputable def ds47 : _root_.Program :=
  (bin47.map GuestFnCert.code).flatten

@[expose] noncomputable def bin48 : List GuestFnCert :=
  [ CertG09.f5, CertG09.f6 ]
@[expose] noncomputable def ds48 : _root_.Program :=
  (bin48.map GuestFnCert.code).flatten

@[expose] noncomputable def bin49 : List GuestFnCert :=
  [ CertG09.f7, CertG09.f8, CertG09.f9 ]
@[expose] noncomputable def ds49 : _root_.Program :=
  (bin49.map GuestFnCert.code).flatten

@[expose] noncomputable def bin50 : List GuestFnCert :=
  [ CertG09.f10 ]
@[expose] noncomputable def ds50 : _root_.Program :=
  (bin50.map GuestFnCert.code).flatten

@[expose] noncomputable def bin51 : List GuestFnCert :=
  [ CertG09.f11, CertG10.f0 ]
@[expose] noncomputable def ds51 : _root_.Program :=
  (bin51.map GuestFnCert.code).flatten

@[expose] noncomputable def bin52 : List GuestFnCert :=
  [ CertG10.f1, CertG10.f2 ]
@[expose] noncomputable def ds52 : _root_.Program :=
  (bin52.map GuestFnCert.code).flatten

@[expose] noncomputable def bin53 : List GuestFnCert :=
  [ CertG10.f3, CertG10.f4 ]
@[expose] noncomputable def ds53 : _root_.Program :=
  (bin53.map GuestFnCert.code).flatten

@[expose] noncomputable def bin54 : List GuestFnCert :=
  [ CertG10.f5, CertG10.f6 ]
@[expose] noncomputable def ds54 : _root_.Program :=
  (bin54.map GuestFnCert.code).flatten

@[expose] noncomputable def bin55 : List GuestFnCert :=
  [ CertG10.f7 ]
@[expose] noncomputable def ds55 : _root_.Program :=
  (bin55.map GuestFnCert.code).flatten

@[expose] noncomputable def bin56 : List GuestFnCert :=
  [ CertG10.f8, CertG10.f9, CertG10.f10 ]
@[expose] noncomputable def ds56 : _root_.Program :=
  (bin56.map GuestFnCert.code).flatten

@[expose] noncomputable def bin57 : List GuestFnCert :=
  [ CertG10.f11, CertG11.f0 ]
@[expose] noncomputable def ds57 : _root_.Program :=
  (bin57.map GuestFnCert.code).flatten

@[expose] noncomputable def bin58 : List GuestFnCert :=
  [ CertG11.f1, CertG11.f2 ]
@[expose] noncomputable def ds58 : _root_.Program :=
  (bin58.map GuestFnCert.code).flatten

@[expose] noncomputable def bin59 : List GuestFnCert :=
  [ CertG11.f3, CertG11.f4 ]
@[expose] noncomputable def ds59 : _root_.Program :=
  (bin59.map GuestFnCert.code).flatten

@[expose] noncomputable def bin60 : List GuestFnCert :=
  [ CertG11.f5 ]
@[expose] noncomputable def ds60 : _root_.Program :=
  (bin60.map GuestFnCert.code).flatten

@[expose] noncomputable def bin61 : List GuestFnCert :=
  [ CertG11.f6, CertG11.f7 ]
@[expose] noncomputable def ds61 : _root_.Program :=
  (bin61.map GuestFnCert.code).flatten

@[expose] noncomputable def bin62 : List GuestFnCert :=
  [ CertG11.f8, CertG11.f9, CertG11.f10 ]
@[expose] noncomputable def ds62 : _root_.Program :=
  (bin62.map GuestFnCert.code).flatten

@[expose] noncomputable def bin63 : List GuestFnCert :=
  [ CertG11.f11 ]
@[expose] noncomputable def ds63 : _root_.Program :=
  (bin63.map GuestFnCert.code).flatten

@[expose] noncomputable def bin64 : List GuestFnCert :=
  [ CertG12.f0, CertG12.f1, CertG12.f2 ]
@[expose] noncomputable def ds64 : _root_.Program :=
  (bin64.map GuestFnCert.code).flatten

@[expose] noncomputable def bin65 : List GuestFnCert :=
  [ CertG12.f3, CertG12.f4 ]
@[expose] noncomputable def ds65 : _root_.Program :=
  (bin65.map GuestFnCert.code).flatten

@[expose] noncomputable def bin66 : List GuestFnCert :=
  [ CertG12.f5 ]
@[expose] noncomputable def ds66 : _root_.Program :=
  (bin66.map GuestFnCert.code).flatten

@[expose] noncomputable def bin67 : List GuestFnCert :=
  [ CertG12.f6, CertG12.f7 ]
@[expose] noncomputable def ds67 : _root_.Program :=
  (bin67.map GuestFnCert.code).flatten

@[expose] noncomputable def bin68 : List GuestFnCert :=
  [ CertG12.f8 ]
@[expose] noncomputable def ds68 : _root_.Program :=
  (bin68.map GuestFnCert.code).flatten

@[expose] noncomputable def bin69 : List GuestFnCert :=
  [ CertG12.f9 ]
@[expose] noncomputable def ds69 : _root_.Program :=
  (bin69.map GuestFnCert.code).flatten

@[expose] noncomputable def bin70 : List GuestFnCert :=
  [ CertG12.f10, CertG12.f11 ]
@[expose] noncomputable def ds70 : _root_.Program :=
  (bin70.map GuestFnCert.code).flatten

private theorem flatten_map_flatten {α β : Type} (f : α → List β) :
    ∀ (bs : List (List α)),
      (bs.flatten.map f).flatten = (bs.map fun b => (b.map f).flatten).flatten
  | [] => rfl
  | b :: bs => by
    simp only [List.flatten_cons, List.map_append, List.flatten_append, List.map_cons,
      flatten_map_flatten f bs]

theorem codeG1_eq_flatten :
    (certsG1.map GuestFnCert.code).flatten =
      [ ds37, ds38, ds39, ds40, ds41, ds42, ds43, ds44, ds45, ds46, ds47, ds48, ds49, ds50, ds51
      , ds52, ds53, ds54, ds55, ds56, ds57, ds58, ds59, ds60, ds61, ds62, ds63, ds64, ds65, ds66
      , ds67, ds68, ds69, ds70 ].flatten :=
  flatten_map_flatten GuestFnCert.code
    [ bin37, bin38, bin39, bin40, bin41, bin42, bin43, bin44, bin45, bin46, bin47, bin48, bin49
    , bin50, bin51, bin52, bin53, bin54, bin55, bin56, bin57, bin58, bin59, bin60, bin61, bin62
    , bin63, bin64, bin65, bin66, bin67, bin68, bin69, bin70 ]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
