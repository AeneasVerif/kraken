/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG14
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG15
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG17
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19

/-! # Guest Program Slices G2 (`ds71..ds109`, `39` slices, `80466` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

@[expose] noncomputable def certsG2 : List GuestFnCert :=
  CertG13.certs ++ CertG14.certs ++ CertG15.certs ++ CertG16.certs ++ CertG17.certs ++
  CertG18.certs ++ CertG19.certs

@[expose] noncomputable def bin71 : List GuestFnCert :=
  [ CertG13.f0, CertG13.f1, CertG13.f2 ]
@[expose] noncomputable def ds71 : _root_.Program :=
  (bin71.map GuestFnCert.code).flatten

@[expose] noncomputable def bin72 : List GuestFnCert :=
  [ CertG13.f3, CertG13.f4 ]
@[expose] noncomputable def ds72 : _root_.Program :=
  (bin72.map GuestFnCert.code).flatten

@[expose] noncomputable def bin73 : List GuestFnCert :=
  [ CertG13.f5, CertG13.f6 ]
@[expose] noncomputable def ds73 : _root_.Program :=
  (bin73.map GuestFnCert.code).flatten

@[expose] noncomputable def bin74 : List GuestFnCert :=
  [ CertG13.f7 ]
@[expose] noncomputable def ds74 : _root_.Program :=
  (bin74.map GuestFnCert.code).flatten

@[expose] noncomputable def bin75 : List GuestFnCert :=
  [ CertG13.f8, CertG13.f9 ]
@[expose] noncomputable def ds75 : _root_.Program :=
  (bin75.map GuestFnCert.code).flatten

@[expose] noncomputable def bin76 : List GuestFnCert :=
  [ CertG13.f10, CertG13.f11, CertG14.f0 ]
@[expose] noncomputable def ds76 : _root_.Program :=
  (bin76.map GuestFnCert.code).flatten

@[expose] noncomputable def bin77 : List GuestFnCert :=
  [ CertG14.f1, CertG14.f2 ]
@[expose] noncomputable def ds77 : _root_.Program :=
  (bin77.map GuestFnCert.code).flatten

@[expose] noncomputable def bin78 : List GuestFnCert :=
  [ CertG14.f3 ]
@[expose] noncomputable def ds78 : _root_.Program :=
  (bin78.map GuestFnCert.code).flatten

@[expose] noncomputable def bin79 : List GuestFnCert :=
  [ CertG14.f4, CertG14.f5, CertG14.f6 ]
@[expose] noncomputable def ds79 : _root_.Program :=
  (bin79.map GuestFnCert.code).flatten

@[expose] noncomputable def bin80 : List GuestFnCert :=
  [ CertG14.f7, CertG14.f8, CertG14.f9, CertG14.f10 ]
@[expose] noncomputable def ds80 : _root_.Program :=
  (bin80.map GuestFnCert.code).flatten

@[expose] noncomputable def bin81 : List GuestFnCert :=
  [ CertG14.f11, CertG15.f0, CertG15.f1 ]
@[expose] noncomputable def ds81 : _root_.Program :=
  (bin81.map GuestFnCert.code).flatten

@[expose] noncomputable def bin82 : List GuestFnCert :=
  [ CertG15.f2, CertG15.f3, CertG15.f4 ]
@[expose] noncomputable def ds82 : _root_.Program :=
  (bin82.map GuestFnCert.code).flatten

@[expose] noncomputable def bin83 : List GuestFnCert :=
  [ CertG15.f5, CertG15.f6 ]
@[expose] noncomputable def ds83 : _root_.Program :=
  (bin83.map GuestFnCert.code).flatten

@[expose] noncomputable def bin84 : List GuestFnCert :=
  [ CertG15.f7, CertG15.f8, CertG15.f9 ]
@[expose] noncomputable def ds84 : _root_.Program :=
  (bin84.map GuestFnCert.code).flatten

@[expose] noncomputable def bin85 : List GuestFnCert :=
  [ CertG15.f10 ]
@[expose] noncomputable def ds85 : _root_.Program :=
  (bin85.map GuestFnCert.code).flatten

@[expose] noncomputable def bin86 : List GuestFnCert :=
  [ CertG15.f11, CertG16.f0 ]
@[expose] noncomputable def ds86 : _root_.Program :=
  (bin86.map GuestFnCert.code).flatten

@[expose] noncomputable def bin87 : List GuestFnCert :=
  [ CertG16.f1, CertG16.f2, CertG16.f3, CertG16.f4 ]
@[expose] noncomputable def ds87 : _root_.Program :=
  (bin87.map GuestFnCert.code).flatten

@[expose] noncomputable def bin88 : List GuestFnCert :=
  [ CertG16.f5 ]
@[expose] noncomputable def ds88 : _root_.Program :=
  (bin88.map GuestFnCert.code).flatten

@[expose] noncomputable def bin89 : List GuestFnCert :=
  [ CertG16.f6, CertG16.f7 ]
@[expose] noncomputable def ds89 : _root_.Program :=
  (bin89.map GuestFnCert.code).flatten

@[expose] noncomputable def bin90 : List GuestFnCert :=
  [ CertG16.f8, CertG16.f9, CertG16.f10 ]
@[expose] noncomputable def ds90 : _root_.Program :=
  (bin90.map GuestFnCert.code).flatten

@[expose] noncomputable def bin91 : List GuestFnCert :=
  [ CertG16.f11, CertG17.f0 ]
@[expose] noncomputable def ds91 : _root_.Program :=
  (bin91.map GuestFnCert.code).flatten

@[expose] noncomputable def bin92 : List GuestFnCert :=
  [ CertG17.f1, CertG17.f2, CertG17.f3, CertG17.f4 ]
@[expose] noncomputable def ds92 : _root_.Program :=
  (bin92.map GuestFnCert.code).flatten

@[expose] noncomputable def bin93 : List GuestFnCert :=
  [ CertG17.f5, CertG17.f6 ]
@[expose] noncomputable def ds93 : _root_.Program :=
  (bin93.map GuestFnCert.code).flatten

@[expose] noncomputable def bin94 : List GuestFnCert :=
  [ CertG17.f7, CertG17.f8 ]
@[expose] noncomputable def ds94 : _root_.Program :=
  (bin94.map GuestFnCert.code).flatten

@[expose] noncomputable def bin95 : List GuestFnCert :=
  [ CertG17.f9, CertG17.f10 ]
@[expose] noncomputable def ds95 : _root_.Program :=
  (bin95.map GuestFnCert.code).flatten

@[expose] noncomputable def bin96 : List GuestFnCert :=
  [ CertG17.f11 ]
@[expose] noncomputable def ds96 : _root_.Program :=
  (bin96.map GuestFnCert.code).flatten

@[expose] noncomputable def bin97 : List GuestFnCert :=
  [ CertG18.f0 ]
@[expose] noncomputable def ds97 : _root_.Program :=
  (bin97.map GuestFnCert.code).flatten

@[expose] noncomputable def bin98 : List GuestFnCert :=
  [ CertG18.f1 ]
@[expose] noncomputable def ds98 : _root_.Program :=
  (bin98.map GuestFnCert.code).flatten

@[expose] noncomputable def bin99 : List GuestFnCert :=
  [ CertG18.f2 ]
@[expose] noncomputable def ds99 : _root_.Program :=
  (bin99.map GuestFnCert.code).flatten

@[expose] noncomputable def bin100 : List GuestFnCert :=
  [ CertG18.f3, CertG18.f4, CertG18.f5 ]
@[expose] noncomputable def ds100 : _root_.Program :=
  (bin100.map GuestFnCert.code).flatten

@[expose] noncomputable def bin101 : List GuestFnCert :=
  [ CertG18.f6, CertG18.f7, CertG18.f8, CertG18.f9 ]
@[expose] noncomputable def ds101 : _root_.Program :=
  (bin101.map GuestFnCert.code).flatten

@[expose] noncomputable def bin102 : List GuestFnCert :=
  [ CertG18.f10, CertG18.f11 ]
@[expose] noncomputable def ds102 : _root_.Program :=
  (bin102.map GuestFnCert.code).flatten

@[expose] noncomputable def bin103 : List GuestFnCert :=
  [ CertG19.f0 ]
@[expose] noncomputable def ds103 : _root_.Program :=
  (bin103.map GuestFnCert.code).flatten

@[expose] noncomputable def bin104 : List GuestFnCert :=
  [ CertG19.f1, CertG19.f2 ]
@[expose] noncomputable def ds104 : _root_.Program :=
  (bin104.map GuestFnCert.code).flatten

@[expose] noncomputable def bin105 : List GuestFnCert :=
  [ CertG19.f3, CertG19.f4, CertG19.f5, CertG19.f6 ]
@[expose] noncomputable def ds105 : _root_.Program :=
  (bin105.map GuestFnCert.code).flatten

@[expose] noncomputable def bin106 : List GuestFnCert :=
  [ CertG19.f7, CertG19.f8 ]
@[expose] noncomputable def ds106 : _root_.Program :=
  (bin106.map GuestFnCert.code).flatten

@[expose] noncomputable def bin107 : List GuestFnCert :=
  [ CertG19.f9 ]
@[expose] noncomputable def ds107 : _root_.Program :=
  (bin107.map GuestFnCert.code).flatten

@[expose] noncomputable def bin108 : List GuestFnCert :=
  [ CertG19.f10 ]
@[expose] noncomputable def ds108 : _root_.Program :=
  (bin108.map GuestFnCert.code).flatten

@[expose] noncomputable def bin109 : List GuestFnCert :=
  [ CertG19.f11 ]
@[expose] noncomputable def ds109 : _root_.Program :=
  (bin109.map GuestFnCert.code).flatten

private theorem flatten_map_flatten {α β : Type} (f : α → List β) :
    ∀ (bs : List (List α)),
      (bs.flatten.map f).flatten = (bs.map fun b => (b.map f).flatten).flatten
  | [] => rfl
  | b :: bs => by
    simp only [List.flatten_cons, List.map_append, List.flatten_append, List.map_cons,
      flatten_map_flatten f bs]

theorem codeG2_eq_flatten :
    (certsG2.map GuestFnCert.code).flatten =
      [ ds71, ds72, ds73, ds74, ds75, ds76, ds77, ds78, ds79, ds80, ds81, ds82, ds83, ds84, ds85
      , ds86, ds87, ds88, ds89, ds90, ds91, ds92, ds93, ds94, ds95, ds96, ds97, ds98, ds99, ds100
      , ds101, ds102, ds103, ds104, ds105, ds106, ds107, ds108, ds109 ].flatten :=
  flatten_map_flatten GuestFnCert.code
    [ bin71, bin72, bin73, bin74, bin75, bin76, bin77, bin78, bin79, bin80, bin81, bin82, bin83
    , bin84, bin85, bin86, bin87, bin88, bin89, bin90, bin91, bin92, bin93, bin94, bin95, bin96
    , bin97, bin98, bin99, bin100, bin101, bin102, bin103, bin104, bin105, bin106, bin107, bin108
    , bin109 ]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
