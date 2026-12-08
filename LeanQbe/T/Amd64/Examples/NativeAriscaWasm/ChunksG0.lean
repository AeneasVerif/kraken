/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG02
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG03
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG05
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG06

/-! # Guest Program Slices G0 (`ds0..ds36`, `37` slices, `80592` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

@[expose] noncomputable def certsG0 : List GuestFnCert :=
  CertG00.certs ++ CertG01.certs ++ CertG02.certs ++ CertG03.certs ++ CertG04.certs ++
  CertG05.certs ++ CertG06.certs

@[expose] noncomputable def bin0 : List GuestFnCert :=
  [ CertG00.f0, CertG00.f1, CertG00.f2, CertG00.f3 ]
@[expose] noncomputable def ds0 : _root_.Program :=
  (bin0.map GuestFnCert.code).flatten

@[expose] noncomputable def bin1 : List GuestFnCert :=
  [ CertG00.f4, CertG00.f5, CertG00.f6, CertG00.f7 ]
@[expose] noncomputable def ds1 : _root_.Program :=
  (bin1.map GuestFnCert.code).flatten

@[expose] noncomputable def bin2 : List GuestFnCert :=
  [ CertG00.f8, CertG00.f9, CertG00.f10, CertG00.f11, CertG01.f0, CertG01.f1 ]
@[expose] noncomputable def ds2 : _root_.Program :=
  (bin2.map GuestFnCert.code).flatten

@[expose] noncomputable def bin3 : List GuestFnCert :=
  [ CertG01.f2, CertG01.f3, CertG01.f4, CertG01.f5, CertG01.f6 ]
@[expose] noncomputable def ds3 : _root_.Program :=
  (bin3.map GuestFnCert.code).flatten

@[expose] noncomputable def bin4 : List GuestFnCert :=
  [ CertG01.f7 ]
@[expose] noncomputable def ds4 : _root_.Program :=
  (bin4.map GuestFnCert.code).flatten

@[expose] noncomputable def bin5 : List GuestFnCert :=
  [ CertG01.f8, CertG01.f9, CertG01.f10 ]
@[expose] noncomputable def ds5 : _root_.Program :=
  (bin5.map GuestFnCert.code).flatten

@[expose] noncomputable def bin6 : List GuestFnCert :=
  [ CertG01.f11, CertG02.f0 ]
@[expose] noncomputable def ds6 : _root_.Program :=
  (bin6.map GuestFnCert.code).flatten

@[expose] noncomputable def bin7 : List GuestFnCert :=
  [ CertG02.f1, CertG02.f2 ]
@[expose] noncomputable def ds7 : _root_.Program :=
  (bin7.map GuestFnCert.code).flatten

@[expose] noncomputable def bin8 : List GuestFnCert :=
  [ CertG02.f3, CertG02.f4 ]
@[expose] noncomputable def ds8 : _root_.Program :=
  (bin8.map GuestFnCert.code).flatten

@[expose] noncomputable def bin9 : List GuestFnCert :=
  [ CertG02.f5 ]
@[expose] noncomputable def ds9 : _root_.Program :=
  (bin9.map GuestFnCert.code).flatten

@[expose] noncomputable def bin10 : List GuestFnCert :=
  [ CertG02.f6, CertG02.f7 ]
@[expose] noncomputable def ds10 : _root_.Program :=
  (bin10.map GuestFnCert.code).flatten

@[expose] noncomputable def bin11 : List GuestFnCert :=
  [ CertG02.f8, CertG02.f9 ]
@[expose] noncomputable def ds11 : _root_.Program :=
  (bin11.map GuestFnCert.code).flatten

@[expose] noncomputable def bin12 : List GuestFnCert :=
  [ CertG02.f10, CertG02.f11 ]
@[expose] noncomputable def ds12 : _root_.Program :=
  (bin12.map GuestFnCert.code).flatten

@[expose] noncomputable def bin13 : List GuestFnCert :=
  [ CertG03.f0, CertG03.f1 ]
@[expose] noncomputable def ds13 : _root_.Program :=
  (bin13.map GuestFnCert.code).flatten

@[expose] noncomputable def bin14 : List GuestFnCert :=
  [ CertG03.f2 ]
@[expose] noncomputable def ds14 : _root_.Program :=
  (bin14.map GuestFnCert.code).flatten

@[expose] noncomputable def bin15 : List GuestFnCert :=
  [ CertG03.f3 ]
@[expose] noncomputable def ds15 : _root_.Program :=
  (bin15.map GuestFnCert.code).flatten

@[expose] noncomputable def bin16 : List GuestFnCert :=
  [ CertG03.f4, CertG03.f5, CertG03.f6 ]
@[expose] noncomputable def ds16 : _root_.Program :=
  (bin16.map GuestFnCert.code).flatten

@[expose] noncomputable def bin17 : List GuestFnCert :=
  [ CertG03.f7 ]
@[expose] noncomputable def ds17 : _root_.Program :=
  (bin17.map GuestFnCert.code).flatten

@[expose] noncomputable def bin18 : List GuestFnCert :=
  [ CertG03.f8, CertG03.f9 ]
@[expose] noncomputable def ds18 : _root_.Program :=
  (bin18.map GuestFnCert.code).flatten

@[expose] noncomputable def bin19 : List GuestFnCert :=
  [ CertG03.f10, CertG03.f11 ]
@[expose] noncomputable def ds19 : _root_.Program :=
  (bin19.map GuestFnCert.code).flatten

@[expose] noncomputable def bin20 : List GuestFnCert :=
  [ CertG04.f0 ]
@[expose] noncomputable def ds20 : _root_.Program :=
  (bin20.map GuestFnCert.code).flatten

@[expose] noncomputable def bin21 : List GuestFnCert :=
  [ CertG04.f1 ]
@[expose] noncomputable def ds21 : _root_.Program :=
  (bin21.map GuestFnCert.code).flatten

@[expose] noncomputable def bin22 : List GuestFnCert :=
  [ CertG04.f2, CertG04.f3 ]
@[expose] noncomputable def ds22 : _root_.Program :=
  (bin22.map GuestFnCert.code).flatten

@[expose] noncomputable def bin23 : List GuestFnCert :=
  [ CertG04.f4, CertG04.f5 ]
@[expose] noncomputable def ds23 : _root_.Program :=
  (bin23.map GuestFnCert.code).flatten

@[expose] noncomputable def bin24 : List GuestFnCert :=
  [ CertG04.f6, CertG04.f7 ]
@[expose] noncomputable def ds24 : _root_.Program :=
  (bin24.map GuestFnCert.code).flatten

@[expose] noncomputable def bin25 : List GuestFnCert :=
  [ CertG04.f8, CertG04.f9, CertG04.f10 ]
@[expose] noncomputable def ds25 : _root_.Program :=
  (bin25.map GuestFnCert.code).flatten

@[expose] noncomputable def bin26 : List GuestFnCert :=
  [ CertG04.f11, CertG05.f0, CertG05.f1, CertG05.f2 ]
@[expose] noncomputable def ds26 : _root_.Program :=
  (bin26.map GuestFnCert.code).flatten

@[expose] noncomputable def bin27 : List GuestFnCert :=
  [ CertG05.f3 ]
@[expose] noncomputable def ds27 : _root_.Program :=
  (bin27.map GuestFnCert.code).flatten

@[expose] noncomputable def bin28 : List GuestFnCert :=
  [ CertG05.f4, CertG05.f5 ]
@[expose] noncomputable def ds28 : _root_.Program :=
  (bin28.map GuestFnCert.code).flatten

@[expose] noncomputable def bin29 : List GuestFnCert :=
  [ CertG05.f6 ]
@[expose] noncomputable def ds29 : _root_.Program :=
  (bin29.map GuestFnCert.code).flatten

@[expose] noncomputable def bin30 : List GuestFnCert :=
  [ CertG05.f7 ]
@[expose] noncomputable def ds30 : _root_.Program :=
  (bin30.map GuestFnCert.code).flatten

@[expose] noncomputable def bin31 : List GuestFnCert :=
  [ CertG05.f8, CertG05.f9, CertG05.f10, CertG05.f11, CertG06.f0 ]
@[expose] noncomputable def ds31 : _root_.Program :=
  (bin31.map GuestFnCert.code).flatten

@[expose] noncomputable def bin32 : List GuestFnCert :=
  [ CertG06.f1 ]
@[expose] noncomputable def ds32 : _root_.Program :=
  (bin32.map GuestFnCert.code).flatten

@[expose] noncomputable def bin33 : List GuestFnCert :=
  [ CertG06.f2 ]
@[expose] noncomputable def ds33 : _root_.Program :=
  (bin33.map GuestFnCert.code).flatten

@[expose] noncomputable def bin34 : List GuestFnCert :=
  [ CertG06.f3, CertG06.f4 ]
@[expose] noncomputable def ds34 : _root_.Program :=
  (bin34.map GuestFnCert.code).flatten

@[expose] noncomputable def bin35 : List GuestFnCert :=
  [ CertG06.f5, CertG06.f6, CertG06.f7 ]
@[expose] noncomputable def ds35 : _root_.Program :=
  (bin35.map GuestFnCert.code).flatten

@[expose] noncomputable def bin36 : List GuestFnCert :=
  [ CertG06.f8, CertG06.f9, CertG06.f10, CertG06.f11 ]
@[expose] noncomputable def ds36 : _root_.Program :=
  (bin36.map GuestFnCert.code).flatten

private theorem flatten_map_flatten {α β : Type} (f : α → List β) :
    ∀ (bs : List (List α)),
      (bs.flatten.map f).flatten = (bs.map fun b => (b.map f).flatten).flatten
  | [] => rfl
  | b :: bs => by
    simp only [List.flatten_cons, List.map_append, List.flatten_append, List.map_cons,
      flatten_map_flatten f bs]

theorem codeG0_eq_flatten :
    (certsG0.map GuestFnCert.code).flatten =
      [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16
      , ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29, ds30, ds31
      , ds32, ds33, ds34, ds35, ds36 ].flatten :=
  flatten_map_flatten GuestFnCert.code
    [ bin0, bin1, bin2, bin3, bin4, bin5, bin6, bin7, bin8, bin9, bin10, bin11, bin12, bin13
    , bin14, bin15, bin16, bin17, bin18, bin19, bin20, bin21, bin22, bin23, bin24, bin25, bin26
    , bin27, bin28, bin29, bin30, bin31, bin32, bin33, bin34, bin35, bin36 ]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
