/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH3

/-! # Coalesced Program Slices for Amd64 `NativeAriscaWasm` (`ds0..ds150`, `151` Shards) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T LeanQbe.T.Amd64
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

theorem codeG1_eq_flatten :
    (certsG1.map GuestFnCert.code).flatten =
      [ ds37, ds38, ds39, ds40, ds41, ds42, ds43, ds44, ds45, ds46, ds47, ds48, ds49, ds50, ds51
      , ds52, ds53, ds54, ds55, ds56, ds57, ds58, ds59, ds60, ds61, ds62, ds63, ds64, ds65, ds66
      , ds67, ds68, ds69, ds70 ].flatten :=
  flatten_map_flatten GuestFnCert.code
    [ bin37, bin38, bin39, bin40, bin41, bin42, bin43, bin44, bin45, bin46, bin47, bin48, bin49
    , bin50, bin51, bin52, bin53, bin54, bin55, bin56, bin57, bin58, bin59, bin60, bin61, bin62
    , bin63, bin64, bin65, bin66, bin67, bin68, bin69, bin70 ]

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

@[expose] noncomputable def certsG3 : List GuestFnCert :=
  CertG20.certs ++ CertG21.certs ++ CertG22.certs ++ CertG23.certs ++ CertG24.certs ++
  CertG25.certs

@[expose] noncomputable def bin110 : List GuestFnCert :=
  [ CertG20.f0, CertG20.f1 ]
@[expose] noncomputable def ds110 : _root_.Program :=
  (bin110.map GuestFnCert.code).flatten

@[expose] noncomputable def bin111 : List GuestFnCert :=
  [ CertG20.f2, CertG20.f3 ]
@[expose] noncomputable def ds111 : _root_.Program :=
  (bin111.map GuestFnCert.code).flatten

@[expose] noncomputable def bin112 : List GuestFnCert :=
  [ CertG20.f4, CertG20.f5 ]
@[expose] noncomputable def ds112 : _root_.Program :=
  (bin112.map GuestFnCert.code).flatten

@[expose] noncomputable def bin113 : List GuestFnCert :=
  [ CertG20.f6, CertG20.f7, CertG20.f8, CertG20.f9 ]
@[expose] noncomputable def ds113 : _root_.Program :=
  (bin113.map GuestFnCert.code).flatten

@[expose] noncomputable def bin114 : List GuestFnCert :=
  [ CertG20.f10, CertG20.f11 ]
@[expose] noncomputable def ds114 : _root_.Program :=
  (bin114.map GuestFnCert.code).flatten

@[expose] noncomputable def bin115 : List GuestFnCert :=
  [ CertG21.f0 ]
@[expose] noncomputable def ds115 : _root_.Program :=
  (bin115.map GuestFnCert.code).flatten

@[expose] noncomputable def bin116 : List GuestFnCert :=
  [ CertG21.f1, CertG21.f2, CertG21.f3 ]
@[expose] noncomputable def ds116 : _root_.Program :=
  (bin116.map GuestFnCert.code).flatten

@[expose] noncomputable def bin117 : List GuestFnCert :=
  [ CertG21.f4, CertG21.f5 ]
@[expose] noncomputable def ds117 : _root_.Program :=
  (bin117.map GuestFnCert.code).flatten

@[expose] noncomputable def bin118 : List GuestFnCert :=
  [ CertG21.f6, CertG21.f7 ]
@[expose] noncomputable def ds118 : _root_.Program :=
  (bin118.map GuestFnCert.code).flatten

@[expose] noncomputable def bin119 : List GuestFnCert :=
  [ CertG21.f8 ]
@[expose] noncomputable def ds119 : _root_.Program :=
  (bin119.map GuestFnCert.code).flatten

@[expose] noncomputable def bin120 : List GuestFnCert :=
  [ CertG21.f9 ]
@[expose] noncomputable def ds120 : _root_.Program :=
  (bin120.map GuestFnCert.code).flatten

@[expose] noncomputable def bin121 : List GuestFnCert :=
  [ CertG21.f10, CertG21.f11 ]
@[expose] noncomputable def ds121 : _root_.Program :=
  (bin121.map GuestFnCert.code).flatten

@[expose] noncomputable def bin122 : List GuestFnCert :=
  [ CertG22.f0 ]
@[expose] noncomputable def ds122 : _root_.Program :=
  (bin122.map GuestFnCert.code).flatten

@[expose] noncomputable def bin123 : List GuestFnCert :=
  [ CertG22.f1, CertG22.f2 ]
@[expose] noncomputable def ds123 : _root_.Program :=
  (bin123.map GuestFnCert.code).flatten

@[expose] noncomputable def bin124 : List GuestFnCert :=
  [ CertG22.f3, CertG22.f4 ]
@[expose] noncomputable def ds124 : _root_.Program :=
  (bin124.map GuestFnCert.code).flatten

@[expose] noncomputable def bin125 : List GuestFnCert :=
  [ CertG22.f5 ]
@[expose] noncomputable def ds125 : _root_.Program :=
  (bin125.map GuestFnCert.code).flatten

@[expose] noncomputable def bin126 : List GuestFnCert :=
  [ CertG22.f6, CertG22.f7, CertG22.f8 ]
@[expose] noncomputable def ds126 : _root_.Program :=
  (bin126.map GuestFnCert.code).flatten

@[expose] noncomputable def bin127 : List GuestFnCert :=
  [ CertG22.f9, CertG22.f10, CertG22.f11 ]
@[expose] noncomputable def ds127 : _root_.Program :=
  (bin127.map GuestFnCert.code).flatten

@[expose] noncomputable def bin128 : List GuestFnCert :=
  [ CertG23.f0, CertG23.f1 ]
@[expose] noncomputable def ds128 : _root_.Program :=
  (bin128.map GuestFnCert.code).flatten

@[expose] noncomputable def bin129 : List GuestFnCert :=
  [ CertG23.f2, CertG23.f3 ]
@[expose] noncomputable def ds129 : _root_.Program :=
  (bin129.map GuestFnCert.code).flatten

@[expose] noncomputable def bin130 : List GuestFnCert :=
  [ CertG23.f4 ]
@[expose] noncomputable def ds130 : _root_.Program :=
  (bin130.map GuestFnCert.code).flatten

@[expose] noncomputable def bin131 : List GuestFnCert :=
  [ CertG23.f5 ]
@[expose] noncomputable def ds131 : _root_.Program :=
  (bin131.map GuestFnCert.code).flatten

@[expose] noncomputable def bin132 : List GuestFnCert :=
  [ CertG23.f6 ]
@[expose] noncomputable def ds132 : _root_.Program :=
  (bin132.map GuestFnCert.code).flatten

@[expose] noncomputable def bin133 : List GuestFnCert :=
  [ CertG23.f7, CertG23.f8 ]
@[expose] noncomputable def ds133 : _root_.Program :=
  (bin133.map GuestFnCert.code).flatten

@[expose] noncomputable def bin134 : List GuestFnCert :=
  [ CertG23.f9, CertG23.f10 ]
@[expose] noncomputable def ds134 : _root_.Program :=
  (bin134.map GuestFnCert.code).flatten

@[expose] noncomputable def bin135 : List GuestFnCert :=
  [ CertG23.f11, CertG24.f0 ]
@[expose] noncomputable def ds135 : _root_.Program :=
  (bin135.map GuestFnCert.code).flatten

@[expose] noncomputable def bin136 : List GuestFnCert :=
  [ CertG24.f1 ]
@[expose] noncomputable def ds136 : _root_.Program :=
  (bin136.map GuestFnCert.code).flatten

@[expose] noncomputable def bin137 : List GuestFnCert :=
  [ CertG24.f2 ]
@[expose] noncomputable def ds137 : _root_.Program :=
  (bin137.map GuestFnCert.code).flatten

@[expose] noncomputable def bin138 : List GuestFnCert :=
  [ CertG24.f3, CertG24.f4, CertG24.f5, CertG24.f6, CertG24.f7, CertG24.f8, CertG24.f9 ]
@[expose] noncomputable def ds138 : _root_.Program :=
  (bin138.map GuestFnCert.code).flatten

@[expose] noncomputable def bin139 : List GuestFnCert :=
  [ CertG24.f10, CertG24.f11 ]
@[expose] noncomputable def ds139 : _root_.Program :=
  (bin139.map GuestFnCert.code).flatten

@[expose] noncomputable def bin140 : List GuestFnCert :=
  [ CertG25.f0 ]
@[expose] noncomputable def ds140 : _root_.Program :=
  (bin140.map GuestFnCert.code).flatten

@[expose] noncomputable def bin141 : List GuestFnCert :=
  [ CertG25.f1 ]
@[expose] noncomputable def ds141 : _root_.Program :=
  (bin141.map GuestFnCert.code).flatten

@[expose] noncomputable def bin142 : List GuestFnCert :=
  [ CertG25.f2, CertG25.f3, CertG25.f4, CertG25.f5, CertG25.f6, CertG25.f7 ]
@[expose] noncomputable def ds142 : _root_.Program :=
  (bin142.map GuestFnCert.code).flatten

@[expose] noncomputable def bin143 : List GuestFnCert :=
  [ CertG25.f8, CertG25.f9 ]
@[expose] noncomputable def ds143 : _root_.Program :=
  (bin143.map GuestFnCert.code).flatten

theorem codeG3_eq_flatten :
    (certsG3.map GuestFnCert.code).flatten =
      [ ds110, ds111, ds112, ds113, ds114, ds115, ds116, ds117, ds118, ds119, ds120, ds121, ds122
      , ds123, ds124, ds125, ds126, ds127, ds128, ds129, ds130, ds131, ds132, ds133, ds134, ds135
      , ds136, ds137, ds138, ds139, ds140, ds141, ds142, ds143 ].flatten :=
  flatten_map_flatten GuestFnCert.code
    [ bin110, bin111, bin112, bin113, bin114, bin115, bin116, bin117, bin118, bin119, bin120
    , bin121, bin122, bin123, bin124, bin125, bin126, bin127, bin128, bin129, bin130, bin131
    , bin132, bin133, bin134, bin135, bin136, bin137, bin138, bin139, bin140, bin141, bin142
    , bin143 ]

@[expose] noncomputable def ds144 : _root_.Program :=
  chunksCode (CertH0.segA.chunks ++ CertH0.segB.chunks)

@[expose] noncomputable def ds145 : _root_.Program :=
  chunksCode CertH0.segCPre.chunks ++ CertH0Mp.f_mp.code ++ chunksCode CertH0.segCPost.chunks

@[expose] noncomputable def ds146 : _root_.Program :=
  chunksCode CertH0.segD.chunks

@[expose] noncomputable def ds147 : _root_.Program :=
  chunksCode (CertH0.segE.chunks ++ CertH1.segA.chunks ++ CertH1.segB.chunks)

@[expose] noncomputable def ds148 : _root_.Program :=
  chunksCode (CertH2.segA.chunks ++ CertH2.segB.chunks ++ CertH2.segC.chunks)

@[expose] noncomputable def ds149 : _root_.Program :=
  chunksCode (CertH2.segD.chunks ++ CertH2.segE.chunks)

@[expose] noncomputable def ds150 : _root_.Program :=
  chunksCode (CertH2.segF.chunks ++ CertH3.sArt.chunks ++ CertH3.sNat.chunks)

theorem hostCode_eq_flatten :
    chunksCode (SegChunks.allChunks [CertH0.segPre]) ++
      (CertH0Mp.f_mp.code ++
        chunksCode (SegChunks.allChunks [CertH0.segPost, CertH1.seg, CertH2.seg, CertH3.seg])) =
      [ ds144, ds145, ds146, ds147, ds148, ds149, ds150 ].flatten := by
  dsimp only [SegChunks.allChunks, CertH0.segPre, CertH0.segPost, CertH1.seg, CertH2.seg,
    CertH3.seg, SegChunks.ofList, ds144, ds145, ds146, ds147, ds148, ds149, ds150,
    List.flatten_cons, List.flatten_nil]
  simp only [SegChunks.chunksCode_append, List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm

end
