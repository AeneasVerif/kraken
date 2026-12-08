/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG21
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG22
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG23
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25

/-! # Guest Program Slices G3 (`ds110..ds143`, `34` slices, `71510` dirs) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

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

private theorem flatten_map_flatten {α β : Type} (f : α → List β) :
    ∀ (bs : List (List α)),
      (bs.flatten.map f).flatten = (bs.map fun b => (b.map f).flatten).flatten
  | [] => rfl
  | b :: bs => by
    simp only [List.flatten_cons, List.map_append, List.flatten_append, List.map_cons,
      flatten_map_flatten f bs]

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

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
