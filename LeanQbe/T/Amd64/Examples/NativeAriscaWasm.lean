/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Amd64.BitblastAriscaNativeCert
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check0
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check1
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check2
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check3
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check4
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check5
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check6
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check7
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check8
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check9
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check10
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check11
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check12
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check13
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check14
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check15
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check16
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check17
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check18
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check19
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check20
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check21
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check22
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check23
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check24
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check25
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check26
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check27
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check28
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check29
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check30
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check31
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check32
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check33
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check34
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check35
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check36
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check37
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check38
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check39
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.BitblastAriscaNativeCert
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check4
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check5
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check6
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check7
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check8
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check9
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check10
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check11
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check12
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check13
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check14
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check15
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check16
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check17
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check18
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check19
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check20
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check21
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check22
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check23
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check24
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check25
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check26
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check27
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check28
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check29
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check30
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check31
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check32
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check33
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check34
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check35
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check36
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check37
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check38
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Check39

/-!
# Closed x86-64 Realization of `shippedAriscaWasmUnit` (`NativeAriscaWasm`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `shippedAriscaImg`: kernel-validated `Nat`-literal image of `shippedAriscaX64Code`
  (`425` functions: `310` C++20 Wasm guest + `115` host, `151` sharded slices).
- `shippedAriscaRealX64 : Realization byteSem shippedAriscaWasmUnit`: closed host-free
  realization for `["bv_solve_bytes_arisca_native"]`, checked for `abiClean` and
  `noBareRelLabelProg`.
- Closed `shippedAriscaX64_pinned_spec`, `shippedAriscaX64_spec`,
  `shippedAriscaX64_consistent`, and `shippedAriscaX64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.BitblastAriscaNativeCert

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image shippedAriscaImg := shippedAriscaX64Code
  from
    [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16
    , ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29, ds30, ds31
    , ds32, ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41, ds42, ds43, ds44, ds45, ds46
    , ds47, ds48, ds49, ds50, ds51, ds52, ds53, ds54, ds55, ds56, ds57, ds58, ds59, ds60, ds61
    , ds62, ds63, ds64, ds65, ds66, ds67, ds68, ds69, ds70, ds71, ds72, ds73, ds74, ds75, ds76
    , ds77, ds78, ds79, ds80, ds81, ds82, ds83, ds84, ds85, ds86, ds87, ds88, ds89, ds90, ds91
    , ds92, ds93, ds94, ds95, ds96, ds97, ds98, ds99, ds100, ds101, ds102, ds103, ds104, ds105
    , ds106, ds107, ds108, ds109, ds110, ds111, ds112, ds113, ds114, ds115, ds116, ds117, ds118
    , ds119, ds120, ds121, ds122, ds123, ds124, ds125, ds126, ds127, ds128, ds129, ds130, ds131
    , ds132, ds133, ds134, ds135, ds136, ds137, ds138, ds139, ds140, ds141, ds142, ds143, ds144
    , ds145, ds146, ds147, ds148, ds149, ds150 ]
  with
    [ chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13
    , chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22, chk23, chk24, chk25, chk26
    , chk27, chk28, chk29, chk30, chk31, chk32, chk33, chk34, chk35, chk36, chk37, chk38, chk39
    , chk40, chk41, chk42, chk43, chk44, chk45, chk46, chk47, chk48, chk49, chk50, chk51, chk52
    , chk53, chk54, chk55, chk56, chk57, chk58, chk59, chk60, chk61, chk62, chk63, chk64, chk65
    , chk66, chk67, chk68, chk69, chk70, chk71, chk72, chk73, chk74, chk75, chk76, chk77, chk78
    , chk79, chk80, chk81, chk82, chk83, chk84, chk85, chk86, chk87, chk88, chk89, chk90, chk91
    , chk92, chk93, chk94, chk95, chk96, chk97, chk98, chk99, chk100, chk101, chk102, chk103
    , chk104, chk105, chk106, chk107, chk108, chk109, chk110, chk111, chk112, chk113, chk114
    , chk115, chk116, chk117, chk118, chk119, chk120, chk121, chk122, chk123, chk124, chk125
    , chk126, chk127, chk128, chk129, chk130, chk131, chk132, chk133, chk134, chk135, chk136
    , chk137, chk138, chk139, chk140, chk141, chk142, chk143, chk144, chk145, chk146, chk147
    , chk148, chk149, chk150 ]
  using shippedAriscaMeta
  (sorted := shippedAriscaMetaSorted)
  proof shippedAriscaCode_eq_flatten

private theorem abiClean_cons_flatten {ds : _root_.Program} {rest : List _root_.Program}
    (h1 : abiClean ds = true) (h2 : abiClean rest.flatten = true) :
    abiClean (ds :: rest).flatten = true := by
  rw [List.flatten_cons, abiClean_append, h1, h2]; rfl

private theorem abiClean_cons4_flatten {d0 d1 d2 d3 : _root_.Program}
    {rest : List _root_.Program}
    (h0 : abiClean d0 = true) (h1 : abiClean d1 = true)
    (h2 : abiClean d2 = true) (h3 : abiClean d3 = true)
    (hr : abiClean rest.flatten = true) :
    abiClean (d0 :: d1 :: d2 :: d3 :: rest).flatten = true := by
  simp only [List.flatten_cons, abiClean_append, h0, h1, h2, h3, hr]; rfl

private theorem noBareRel_cons_flatten {ds : _root_.Program} {rest : List _root_.Program}
    (h1 : noBareRelLabelProg ds = true) (h2 : noBareRelLabelProg rest.flatten = true) :
    noBareRelLabelProg (ds :: rest).flatten = true := by
  rw [List.flatten_cons, noBareRelLabelProg_append, h1, h2]; rfl

private theorem noBareRel_cons4_flatten {d0 d1 d2 d3 : _root_.Program}
    {rest : List _root_.Program}
    (h0 : noBareRelLabelProg d0 = true) (h1 : noBareRelLabelProg d1 = true)
    (h2 : noBareRelLabelProg d2 = true) (h3 : noBareRelLabelProg d3 = true)
    (hr : noBareRelLabelProg rest.flatten = true) :
    noBareRelLabelProg (d0 :: d1 :: d2 :: d3 :: rest).flatten = true := by
  simp only [List.flatten_cons, noBareRelLabelProg_append, h0, h1, h2, h3, hr]; rfl

public theorem shippedArisca_abiClean : abiClean shippedAriscaX64Code = true := by
  rw [shippedAriscaCode_eq_flatten]
  refine abiClean_cons4_flatten abiClean_ds0 abiClean_ds1 abiClean_ds2 abiClean_ds3 ?_
  refine abiClean_cons4_flatten abiClean_ds4 abiClean_ds5 abiClean_ds6 abiClean_ds7 ?_
  refine abiClean_cons4_flatten abiClean_ds8 abiClean_ds9 abiClean_ds10 abiClean_ds11 ?_
  refine abiClean_cons4_flatten abiClean_ds12 abiClean_ds13 abiClean_ds14 abiClean_ds15 ?_
  refine abiClean_cons4_flatten abiClean_ds16 abiClean_ds17 abiClean_ds18 abiClean_ds19 ?_
  refine abiClean_cons4_flatten abiClean_ds20 abiClean_ds21 abiClean_ds22 abiClean_ds23 ?_
  refine abiClean_cons4_flatten abiClean_ds24 abiClean_ds25 abiClean_ds26 abiClean_ds27 ?_
  refine abiClean_cons4_flatten abiClean_ds28 abiClean_ds29 abiClean_ds30 abiClean_ds31 ?_
  refine abiClean_cons4_flatten abiClean_ds32 abiClean_ds33 abiClean_ds34 abiClean_ds35 ?_
  refine abiClean_cons4_flatten abiClean_ds36 abiClean_ds37 abiClean_ds38 abiClean_ds39 ?_
  refine abiClean_cons4_flatten abiClean_ds40 abiClean_ds41 abiClean_ds42 abiClean_ds43 ?_
  refine abiClean_cons4_flatten abiClean_ds44 abiClean_ds45 abiClean_ds46 abiClean_ds47 ?_
  refine abiClean_cons4_flatten abiClean_ds48 abiClean_ds49 abiClean_ds50 abiClean_ds51 ?_
  refine abiClean_cons4_flatten abiClean_ds52 abiClean_ds53 abiClean_ds54 abiClean_ds55 ?_
  refine abiClean_cons4_flatten abiClean_ds56 abiClean_ds57 abiClean_ds58 abiClean_ds59 ?_
  refine abiClean_cons4_flatten abiClean_ds60 abiClean_ds61 abiClean_ds62 abiClean_ds63 ?_
  refine abiClean_cons4_flatten abiClean_ds64 abiClean_ds65 abiClean_ds66 abiClean_ds67 ?_
  refine abiClean_cons4_flatten abiClean_ds68 abiClean_ds69 abiClean_ds70 abiClean_ds71 ?_
  refine abiClean_cons4_flatten abiClean_ds72 abiClean_ds73 abiClean_ds74 abiClean_ds75 ?_
  refine abiClean_cons4_flatten abiClean_ds76 abiClean_ds77 abiClean_ds78 abiClean_ds79 ?_
  refine abiClean_cons4_flatten abiClean_ds80 abiClean_ds81 abiClean_ds82 abiClean_ds83 ?_
  refine abiClean_cons4_flatten abiClean_ds84 abiClean_ds85 abiClean_ds86 abiClean_ds87 ?_
  refine abiClean_cons4_flatten abiClean_ds88 abiClean_ds89 abiClean_ds90 abiClean_ds91 ?_
  refine abiClean_cons4_flatten abiClean_ds92 abiClean_ds93 abiClean_ds94 abiClean_ds95 ?_
  refine abiClean_cons4_flatten abiClean_ds96 abiClean_ds97 abiClean_ds98 abiClean_ds99 ?_
  refine abiClean_cons4_flatten abiClean_ds100 abiClean_ds101 abiClean_ds102 abiClean_ds103 ?_
  refine abiClean_cons4_flatten abiClean_ds104 abiClean_ds105 abiClean_ds106 abiClean_ds107 ?_
  refine abiClean_cons4_flatten abiClean_ds108 abiClean_ds109 abiClean_ds110 abiClean_ds111 ?_
  refine abiClean_cons4_flatten abiClean_ds112 abiClean_ds113 abiClean_ds114 abiClean_ds115 ?_
  refine abiClean_cons4_flatten abiClean_ds116 abiClean_ds117 abiClean_ds118 abiClean_ds119 ?_
  refine abiClean_cons4_flatten abiClean_ds120 abiClean_ds121 abiClean_ds122 abiClean_ds123 ?_
  refine abiClean_cons4_flatten abiClean_ds124 abiClean_ds125 abiClean_ds126 abiClean_ds127 ?_
  refine abiClean_cons4_flatten abiClean_ds128 abiClean_ds129 abiClean_ds130 abiClean_ds131 ?_
  refine abiClean_cons4_flatten abiClean_ds132 abiClean_ds133 abiClean_ds134 abiClean_ds135 ?_
  refine abiClean_cons4_flatten abiClean_ds136 abiClean_ds137 abiClean_ds138 abiClean_ds139 ?_
  refine abiClean_cons4_flatten abiClean_ds140 abiClean_ds141 abiClean_ds142 abiClean_ds143 ?_
  refine abiClean_cons4_flatten abiClean_ds144 abiClean_ds145 abiClean_ds146 abiClean_ds147 ?_
  refine abiClean_cons_flatten abiClean_ds148 ?_
  refine abiClean_cons_flatten abiClean_ds149 ?_
  refine abiClean_cons_flatten abiClean_ds150 ?_
  exact abiClean_nil

public theorem shippedArisca_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + shippedAriscaImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (shippedAriscaImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg shippedAriscaX64Code = true
  rw [shippedAriscaCode_eq_flatten]
  refine noBareRel_cons4_flatten noBareRel_ds0 noBareRel_ds1 noBareRel_ds2 noBareRel_ds3 ?_
  refine noBareRel_cons4_flatten noBareRel_ds4 noBareRel_ds5 noBareRel_ds6 noBareRel_ds7 ?_
  refine noBareRel_cons4_flatten noBareRel_ds8 noBareRel_ds9 noBareRel_ds10 noBareRel_ds11 ?_
  refine noBareRel_cons4_flatten noBareRel_ds12 noBareRel_ds13 noBareRel_ds14 noBareRel_ds15 ?_
  refine noBareRel_cons4_flatten noBareRel_ds16 noBareRel_ds17 noBareRel_ds18 noBareRel_ds19 ?_
  refine noBareRel_cons4_flatten noBareRel_ds20 noBareRel_ds21 noBareRel_ds22 noBareRel_ds23 ?_
  refine noBareRel_cons4_flatten noBareRel_ds24 noBareRel_ds25 noBareRel_ds26 noBareRel_ds27 ?_
  refine noBareRel_cons4_flatten noBareRel_ds28 noBareRel_ds29 noBareRel_ds30 noBareRel_ds31 ?_
  refine noBareRel_cons4_flatten noBareRel_ds32 noBareRel_ds33 noBareRel_ds34 noBareRel_ds35 ?_
  refine noBareRel_cons4_flatten noBareRel_ds36 noBareRel_ds37 noBareRel_ds38 noBareRel_ds39 ?_
  refine noBareRel_cons4_flatten noBareRel_ds40 noBareRel_ds41 noBareRel_ds42 noBareRel_ds43 ?_
  refine noBareRel_cons4_flatten noBareRel_ds44 noBareRel_ds45 noBareRel_ds46 noBareRel_ds47 ?_
  refine noBareRel_cons4_flatten noBareRel_ds48 noBareRel_ds49 noBareRel_ds50 noBareRel_ds51 ?_
  refine noBareRel_cons4_flatten noBareRel_ds52 noBareRel_ds53 noBareRel_ds54 noBareRel_ds55 ?_
  refine noBareRel_cons4_flatten noBareRel_ds56 noBareRel_ds57 noBareRel_ds58 noBareRel_ds59 ?_
  refine noBareRel_cons4_flatten noBareRel_ds60 noBareRel_ds61 noBareRel_ds62 noBareRel_ds63 ?_
  refine noBareRel_cons4_flatten noBareRel_ds64 noBareRel_ds65 noBareRel_ds66 noBareRel_ds67 ?_
  refine noBareRel_cons4_flatten noBareRel_ds68 noBareRel_ds69 noBareRel_ds70 noBareRel_ds71 ?_
  refine noBareRel_cons4_flatten noBareRel_ds72 noBareRel_ds73 noBareRel_ds74 noBareRel_ds75 ?_
  refine noBareRel_cons4_flatten noBareRel_ds76 noBareRel_ds77 noBareRel_ds78 noBareRel_ds79 ?_
  refine noBareRel_cons4_flatten noBareRel_ds80 noBareRel_ds81 noBareRel_ds82 noBareRel_ds83 ?_
  refine noBareRel_cons4_flatten noBareRel_ds84 noBareRel_ds85 noBareRel_ds86 noBareRel_ds87 ?_
  refine noBareRel_cons4_flatten noBareRel_ds88 noBareRel_ds89 noBareRel_ds90 noBareRel_ds91 ?_
  refine noBareRel_cons4_flatten noBareRel_ds92 noBareRel_ds93 noBareRel_ds94 noBareRel_ds95 ?_
  refine noBareRel_cons4_flatten noBareRel_ds96 noBareRel_ds97 noBareRel_ds98 noBareRel_ds99 ?_
  refine noBareRel_cons4_flatten noBareRel_ds100 noBareRel_ds101 noBareRel_ds102 noBareRel_ds103 ?_
  refine noBareRel_cons4_flatten noBareRel_ds104 noBareRel_ds105 noBareRel_ds106 noBareRel_ds107 ?_
  refine noBareRel_cons4_flatten noBareRel_ds108 noBareRel_ds109 noBareRel_ds110 noBareRel_ds111 ?_
  refine noBareRel_cons4_flatten noBareRel_ds112 noBareRel_ds113 noBareRel_ds114 noBareRel_ds115 ?_
  refine noBareRel_cons4_flatten noBareRel_ds116 noBareRel_ds117 noBareRel_ds118 noBareRel_ds119 ?_
  refine noBareRel_cons4_flatten noBareRel_ds120 noBareRel_ds121 noBareRel_ds122 noBareRel_ds123 ?_
  refine noBareRel_cons4_flatten noBareRel_ds124 noBareRel_ds125 noBareRel_ds126 noBareRel_ds127 ?_
  refine noBareRel_cons4_flatten noBareRel_ds128 noBareRel_ds129 noBareRel_ds130 noBareRel_ds131 ?_
  refine noBareRel_cons4_flatten noBareRel_ds132 noBareRel_ds133 noBareRel_ds134 noBareRel_ds135 ?_
  refine noBareRel_cons4_flatten noBareRel_ds136 noBareRel_ds137 noBareRel_ds138 noBareRel_ds139 ?_
  refine noBareRel_cons4_flatten noBareRel_ds140 noBareRel_ds141 noBareRel_ds142 noBareRel_ds143 ?_
  refine noBareRel_cons4_flatten noBareRel_ds144 noBareRel_ds145 noBareRel_ds146 noBareRel_ds147 ?_
  refine noBareRel_cons_flatten noBareRel_ds148 ?_
  refine noBareRel_cons_flatten noBareRel_ds149 ?_
  refine noBareRel_cons_flatten noBareRel_ds150 ?_
  exact rfl

public theorem shippedAriscaImg_ok : ImageOk shippedAriscaImg ["bv_solve_bytes_arisca_native"] :=
  ImageOk.of_checkValidNat shippedAriscaImg.valid

/-- Host-pinned x86-64 realization of `shippedAriscaWasmUnit` (`0` build hypotheses). -/
@[expose] public noncomputable def shippedAriscaRealX64_pinned :
    Realization (pinnedSem shippedAriscaImg.hostOf) shippedAriscaWasmUnit where
  image := shippedAriscaImg
  exports := ["bv_solve_bytes_arisca_native"]
  lift := fun {fn} {abi} {dom} {post} hfn hcall => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
    subst hfn
    exact spec_of_nativeFnSpec shippedAriscaImg_ok
      (Nat.le_trans baNativeHost_bound_le (by decide))
      List.mem_cons_self hcall fun base hfit => by
        obtain ⟨hinf, hload⟩ := shippedAriscaImg.loaded base hfit
        exact ⟨hload, shippedAriscaX64_unit_fnSpec (shippedAriscaImg.hostOf base)
          hinf (fun i j l hi hj => hload.labels_unique i j l hi hj) abi.args.toList⟩

/-- Closed host-free x86-64 realization of `shippedAriscaWasmUnit` (`0` build hypotheses,
`abiClean`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def shippedAriscaRealX64 :
    Realization byteSem shippedAriscaWasmUnit :=
  let _ := shippedArisca_abiClean
  realize_byteSem shippedAriscaRealX64_pinned shippedAriscaImg_ok.size_lt
    shippedArisca_noBareRelLabel

/-- Host-pinned x86-64 `CodeImage.Spec` for `bv_solve_bytes_arisca_native`. -/
public theorem shippedAriscaX64_pinned_spec
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    shippedAriscaImg.Spec (pinnedSem shippedAriscaImg.hostOf)
      (ariscaWasmDom wmemCap workCap) "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi wmemCap workCap) ariscaWasmPost :=
  shippedAriscaRealX64_pinned.lift List.mem_cons_self
    (shippedAriscaWasm_callSpec wmemCap workCap)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for
`bv_solve_bytes_arisca_native`. -/
public theorem shippedAriscaX64_spec
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000) :
    shippedAriscaImg.Spec byteSem (ariscaWasmDom wmemCap workCap)
      "bv_solve_bytes_arisca_native" (ariscaWasmAbi wmemCap workCap) ariscaWasmPost :=
  shippedAriscaRealX64.lift List.mem_cons_self
    (shippedAriscaWasm_callSpec wmemCap workCap)

/-- Consistency: no contract of `bv_solve_bytes_arisca_native` is vacuous on admitted
inputs. -/
public theorem shippedAriscaX64_consistent
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000)
    {ins : NativeInputs} (hdom : ariscaWasmDom wmemCap workCap ins = true) :
    ¬ QbeCallSpec shippedAriscaWasmUnit "bv_solve_bytes_arisca_native"
        (ariscaWasmAbi wmemCap workCap) (ariscaWasmDom wmemCap workCap)
        (fun _ _ => False) :=
  shippedAriscaRealX64.consistent (P := shippedAriscaWasmProc wmemCap workCap)
    List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying
`ariscaWasmPost`. -/
public theorem shippedAriscaX64_exists_returns
    (wmemCap : Nat := 0x4000000) (workCap : Nat := 0x1000000)
    {ins : NativeInputs} (hdom : ariscaWasmDom wmemCap workCap ins = true) :
    ∃ obs, shippedAriscaImg.Returns byteSem "bv_solve_bytes_arisca_native"
        (ariscaWasmAbi wmemCap workCap) ins obs ∧
      (shippedAriscaWasmProc wmemCap workCap).Returns ins obs ∧
      ariscaWasmPost ins obs :=
  shippedAriscaRealX64.exists_returns (P := shippedAriscaWasmProc wmemCap workCap)
    List.mem_cons_self hdom

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
