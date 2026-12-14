/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS09
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS10
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS11
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS01
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS02

/-! # Coalesced Arm64 Wasm Guest `fn_cert!` Shard `FnG3` (`16` Fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestFnG3

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS01
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS02
open scoped LeanQbe.T

local macro "guest_fn!" id:ident fn:ident h:ident e:ident : command =>
  `(set_option maxRecDepth 2048 in
    fn_cert! $id armTarget armLayout armLegalTarget armLabelClean $fn
      (hints := $h) (ext := $e) (maxBound := 30720) (pruneExt := true) (staged := true))

public section

guest_fn! cert110 GuestFlatS09.flat.f2 hint_wasm_fn_86 ext_wasm_fn_86
guest_fn! cert113 GuestFlatS09.flat.f5 hint_wasm_fn_87 ext_wasm_fn_87
guest_fn! cert118 GuestFlatS09.flat.f10 hint_wasm_fn_104 ext_wasm_fn_104
guest_fn! cert120 GuestFlatS10.flat.f0 hint_wasm_fn_106 ext_wasm_fn_106
guest_fn! cert121 GuestFlatS10.flat.f1 hint_wasm_fn_105 ext_wasm_fn_105
guest_fn! cert124 GuestFlatS10.flat.f4 hint_wasm_fn_110 ext_wasm_fn_110
guest_fn! cert127 GuestFlatS10.flat.f7 hint_wasm_fn_111 ext_wasm_fn_111
guest_fn! cert129 GuestFlatS10.flat.f9 hint_wasm_fn_115 ext_wasm_fn_115
guest_fn! cert132 GuestFlatS11.flat.f0 hint_wasm_fn_116 ext_wasm_fn_116
guest_fn! cert133 GuestFlatS11.flat.f1 hint_wasm_fn_119 ext_wasm_fn_119
guest_fn! cert134 GuestFlatS11.flat.f2 hint_wasm_fn_120 ext_wasm_fn_120
guest_fn! cert135 GuestFlatS11.flat.f3 hint_wasm_fn_121 ext_wasm_fn_121
guest_fn! cert137 GuestFlatS11.flat.f5 hint_wasm_fn_122 ext_wasm_fn_122
guest_fn! cert139 GuestFlatS11.flat.f7 hint_wasm_fn_125 ext_wasm_fn_125
guest_fn! cert140 GuestFlatS11.flat.f8 hint_wasm_fn_128 ext_wasm_fn_128
guest_fn! cert143 GuestFlatS11.flat.f11 hint_wasm_fn_129 ext_wasm_fn_129

end

end LeanQbe.T.Arm64.AriscaCertWasmGuestFnG3
