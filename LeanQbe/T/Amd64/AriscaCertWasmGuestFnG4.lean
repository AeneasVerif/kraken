/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS12
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS13
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS14
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS02
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS03

/-! # Coalesced Amd64 Wasm Guest `fn_cert!` Shard `FnG4` (`14` Fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestFnG4

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS02
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS03
open scoped LeanQbe.T

local macro "guest_fn!" id:ident fn:ident h:ident e:ident : command =>
  `(set_option maxRecDepth 2048 in
    fn_cert! $id x64Target x64Layout x64LegalTarget x64LabelClean $fn
      (hints := $h) (ext := $e) (maxBound := 30720) (pruneExt := true) (staged := true))

public section

guest_fn! cert146 GuestFlatS12.flat.f2 hint_wasm_fn_149 ext_wasm_fn_149
guest_fn! cert149 GuestFlatS12.flat.f5 hint_wasm_fn_158 ext_wasm_fn_158
guest_fn! cert150 GuestFlatS12.flat.f6 hint_wasm_fn_157 ext_wasm_fn_157
guest_fn! cert151 GuestFlatS12.flat.f7 hint_wasm_fn_154 ext_wasm_fn_154
guest_fn! cert152 GuestFlatS12.flat.f8 hint_wasm_fn_152 ext_wasm_fn_152
guest_fn! cert153 GuestFlatS12.flat.f9 hint_wasm_fn_153 ext_wasm_fn_153
guest_fn! cert154 GuestFlatS12.flat.f10 hint_wasm_fn_151 ext_wasm_fn_151
guest_fn! cert157 GuestFlatS13.flat.f1 hint_wasm_fn_134 ext_wasm_fn_134
guest_fn! cert160 GuestFlatS13.flat.f4 hint_wasm_fn_130 ext_wasm_fn_130
guest_fn! cert163 GuestFlatS13.flat.f7 hint_wasm_fn_138 ext_wasm_fn_138
guest_fn! cert164 GuestFlatS13.flat.f8 hint_wasm_fn_139 ext_wasm_fn_139
guest_fn! cert167 GuestFlatS13.flat.f11 hint_wasm_fn_142 ext_wasm_fn_142
guest_fn! cert171 GuestFlatS14.flat.f3 hint_wasm_fn_145 ext_wasm_fn_145
guest_fn! cert172 GuestFlatS14.flat.f4 hint_wasm_fn_146 ext_wasm_fn_146

end

end LeanQbe.T.Amd64.AriscaCertWasmGuestFnG4
