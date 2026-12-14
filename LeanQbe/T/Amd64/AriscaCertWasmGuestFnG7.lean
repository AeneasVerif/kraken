/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS22
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS23
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS24
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS05

/-! # Coalesced Amd64 Wasm Guest `fn_cert!` Shard `FnG7` (`19` Fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestFnG7

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS05
open scoped LeanQbe.T

local macro "guest_fn!" id:ident fn:ident h:ident e:ident : command =>
  `(set_option maxRecDepth 2048 in
    fn_cert! $id x64Target x64Layout x64LegalTarget x64LabelClean $fn
      (hints := $h) (ext := $e) (maxBound := 30720) (pruneExt := true) (staged := true))

public section

guest_fn! cert264 GuestFlatS22.flat.f0 hint_wasm_fn_191 ext_wasm_fn_191
guest_fn! cert265 GuestFlatS22.flat.f1 hint_wasm_fn_199 ext_wasm_fn_199
guest_fn! cert267 GuestFlatS22.flat.f3 hint_wasm_fn_190 ext_wasm_fn_190
guest_fn! cert269 GuestFlatS22.flat.f5 hint_wasm_fn_173 ext_wasm_fn_173
guest_fn! cert272 GuestFlatS22.flat.f8 hint_wasm_fn_175 ext_wasm_fn_175
guest_fn! cert277 GuestFlatS23.flat.f1 hint_wasm_fn_170 ext_wasm_fn_170
guest_fn! cert278 GuestFlatS23.flat.f2 hint_wasm_fn_180 ext_wasm_fn_180
guest_fn! cert280 GuestFlatS23.flat.f4 hint_wasm_fn_184 ext_wasm_fn_184
guest_fn! cert282 GuestFlatS23.flat.f6 hint_wasm_fn_179 ext_wasm_fn_179
guest_fn! cert283 GuestFlatS23.flat.f7 hint_wasm_fn_178 ext_wasm_fn_178
guest_fn! cert285 GuestFlatS23.flat.f9 hint_wasm_fn_163 ext_wasm_fn_163
guest_fn! cert288 GuestFlatS24.flat.f0 hint_wasm_fn_169 ext_wasm_fn_169
guest_fn! cert290 GuestFlatS24.flat.f2 hint_wasm_fn_161 ext_wasm_fn_161
guest_fn! cert298 GuestFlatS24.flat.f10 hint_wasm_fn_286 ext_wasm_fn_286
guest_fn! cert299 GuestFlatS24.flat.f11 hint_wasm_fn_287 ext_wasm_fn_287
guest_fn! cert300 GuestFlatS25.flat.f0 hint_wasm_fn_284 ext_wasm_fn_284
guest_fn! cert301 GuestFlatS25.flat.f1 hint_wasm_fn_283 ext_wasm_fn_283
guest_fn! cert302 GuestFlatS25.flat.f2 hint_wasm_fn_281 ext_wasm_fn_281
guest_fn! cert309 GuestFlatS25.flat.f9 hint_arisca_wasm_solve_aig ext_arisca_wasm_solve_aig

end

end LeanQbe.T.Amd64.AriscaCertWasmGuestFnG7
