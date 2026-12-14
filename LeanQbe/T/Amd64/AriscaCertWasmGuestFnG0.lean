/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS00
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS01
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS02
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS00

/-! # Coalesced Amd64 Wasm Guest `fn_cert!` Shard `FnG0` (`13` Fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestFnG0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS00
open scoped LeanQbe.T

local macro "guest_fn!" id:ident fn:ident h:ident e:ident : command =>
  `(set_option maxRecDepth 2048 in
    fn_cert! $id x64Target x64Layout x64LegalTarget x64LabelClean $fn
      (hints := $h) (ext := $e) (maxBound := 30720) (pruneExt := true) (staged := true))

public section

guest_fn! cert000 GuestFlatS00.flat.f0 hint___init_data ext___init_data
guest_fn! cert004 GuestFlatS00.flat.f4 hint_wasm_fn_290 ext_wasm_fn_290
guest_fn! cert017 GuestFlatS01.flat.f5 hint_wasm_fn_3 ext_wasm_fn_3
guest_fn! cert019 GuestFlatS01.flat.f7 hint_wasm_fn_4 ext_wasm_fn_4
guest_fn! cert020 GuestFlatS01.flat.f8 hint_wasm_fn_6 ext_wasm_fn_6
guest_fn! cert023 GuestFlatS01.flat.f11 hint_wasm_fn_22 ext_wasm_fn_22
guest_fn! cert025 GuestFlatS02.flat.f1 hint_wasm_fn_21 ext_wasm_fn_21
guest_fn! cert027 GuestFlatS02.flat.f3 hint_wasm_fn_9 ext_wasm_fn_9
guest_fn! cert029 GuestFlatS02.flat.f5 hint_wasm_fn_8 ext_wasm_fn_8
guest_fn! cert030 GuestFlatS02.flat.f6 hint_wasm_fn_14 ext_wasm_fn_14
guest_fn! cert031 GuestFlatS02.flat.f7 hint_wasm_fn_16 ext_wasm_fn_16
guest_fn! cert033 GuestFlatS02.flat.f9 hint_wasm_fn_61 ext_wasm_fn_61
guest_fn! cert034 GuestFlatS02.flat.f10 hint_wasm_fn_64 ext_wasm_fn_64

end

end LeanQbe.T.Amd64.AriscaCertWasmGuestFnG0
