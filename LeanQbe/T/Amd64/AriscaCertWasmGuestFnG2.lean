/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS06
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS07
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS08
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS01

/-! # Coalesced Amd64 Wasm Guest `fn_cert!` Shard `FnG2` (`14` Fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestFnG2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS01
open scoped LeanQbe.T

local macro "guest_fn!" id:ident fn:ident h:ident e:ident : command =>
  `(set_option maxRecDepth 2048 in
    fn_cert! $id x64Target x64Layout x64LegalTarget x64LabelClean $fn
      (hints := $h) (ext := $e) (maxBound := 30720) (pruneExt := true) (staged := true))

public section

guest_fn! cert073 GuestFlatS06.flat.f1 hint_wasm_fn_39 ext_wasm_fn_39
guest_fn! cert074 GuestFlatS06.flat.f2 hint_wasm_fn_38 ext_wasm_fn_38
guest_fn! cert075 GuestFlatS06.flat.f3 hint_wasm_fn_28 ext_wasm_fn_28
guest_fn! cert076 GuestFlatS06.flat.f4 hint_wasm_fn_23 ext_wasm_fn_23
guest_fn! cert077 GuestFlatS06.flat.f5 hint_wasm_fn_19 ext_wasm_fn_19
guest_fn! cert082 GuestFlatS06.flat.f10 hint_wasm_fn_68 ext_wasm_fn_68
guest_fn! cert084 GuestFlatS07.flat.f0 hint_wasm_fn_70 ext_wasm_fn_70
guest_fn! cert085 GuestFlatS07.flat.f1 hint_wasm_fn_74 ext_wasm_fn_74
guest_fn! cert088 GuestFlatS07.flat.f4 hint_wasm_fn_73 ext_wasm_fn_73
guest_fn! cert089 GuestFlatS07.flat.f5 hint_wasm_fn_71 ext_wasm_fn_71
guest_fn! cert092 GuestFlatS07.flat.f8 hint_wasm_fn_76 ext_wasm_fn_76
guest_fn! cert097 GuestFlatS08.flat.f1 hint_wasm_fn_94 ext_wasm_fn_94
guest_fn! cert106 GuestFlatS08.flat.f10 hint_wasm_fn_102 ext_wasm_fn_102
guest_fn! cert107 GuestFlatS08.flat.f11 hint_wasm_fn_85 ext_wasm_fn_85

end

end LeanQbe.T.Amd64.AriscaCertWasmGuestFnG2
