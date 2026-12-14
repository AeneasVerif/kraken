/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS03
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS04
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS05
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS00
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS01

/-! # Coalesced Amd64 Wasm Guest `fn_cert!` Shard `FnG1` (`18` Fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestFnG1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS00
open LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestS01
open scoped LeanQbe.T

local macro "guest_fn!" id:ident fn:ident h:ident e:ident : command =>
  `(set_option maxRecDepth 2048 in
    fn_cert! $id x64Target x64Layout x64LegalTarget x64LabelClean $fn
      (hints := $h) (ext := $e) (maxBound := 30720) (pruneExt := true) (staged := true))

public section

guest_fn! cert036 GuestFlatS03.flat.f0 hint_wasm_fn_62 ext_wasm_fn_62
guest_fn! cert038 GuestFlatS03.flat.f2 hint_wasm_fn_60 ext_wasm_fn_60
guest_fn! cert039 GuestFlatS03.flat.f3 hint_wasm_fn_27 ext_wasm_fn_27
guest_fn! cert043 GuestFlatS03.flat.f7 hint_wasm_fn_37 ext_wasm_fn_37
guest_fn! cert044 GuestFlatS03.flat.f8 hint_wasm_fn_26 ext_wasm_fn_26
guest_fn! cert046 GuestFlatS03.flat.f10 hint_wasm_fn_34 ext_wasm_fn_34
guest_fn! cert047 GuestFlatS03.flat.f11 hint_wasm_fn_35 ext_wasm_fn_35
guest_fn! cert049 GuestFlatS04.flat.f1 hint_wasm_fn_59 ext_wasm_fn_59
guest_fn! cert051 GuestFlatS04.flat.f3 hint_wasm_fn_58 ext_wasm_fn_58
guest_fn! cert053 GuestFlatS04.flat.f5 hint_wasm_fn_48 ext_wasm_fn_48
guest_fn! cert054 GuestFlatS04.flat.f6 hint_wasm_fn_36 ext_wasm_fn_36
guest_fn! cert056 GuestFlatS04.flat.f8 hint_wasm_fn_32 ext_wasm_fn_32
guest_fn! cert058 GuestFlatS04.flat.f10 hint_wasm_fn_54 ext_wasm_fn_54
guest_fn! cert061 GuestFlatS05.flat.f1 hint_wasm_fn_55 ext_wasm_fn_55
guest_fn! cert063 GuestFlatS05.flat.f3 hint_wasm_fn_50 ext_wasm_fn_50
guest_fn! cert065 GuestFlatS05.flat.f5 hint_wasm_fn_31 ext_wasm_fn_31
guest_fn! cert066 GuestFlatS05.flat.f6 hint_wasm_fn_24 ext_wasm_fn_24
guest_fn! cert067 GuestFlatS05.flat.f7 hint_wasm_fn_25 ext_wasm_fn_25

end

end LeanQbe.T.Amd64.AriscaCertWasmGuestFnG1
