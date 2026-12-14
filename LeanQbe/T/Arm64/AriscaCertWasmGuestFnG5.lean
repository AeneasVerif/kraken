/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS15
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS16
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS17
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS03

/-! # Coalesced Arm64 Wasm Guest `fn_cert!` Shard `FnG5` (`14` Fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestFnG5

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS03
open scoped LeanQbe.T

local macro "guest_fn!" id:ident fn:ident h:ident e:ident : command =>
  `(set_option maxRecDepth 2048 in
    fn_cert! $id armTarget armLayout armLegalTarget armLabelClean $fn
      (hints := $h) (ext := $e) (maxBound := 30720) (pruneExt := true) (staged := true))

public section

guest_fn! cert180 GuestFlatS15.flat.f0 hint_wasm_fn_218 ext_wasm_fn_218
guest_fn! cert185 GuestFlatS15.flat.f5 hint_wasm_fn_244 ext_wasm_fn_244
guest_fn! cert186 GuestFlatS15.flat.f6 hint_wasm_fn_248 ext_wasm_fn_248
guest_fn! cert189 GuestFlatS15.flat.f9 hint_wasm_fn_233 ext_wasm_fn_233
guest_fn! cert190 GuestFlatS15.flat.f10 hint_wasm_fn_230 ext_wasm_fn_230
guest_fn! cert191 GuestFlatS15.flat.f11 hint_wasm_fn_251 ext_wasm_fn_251
guest_fn! cert197 GuestFlatS16.flat.f5 hint_wasm_fn_245 ext_wasm_fn_245
guest_fn! cert200 GuestFlatS16.flat.f8 hint_wasm_fn_239 ext_wasm_fn_239
guest_fn! cert205 GuestFlatS17.flat.f1 hint_wasm_fn_234 ext_wasm_fn_234
guest_fn! cert209 GuestFlatS17.flat.f5 hint_wasm_fn_228 ext_wasm_fn_228
guest_fn! cert211 GuestFlatS17.flat.f7 hint_wasm_fn_220 ext_wasm_fn_220
guest_fn! cert212 GuestFlatS17.flat.f8 hint_wasm_fn_226 ext_wasm_fn_226
guest_fn! cert214 GuestFlatS17.flat.f10 hint_wasm_fn_255 ext_wasm_fn_255
guest_fn! cert215 GuestFlatS17.flat.f11 hint_wasm_fn_254 ext_wasm_fn_254

end

end LeanQbe.T.Arm64.AriscaCertWasmGuestFnG5
