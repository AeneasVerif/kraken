/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS18
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS19
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS20
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS21
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS04

/-! # Coalesced Arm64 Wasm Guest `fn_cert!` Shard `FnG6` (`27` Fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestFnG6

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestS04
open scoped LeanQbe.T

local macro "guest_fn!" id:ident fn:ident h:ident e:ident : command =>
  `(set_option maxRecDepth 2048 in
    fn_cert! $id armTarget armLayout armLegalTarget armLabelClean $fn
      (hints := $h) (ext := $e) (maxBound := 30720) (pruneExt := true) (staged := true))

public section

guest_fn! cert216 GuestFlatS18.flat.f0 hint_wasm_fn_253 ext_wasm_fn_253
guest_fn! cert217 GuestFlatS18.flat.f1 hint_wasm_fn_225 ext_wasm_fn_225
guest_fn! cert218 GuestFlatS18.flat.f2 hint_wasm_fn_257 ext_wasm_fn_257
guest_fn! cert219 GuestFlatS18.flat.f3 hint_wasm_fn_256 ext_wasm_fn_256
guest_fn! cert222 GuestFlatS18.flat.f6 hint_wasm_fn_252 ext_wasm_fn_252
guest_fn! cert224 GuestFlatS18.flat.f8 hint_wasm_fn_221 ext_wasm_fn_221
guest_fn! cert227 GuestFlatS18.flat.f11 hint_wasm_fn_275 ext_wasm_fn_275
guest_fn! cert228 GuestFlatS19.flat.f0 hint_wasm_fn_274 ext_wasm_fn_274
guest_fn! cert230 GuestFlatS19.flat.f2 hint_wasm_fn_271 ext_wasm_fn_271
guest_fn! cert231 GuestFlatS19.flat.f3 hint_wasm_fn_272 ext_wasm_fn_272
guest_fn! cert237 GuestFlatS19.flat.f9 hint_wasm_fn_266 ext_wasm_fn_266
guest_fn! cert238 GuestFlatS19.flat.f10 hint_wasm_fn_267 ext_wasm_fn_267
guest_fn! cert239 GuestFlatS19.flat.f11 hint_wasm_fn_264 ext_wasm_fn_264
guest_fn! cert240 GuestFlatS20.flat.f0 hint_wasm_fn_260 ext_wasm_fn_260
guest_fn! cert242 GuestFlatS20.flat.f2 hint_wasm_fn_189 ext_wasm_fn_189
guest_fn! cert244 GuestFlatS20.flat.f4 hint_wasm_fn_196 ext_wasm_fn_196
guest_fn! cert248 GuestFlatS20.flat.f8 hint_wasm_fn_181 ext_wasm_fn_181
guest_fn! cert250 GuestFlatS20.flat.f10 hint_wasm_fn_214 ext_wasm_fn_214
guest_fn! cert251 GuestFlatS20.flat.f11 hint_wasm_fn_213 ext_wasm_fn_213
guest_fn! cert252 GuestFlatS21.flat.f0 hint_wasm_fn_207 ext_wasm_fn_207
guest_fn! cert253 GuestFlatS21.flat.f1 hint_wasm_fn_203 ext_wasm_fn_203
guest_fn! cert255 GuestFlatS21.flat.f3 hint_wasm_fn_210 ext_wasm_fn_210
guest_fn! cert256 GuestFlatS21.flat.f4 hint_wasm_fn_209 ext_wasm_fn_209
guest_fn! cert258 GuestFlatS21.flat.f6 hint_wasm_fn_206 ext_wasm_fn_206
guest_fn! cert260 GuestFlatS21.flat.f8 hint_wasm_fn_205 ext_wasm_fn_205
guest_fn! cert261 GuestFlatS21.flat.f9 hint_wasm_fn_201 ext_wasm_fn_201
guest_fn! cert262 GuestFlatS21.flat.f10 hint_wasm_fn_200 ext_wasm_fn_200

end

end LeanQbe.T.Arm64.AriscaCertWasmGuestFnG6
