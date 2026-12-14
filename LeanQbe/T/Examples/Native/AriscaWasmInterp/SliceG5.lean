/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.AriscaWasmInterp.Base
import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab
meta import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

/-! # Sharded Guest `InterpRealization` Slice G5 (`45` Fns, `4` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG5

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

@[expose] public def idxs0 : List Nat :=
  [248, 246, 243, 239, 240, 236, 242, 238]

@[expose] public def slice0 : List Fn :=
  [ lowerFn guestWm GuestWmS36.wf_248
  , lowerFn guestWm GuestWmS35.wf_246
  , lowerFn guestWm GuestWmS35.wf_243
  , lowerFn guestWm GuestWmS35.wf_239
  , lowerFn guestWm GuestWmS35.wf_240
  , lowerFn guestWm GuestWmS34.wf_236
  , lowerFn guestWm GuestWmS35.wf_242
  , lowerFn guestWm GuestWmS34.wf_238 ]

arisca_guest_chunk chunk0 :=
  248, 246, 243, 239, 240, 236, 242, 238

public theorem chunk0_eq : encodeFnSliceChunk slice0 = chunk0 := by t_kernel_rfl

public theorem fns0_eq :
    (idxs0.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice0 := by
  dsimp only [idxs0, slice0]
  apply fm_map_cons (x := GuestWmS36.wf_248); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_246); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_243); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_239); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_240); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_236); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_242); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_238); · t_kernel_rfl
  rfl

@[expose] public def idxs1 : List Nat :=
  [237, 235, 233, 230, 232, 229, 223, 221, 227, 259, 256, 255, 254]

@[expose] public def slice1 : List Fn :=
  [ lowerFn guestWm GuestWmS34.wf_237
  , lowerFn guestWm GuestWmS34.wf_235
  , lowerFn guestWm GuestWmS34.wf_233
  , lowerFn guestWm GuestWmS33.wf_230
  , lowerFn guestWm GuestWmS34.wf_232
  , lowerFn guestWm GuestWmS33.wf_229
  , lowerFn guestWm GuestWmS33.wf_223
  , lowerFn guestWm GuestWmS32.wf_221
  , lowerFn guestWm GuestWmS33.wf_227
  , lowerFn guestWm GuestWmS38.wf_259
  , lowerFn guestWm GuestWmS37.wf_256
  , lowerFn guestWm GuestWmS37.wf_255
  , lowerFn guestWm GuestWmS37.wf_254 ]

arisca_guest_chunk chunk1 :=
  237, 235, 233, 230, 232, 229, 223, 221, 227, 259, 256, 255, 254

public theorem chunk1_eq : encodeFnSliceChunk slice1 = chunk1 := by t_kernel_rfl

public theorem fns1_eq :
    (idxs1.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice1 := by
  dsimp only [idxs1, slice1]
  apply fm_map_cons (x := GuestWmS34.wf_237); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_235); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_233); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_230); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_232); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_229); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_223); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_221); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_227); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_259); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS37.wf_256); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS37.wf_255); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS37.wf_254); · t_kernel_rfl
  rfl

@[expose] public def idxs2 : List Nat :=
  [226, 258, 257, 198, 203, 253, 225, 222, 217, 213, 276, 275, 274]

@[expose] public def slice2 : List Fn :=
  [ lowerFn guestWm GuestWmS33.wf_226
  , lowerFn guestWm GuestWmS38.wf_258
  , lowerFn guestWm GuestWmS37.wf_257
  , lowerFn guestWm GuestWmS28.wf_198
  , lowerFn guestWm GuestWmS29.wf_203
  , lowerFn guestWm GuestWmS36.wf_253
  , lowerFn guestWm GuestWmS33.wf_225
  , lowerFn guestWm GuestWmS32.wf_222
  , lowerFn guestWm GuestWmS32.wf_217
  , lowerFn guestWm GuestWmS31.wf_213
  , lowerFn guestWm GuestWmS40.wf_276
  , lowerFn guestWm GuestWmS40.wf_275
  , lowerFn guestWm GuestWmS40.wf_274 ]

arisca_guest_chunk chunk2 :=
  226, 258, 257, 198, 203, 253, 225, 222, 217, 213, 276, 275, 274

public theorem chunk2_eq : encodeFnSliceChunk slice2 = chunk2 := by t_kernel_rfl

public theorem fns2_eq :
    (idxs2.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice2 := by
  dsimp only [idxs2, slice2]
  apply fm_map_cons (x := GuestWmS33.wf_226); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_258); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS37.wf_257); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_198); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS29.wf_203); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS36.wf_253); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_225); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_222); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_217); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS31.wf_213); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS40.wf_276); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS40.wf_275); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS40.wf_274); · t_kernel_rfl
  rfl

@[expose] public def idxs3 : List Nat :=
  [272, 273, 271, 270, 266, 262, 269, 267, 268, 265, 261]

@[expose] public def slice3 : List Fn :=
  [ lowerFn guestWm GuestWmS40.wf_272
  , lowerFn guestWm GuestWmS40.wf_273
  , lowerFn guestWm GuestWmS39.wf_271
  , lowerFn guestWm GuestWmS39.wf_270
  , lowerFn guestWm GuestWmS39.wf_266
  , lowerFn guestWm GuestWmS38.wf_262
  , lowerFn guestWm GuestWmS39.wf_269
  , lowerFn guestWm GuestWmS39.wf_267
  , lowerFn guestWm GuestWmS39.wf_268
  , lowerFn guestWm GuestWmS39.wf_265
  , lowerFn guestWm GuestWmS38.wf_261 ]

arisca_guest_chunk chunk3 :=
  272, 273, 271, 270, 266, 262, 269, 267, 268, 265, 261

public theorem chunk3_eq : encodeFnSliceChunk slice3 = chunk3 := by t_kernel_rfl

public theorem fns3_eq :
    (idxs3.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice3 := by
  dsimp only [idxs3, slice3]
  apply fm_map_cons (x := GuestWmS40.wf_272); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS40.wf_273); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_271); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_270); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_266); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_262); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_269); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_267); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_268); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_265); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_261); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG5
