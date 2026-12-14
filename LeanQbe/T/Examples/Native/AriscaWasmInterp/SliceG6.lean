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

/-! # Sharded Guest `InterpRealization` Slice G6 (`32` Fns, `4` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG6

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

@[expose] public def idxs0 : List Nat :=
  [173, 190, 175, 197, 196, 188, 195, 182, 220, 215, 214, 208, 204]

@[expose] public def slice0 : List Fn :=
  [ lowerFn guestWm GuestWmS25.wf_173
  , lowerFn guestWm GuestWmS27.wf_190
  , lowerFn guestWm GuestWmS25.wf_175
  , lowerFn guestWm GuestWmS28.wf_197
  , lowerFn guestWm GuestWmS28.wf_196
  , lowerFn guestWm GuestWmS27.wf_188
  , lowerFn guestWm GuestWmS28.wf_195
  , lowerFn guestWm GuestWmS26.wf_182
  , lowerFn guestWm GuestWmS32.wf_220
  , lowerFn guestWm GuestWmS32.wf_215
  , lowerFn guestWm GuestWmS31.wf_214
  , lowerFn guestWm GuestWmS30.wf_208
  , lowerFn guestWm GuestWmS29.wf_204 ]

arisca_guest_chunk chunk0 :=
  173, 190, 175, 197, 196, 188, 195, 182, 220, 215, 214, 208, 204

public theorem chunk0_eq : encodeFnSliceChunk slice0 = chunk0 := by t_kernel_rfl

public theorem fns0_eq :
    (idxs0.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice0 := by
  dsimp only [idxs0, slice0]
  apply fm_map_cons (x := GuestWmS25.wf_173); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_190); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS25.wf_175); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_197); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_196); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_188); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_195); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS26.wf_182); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_220); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_215); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS31.wf_214); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_208); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS29.wf_204); · t_kernel_rfl
  rfl

@[expose] public def idxs1 : List Nat :=
  [212, 211, 210, 209, 207, 205, 206, 202, 201, 193, 192]

@[expose] public def slice1 : List Fn :=
  [ lowerFn guestWm GuestWmS31.wf_212
  , lowerFn guestWm GuestWmS31.wf_211
  , lowerFn guestWm GuestWmS31.wf_210
  , lowerFn guestWm GuestWmS30.wf_209
  , lowerFn guestWm GuestWmS30.wf_207
  , lowerFn guestWm GuestWmS30.wf_205
  , lowerFn guestWm GuestWmS30.wf_206
  , lowerFn guestWm GuestWmS29.wf_202
  , lowerFn guestWm GuestWmS29.wf_201
  , lowerFn guestWm GuestWmS28.wf_193
  , lowerFn guestWm GuestWmS28.wf_192 ]

arisca_guest_chunk chunk1 :=
  212, 211, 210, 209, 207, 205, 206, 202, 201, 193, 192

public theorem chunk1_eq : encodeFnSliceChunk slice1 = chunk1 := by t_kernel_rfl

public theorem fns1_eq :
    (idxs1.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice1 := by
  dsimp only [idxs1, slice1]
  apply fm_map_cons (x := GuestWmS31.wf_212); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS31.wf_211); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS31.wf_210); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_209); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_207); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_205); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_206); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS29.wf_202); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS29.wf_201); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_193); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_192); · t_kernel_rfl
  rfl

@[expose] public def idxs2 : List Nat :=
  [200, 199, 191, 187]

@[expose] public def slice2 : List Fn :=
  [ lowerFn guestWm GuestWmS29.wf_200
  , lowerFn guestWm GuestWmS29.wf_199
  , lowerFn guestWm GuestWmS28.wf_191
  , lowerFn guestWm GuestWmS27.wf_187 ]

arisca_guest_chunk chunk2 :=
  200, 199, 191, 187

public theorem chunk2_eq : encodeFnSliceChunk slice2 = chunk2 := by t_kernel_rfl

public theorem fns2_eq :
    (idxs2.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice2 := by
  dsimp only [idxs2, slice2]
  apply fm_map_cons (x := GuestWmS29.wf_200); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS29.wf_199); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_191); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_187); · t_kernel_rfl
  rfl

@[expose] public def idxs3 : List Nat :=
  [174, 264, 260, 176]

@[expose] public def slice3 : List Fn :=
  [ lowerFn guestWm GuestWmS25.wf_174
  , lowerFn guestWm GuestWmS39.wf_264
  , lowerFn guestWm GuestWmS38.wf_260
  , lowerFn guestWm GuestWmS25.wf_176 ]

arisca_guest_chunk chunk3 :=
  174, 264, 260, 176

public theorem chunk3_eq : encodeFnSliceChunk slice3 = chunk3 := by t_kernel_rfl

public theorem fns3_eq :
    (idxs3.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice3 := by
  dsimp only [idxs3, slice3]
  apply fm_map_cons (x := GuestWmS25.wf_174); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_264); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_260); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS25.wf_176); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG6
