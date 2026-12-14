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

/-! # Sharded Guest `InterpRealization` Slice G7 (`37` Fns, `4` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG7

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

@[expose] public def idxs0 : List Nat :=
  [304, 166, 165, 178, 171, 181, 184, 185, 183, 180, 179, 172]

@[expose] public def slice0 : List Fn :=
  [ lowerFn guestWm GuestWmS44.wf_304
  , lowerFn guestWm GuestWmS24.wf_166
  , lowerFn guestWm GuestWmS24.wf_165
  , lowerFn guestWm GuestWmS26.wf_178
  , lowerFn guestWm GuestWmS25.wf_171
  , lowerFn guestWm GuestWmS26.wf_181
  , lowerFn guestWm GuestWmS27.wf_184
  , lowerFn guestWm GuestWmS27.wf_185
  , lowerFn guestWm GuestWmS27.wf_183
  , lowerFn guestWm GuestWmS26.wf_180
  , lowerFn guestWm GuestWmS26.wf_179
  , lowerFn guestWm GuestWmS25.wf_172 ]

arisca_guest_chunk chunk0 :=
  304, 166, 165, 178, 171, 181, 184, 185, 183, 180, 179, 172

public theorem chunk0_eq : encodeFnSliceChunk slice0 = chunk0 := by t_kernel_rfl

public theorem fns0_eq :
    (idxs0.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice0 := by
  dsimp only [idxs0, slice0]
  apply fm_map_cons (x := GuestWmS44.wf_304); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_166); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_165); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS26.wf_178); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS25.wf_171); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS26.wf_181); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_184); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_185); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_183); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS26.wf_180); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS26.wf_179); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS25.wf_172); · t_kernel_rfl
  rfl

@[expose] public def idxs1 : List Nat :=
  [164, 177, 169, 170, 163]

@[expose] public def slice1 : List Fn :=
  [ lowerFn guestWm GuestWmS24.wf_164
  , lowerFn guestWm GuestWmS26.wf_177
  , lowerFn guestWm GuestWmS24.wf_169
  , lowerFn guestWm GuestWmS24.wf_170
  , lowerFn guestWm GuestWmS23.wf_163 ]

arisca_guest_chunk chunk1 :=
  164, 177, 169, 170, 163

public theorem chunk1_eq : encodeFnSliceChunk slice1 = chunk1 := by t_kernel_rfl

public theorem fns1_eq :
    (idxs1.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice1 := by
  dsimp only [idxs1, slice1]
  apply fm_map_cons (x := GuestWmS24.wf_164); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS26.wf_177); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_169); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_170); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_163); · t_kernel_rfl
  rfl

@[expose] public def idxs2 : List Nat :=
  [162, 161, 216, 280, 281, 279, 278, 283, 287]

@[expose] public def slice2 : List Fn :=
  [ lowerFn guestWm GuestWmS23.wf_162
  , lowerFn guestWm GuestWmS23.wf_161
  , lowerFn guestWm GuestWmS32.wf_216
  , lowerFn guestWm GuestWmS41.wf_280
  , lowerFn guestWm GuestWmS41.wf_281
  , lowerFn guestWm GuestWmS41.wf_279
  , lowerFn guestWm GuestWmS41.wf_278
  , lowerFn guestWm GuestWmS41.wf_283
  , lowerFn guestWm GuestWmS42.wf_287 ]

arisca_guest_chunk chunk2 :=
  162, 161, 216, 280, 281, 279, 278, 283, 287

public theorem chunk2_eq : encodeFnSliceChunk slice2 = chunk2 := by t_kernel_rfl

public theorem fns2_eq :
    (idxs2.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice2 := by
  dsimp only [idxs2, slice2]
  apply fm_map_cons (x := GuestWmS23.wf_162); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_161); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_216); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS41.wf_280); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS41.wf_281); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS41.wf_279); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS41.wf_278); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS41.wf_283); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS42.wf_287); · t_kernel_rfl
  rfl

@[expose] public def idxs3 : List Nat :=
  [288, 285, 284, 282, 286, 296, 305, 307, 308, 309, 306]

@[expose] public def slice3 : List Fn :=
  [ lowerFn guestWm GuestWmS42.wf_288
  , lowerFn guestWm GuestWmS41.wf_285
  , lowerFn guestWm GuestWmS41.wf_284
  , lowerFn guestWm GuestWmS41.wf_282
  , lowerFn guestWm GuestWmS42.wf_286
  , lowerFn guestWm GuestWmS43.wf_296
  , lowerFn guestWm GuestWmS44.wf_305
  , lowerFn guestWm GuestWmS44.wf_307
  , lowerFn guestWm GuestWmS44.wf_308
  , lowerFn guestWm GuestWmS44.wf_309
  , lowerFn guestWm GuestWmS44.wf_306 ]

arisca_guest_chunk chunk3 :=
  288, 285, 284, 282, 286, 296, 305, 307, 308, 309, 306

public theorem chunk3_eq : encodeFnSliceChunk slice3 = chunk3 := by t_kernel_rfl

public theorem fns3_eq :
    (idxs3.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice3 := by
  dsimp only [idxs3, slice3]
  apply fm_map_cons (x := GuestWmS42.wf_288); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS41.wf_285); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS41.wf_284); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS41.wf_282); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS42.wf_286); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_296); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS44.wf_305); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS44.wf_307); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS44.wf_308); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS44.wf_309); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS44.wf_306); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG7
