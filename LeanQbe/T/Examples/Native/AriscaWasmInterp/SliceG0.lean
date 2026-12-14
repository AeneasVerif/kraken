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

/-! # Sharded Guest `InterpRealization` Slice G0 (`48` Fns, `4` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG0

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

@[expose] public def idxs0 : List Nat :=
  [0, 293, 295, 302, 291, 290, 294, 299, 300, 301, 298, 303, 1, 3]

@[expose] public def slice0 : List Fn :=
  [ lowerFn guestWm GuestWmS00.wf_0
  , lowerFn guestWm GuestWmS42.wf_293
  , lowerFn guestWm GuestWmS43.wf_295
  , lowerFn guestWm GuestWmS44.wf_302
  , lowerFn guestWm GuestWmS42.wf_291
  , lowerFn guestWm GuestWmS42.wf_290
  , lowerFn guestWm GuestWmS43.wf_294
  , lowerFn guestWm GuestWmS43.wf_299
  , lowerFn guestWm GuestWmS43.wf_300
  , lowerFn guestWm GuestWmS43.wf_301
  , lowerFn guestWm GuestWmS43.wf_298
  , lowerFn guestWm GuestWmS44.wf_303
  , lowerFn guestWm GuestWmS00.wf_1
  , lowerFn guestWm GuestWmS00.wf_3 ]

arisca_guest_chunk chunk0 :=
  0, 293, 295, 302, 291, 290, 294, 299, 300, 301, 298, 303, 1, 3

public theorem chunk0_eq : encodeFnSliceChunk slice0 = chunk0 := by t_kernel_rfl

public theorem fns0_eq :
    (idxs0.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice0 := by
  dsimp only [idxs0, slice0]
  apply fm_map_cons (x := GuestWmS00.wf_0); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS42.wf_293); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_295); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS44.wf_302); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS42.wf_291); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS42.wf_290); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_294); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_299); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_300); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_301); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_298); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS44.wf_303); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS00.wf_1); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS00.wf_3); · t_kernel_rfl
  rfl

@[expose] public def idxs1 : List Nat :=
  [2, 289, 292, 4, 6, 5, 7, 8, 13]

@[expose] public def slice1 : List Fn :=
  [ lowerFn guestWm GuestWmS00.wf_2
  , lowerFn guestWm GuestWmS42.wf_289
  , lowerFn guestWm GuestWmS42.wf_292
  , lowerFn guestWm GuestWmS00.wf_4
  , lowerFn guestWm GuestWmS00.wf_6
  , lowerFn guestWm GuestWmS00.wf_5
  , lowerFn guestWm GuestWmS00.wf_7
  , lowerFn guestWm GuestWmS01.wf_8
  , lowerFn guestWm GuestWmS01.wf_13 ]

arisca_guest_chunk chunk1 :=
  2, 289, 292, 4, 6, 5, 7, 8, 13

public theorem chunk1_eq : encodeFnSliceChunk slice1 = chunk1 := by t_kernel_rfl

public theorem fns1_eq :
    (idxs1.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice1 := by
  dsimp only [idxs1, slice1]
  apply fm_map_cons (x := GuestWmS00.wf_2); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS42.wf_289); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS42.wf_292); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS00.wf_4); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS00.wf_6); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS00.wf_5); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS00.wf_7); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_8); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_13); · t_kernel_rfl
  rfl

@[expose] public def idxs2 : List Nat :=
  [23, 14, 22, 12, 10, 11, 9, 15, 17, 19, 62, 65, 66]

@[expose] public def slice2 : List Fn :=
  [ lowerFn guestWm GuestWmS02.wf_23
  , lowerFn guestWm GuestWmS01.wf_14
  , lowerFn guestWm GuestWmS02.wf_22
  , lowerFn guestWm GuestWmS01.wf_12
  , lowerFn guestWm GuestWmS01.wf_10
  , lowerFn guestWm GuestWmS01.wf_11
  , lowerFn guestWm GuestWmS01.wf_9
  , lowerFn guestWm GuestWmS01.wf_15
  , lowerFn guestWm GuestWmS02.wf_17
  , lowerFn guestWm GuestWmS02.wf_19
  , lowerFn guestWm GuestWmS09.wf_62
  , lowerFn guestWm GuestWmS09.wf_65
  , lowerFn guestWm GuestWmS09.wf_66 ]

arisca_guest_chunk chunk2 :=
  23, 14, 22, 12, 10, 11, 9, 15, 17, 19, 62, 65, 66

public theorem chunk2_eq : encodeFnSliceChunk slice2 = chunk2 := by t_kernel_rfl

public theorem fns2_eq :
    (idxs2.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice2 := by
  dsimp only [idxs2, slice2]
  apply fm_map_cons (x := GuestWmS02.wf_23); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_14); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_22); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_12); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_10); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_11); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_9); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_15); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_17); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_19); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_62); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_65); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_66); · t_kernel_rfl
  rfl

@[expose] public def idxs3 : List Nat :=
  [63, 64, 61, 28, 44, 45, 43, 38, 27, 21, 35, 36]

@[expose] public def slice3 : List Fn :=
  [ lowerFn guestWm GuestWmS09.wf_63
  , lowerFn guestWm GuestWmS09.wf_64
  , lowerFn guestWm GuestWmS09.wf_61
  , lowerFn guestWm GuestWmS03.wf_28
  , lowerFn guestWm GuestWmS06.wf_44
  , lowerFn guestWm GuestWmS06.wf_45
  , lowerFn guestWm GuestWmS06.wf_43
  , lowerFn guestWm GuestWmS05.wf_38
  , lowerFn guestWm GuestWmS03.wf_27
  , lowerFn guestWm GuestWmS02.wf_21
  , lowerFn guestWm GuestWmS04.wf_35
  , lowerFn guestWm GuestWmS05.wf_36 ]

arisca_guest_chunk chunk3 :=
  63, 64, 61, 28, 44, 45, 43, 38, 27, 21, 35, 36

public theorem chunk3_eq : encodeFnSliceChunk slice3 = chunk3 := by t_kernel_rfl

public theorem fns3_eq :
    (idxs3.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice3 := by
  dsimp only [idxs3, slice3]
  apply fm_map_cons (x := GuestWmS09.wf_63); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_64); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_61); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS03.wf_28); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_44); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_45); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_43); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS05.wf_38); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS03.wf_27); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_21); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_35); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS05.wf_36); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG0
