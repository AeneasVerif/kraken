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

/-! # Sharded Guest `InterpRealization` Slice G1 (`26` Fns, `4` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG1

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

@[expose] public def idxs0 : List Nat :=
  [46, 60, 50, 59, 58]

@[expose] public def slice0 : List Fn :=
  [ lowerFn guestWm GuestWmS06.wf_46
  , lowerFn guestWm GuestWmS08.wf_60
  , lowerFn guestWm GuestWmS07.wf_50
  , lowerFn guestWm GuestWmS08.wf_59
  , lowerFn guestWm GuestWmS08.wf_58 ]

arisca_guest_chunk chunk0 :=
  46, 60, 50, 59, 58

public theorem chunk0_eq : encodeFnSliceChunk slice0 = chunk0 := by t_kernel_rfl

public theorem fns0_eq :
    (idxs0.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice0 := by
  dsimp only [idxs0, slice0]
  apply fm_map_cons (x := GuestWmS06.wf_46); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS08.wf_60); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_50); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS08.wf_59); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS08.wf_58); · t_kernel_rfl
  rfl

@[expose] public def idxs1 : List Nat :=
  [49, 37, 34, 33, 52, 55, 57]

@[expose] public def slice1 : List Fn :=
  [ lowerFn guestWm GuestWmS07.wf_49
  , lowerFn guestWm GuestWmS05.wf_37
  , lowerFn guestWm GuestWmS04.wf_34
  , lowerFn guestWm GuestWmS04.wf_33
  , lowerFn guestWm GuestWmS07.wf_52
  , lowerFn guestWm GuestWmS07.wf_55
  , lowerFn guestWm GuestWmS08.wf_57 ]

arisca_guest_chunk chunk1 :=
  49, 37, 34, 33, 52, 55, 57

public theorem chunk1_eq : encodeFnSliceChunk slice1 = chunk1 := by t_kernel_rfl

public theorem fns1_eq :
    (idxs1.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice1 := by
  dsimp only [idxs1, slice1]
  apply fm_map_cons (x := GuestWmS07.wf_49); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS05.wf_37); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_34); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_33); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_52); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_55); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS08.wf_57); · t_kernel_rfl
  rfl

@[expose] public def idxs2 : List Nat :=
  [54, 56, 53, 51, 48, 32, 25]

@[expose] public def slice2 : List Fn :=
  [ lowerFn guestWm GuestWmS07.wf_54
  , lowerFn guestWm GuestWmS08.wf_56
  , lowerFn guestWm GuestWmS07.wf_53
  , lowerFn guestWm GuestWmS07.wf_51
  , lowerFn guestWm GuestWmS07.wf_48
  , lowerFn guestWm GuestWmS04.wf_32
  , lowerFn guestWm GuestWmS03.wf_25 ]

arisca_guest_chunk chunk2 :=
  54, 56, 53, 51, 48, 32, 25

public theorem chunk2_eq : encodeFnSliceChunk slice2 = chunk2 := by t_kernel_rfl

public theorem fns2_eq :
    (idxs2.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice2 := by
  dsimp only [idxs2, slice2]
  apply fm_map_cons (x := GuestWmS07.wf_54); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS08.wf_56); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_53); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_51); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_48); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_32); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS03.wf_25); · t_kernel_rfl
  rfl

@[expose] public def idxs3 : List Nat :=
  [26, 47, 42, 31, 41, 30, 40]

@[expose] public def slice3 : List Fn :=
  [ lowerFn guestWm GuestWmS03.wf_26
  , lowerFn guestWm GuestWmS06.wf_47
  , lowerFn guestWm GuestWmS06.wf_42
  , lowerFn guestWm GuestWmS04.wf_31
  , lowerFn guestWm GuestWmS06.wf_41
  , lowerFn guestWm GuestWmS04.wf_30
  , lowerFn guestWm GuestWmS06.wf_40 ]

arisca_guest_chunk chunk3 :=
  26, 47, 42, 31, 41, 30, 40

public theorem chunk3_eq : encodeFnSliceChunk slice3 = chunk3 := by t_kernel_rfl

public theorem fns3_eq :
    (idxs3.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice3 := by
  dsimp only [idxs3, slice3]
  apply fm_map_cons (x := GuestWmS03.wf_26); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_47); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_42); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_31); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_41); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_30); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_40); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG1
