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

/-! # Sharded Guest `InterpRealization` Slice G2 (`33` Fns, `4` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG2

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

@[expose] public def idxs0 : List Nat :=
  [39, 29, 24, 20, 18, 16, 67, 68]

@[expose] public def slice0 : List Fn :=
  [ lowerFn guestWm GuestWmS05.wf_39
  , lowerFn guestWm GuestWmS04.wf_29
  , lowerFn guestWm GuestWmS03.wf_24
  , lowerFn guestWm GuestWmS02.wf_20
  , lowerFn guestWm GuestWmS02.wf_18
  , lowerFn guestWm GuestWmS02.wf_16
  , lowerFn guestWm GuestWmS09.wf_67
  , lowerFn guestWm GuestWmS09.wf_68 ]

arisca_guest_chunk chunk0 :=
  39, 29, 24, 20, 18, 16, 67, 68

public theorem chunk0_eq : encodeFnSliceChunk slice0 = chunk0 := by t_kernel_rfl

public theorem fns0_eq :
    (idxs0.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice0 := by
  dsimp only [idxs0, slice0]
  apply fm_map_cons (x := GuestWmS05.wf_39); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_29); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS03.wf_24); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_20); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_18); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_16); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_67); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_68); · t_kernel_rfl
  rfl

@[expose] public def idxs1 : List Nat :=
  [69, 70, 71, 75, 79, 73]

@[expose] public def slice1 : List Fn :=
  [ lowerFn guestWm GuestWmS10.wf_69
  , lowerFn guestWm GuestWmS10.wf_70
  , lowerFn guestWm GuestWmS10.wf_71
  , lowerFn guestWm GuestWmS11.wf_75
  , lowerFn guestWm GuestWmS11.wf_79
  , lowerFn guestWm GuestWmS10.wf_73 ]

arisca_guest_chunk chunk1 :=
  69, 70, 71, 75, 79, 73

public theorem chunk1_eq : encodeFnSliceChunk slice1 = chunk1 := by t_kernel_rfl

public theorem fns1_eq :
    (idxs1.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice1 := by
  dsimp only [idxs1, slice1]
  apply fm_map_cons (x := GuestWmS10.wf_69); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS10.wf_70); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS10.wf_71); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_75); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_79); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS10.wf_73); · t_kernel_rfl
  rfl

@[expose] public def idxs2 : List Nat :=
  [74, 72, 76, 78, 77, 80, 81, 83, 92]

@[expose] public def slice2 : List Fn :=
  [ lowerFn guestWm GuestWmS10.wf_74
  , lowerFn guestWm GuestWmS10.wf_72
  , lowerFn guestWm GuestWmS11.wf_76
  , lowerFn guestWm GuestWmS11.wf_78
  , lowerFn guestWm GuestWmS11.wf_77
  , lowerFn guestWm GuestWmS11.wf_80
  , lowerFn guestWm GuestWmS11.wf_81
  , lowerFn guestWm GuestWmS12.wf_83
  , lowerFn guestWm GuestWmS13.wf_92 ]

arisca_guest_chunk chunk2 :=
  74, 72, 76, 78, 77, 80, 81, 83, 92

public theorem chunk2_eq : encodeFnSliceChunk slice2 = chunk2 := by t_kernel_rfl

public theorem fns2_eq :
    (idxs2.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice2 := by
  dsimp only [idxs2, slice2]
  apply fm_map_cons (x := GuestWmS10.wf_74); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS10.wf_72); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_76); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_78); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_77); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_80); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_81); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_83); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_92); · t_kernel_rfl
  rfl

@[expose] public def idxs3 : List Nat :=
  [95, 102, 101, 85, 100, 104, 94, 91, 93, 103]

@[expose] public def slice3 : List Fn :=
  [ lowerFn guestWm GuestWmS13.wf_95
  , lowerFn guestWm GuestWmS14.wf_102
  , lowerFn guestWm GuestWmS14.wf_101
  , lowerFn guestWm GuestWmS12.wf_85
  , lowerFn guestWm GuestWmS14.wf_100
  , lowerFn guestWm GuestWmS14.wf_104
  , lowerFn guestWm GuestWmS13.wf_94
  , lowerFn guestWm GuestWmS13.wf_91
  , lowerFn guestWm GuestWmS13.wf_93
  , lowerFn guestWm GuestWmS14.wf_103 ]

arisca_guest_chunk chunk3 :=
  95, 102, 101, 85, 100, 104, 94, 91, 93, 103

public theorem chunk3_eq : encodeFnSliceChunk slice3 = chunk3 := by t_kernel_rfl

public theorem fns3_eq :
    (idxs3.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice3 := by
  dsimp only [idxs3, slice3]
  apply fm_map_cons (x := GuestWmS13.wf_95); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_102); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_101); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_85); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_100); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_104); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_94); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_91); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_93); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_103); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG2
