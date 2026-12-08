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

/-! # Sharded Guest `InterpRealization` Slice G01 (`9` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG01

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G01. -/
@[expose] public def idxs : List Nat :=
  [2, 289, 292, 4, 6, 5, 7, 8, 13]

/-- Materialized lowered functions for guest slice G01. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS00.wf_2
  , lowerFn guestWm GuestWmS42.wf_289
  , lowerFn guestWm GuestWmS42.wf_292
  , lowerFn guestWm GuestWmS00.wf_4
  , lowerFn guestWm GuestWmS00.wf_6
  , lowerFn guestWm GuestWmS00.wf_5
  , lowerFn guestWm GuestWmS00.wf_7
  , lowerFn guestWm GuestWmS01.wf_8
  , lowerFn guestWm GuestWmS01.wf_13 ]

arisca_guest_chunk chunk :=
  2, 289, 292, 4, 6, 5, 7, 8, 13

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G01. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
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

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG01
