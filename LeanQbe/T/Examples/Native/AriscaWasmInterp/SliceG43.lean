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

/-! # Sharded Guest `InterpRealization` Slice G43 (`9` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG43

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G43. -/
@[expose] public def idxs : List Nat :=
  [162, 161, 216, 280, 281, 279, 278, 283, 287]

/-- Materialized lowered functions for guest slice G43. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS23.wf_162
  , lowerFn guestWm GuestWmS23.wf_161
  , lowerFn guestWm GuestWmS32.wf_216
  , lowerFn guestWm GuestWmS41.wf_280
  , lowerFn guestWm GuestWmS41.wf_281
  , lowerFn guestWm GuestWmS41.wf_279
  , lowerFn guestWm GuestWmS41.wf_278
  , lowerFn guestWm GuestWmS41.wf_283
  , lowerFn guestWm GuestWmS42.wf_287 ]

arisca_guest_chunk chunk :=
  162, 161, 216, 280, 281, 279, 278, 283, 287

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G43. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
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

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG43
