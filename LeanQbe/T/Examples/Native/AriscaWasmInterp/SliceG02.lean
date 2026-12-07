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

/-! # Sharded Guest `InterpRealization` Slice G02 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG02

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G02. -/
@[expose] public def idxs : List Nat :=
  [23, 14, 22, 12, 10, 11, 9]

/-- Materialized lowered functions for guest slice G02. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS02.wf_23
  , lowerFn guestWm GuestWmS01.wf_14
  , lowerFn guestWm GuestWmS02.wf_22
  , lowerFn guestWm GuestWmS01.wf_12
  , lowerFn guestWm GuestWmS01.wf_10
  , lowerFn guestWm GuestWmS01.wf_11
  , lowerFn guestWm GuestWmS01.wf_9 ]

arisca_guest_chunk chunk :=
  23, 14, 22, 12, 10, 11, 9

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G02. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS02.wf_23); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_14); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_22); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_12); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_10); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_11); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS01.wf_9); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG02
