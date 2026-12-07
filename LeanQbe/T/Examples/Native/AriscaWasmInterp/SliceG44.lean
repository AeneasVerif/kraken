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

/-! # Sharded Guest `InterpRealization` Slice G44 (`10` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG44

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G44. -/
@[expose] public def idxs : List Nat :=
  [288, 285, 284, 282, 286, 296, 305, 307, 308, 309]

/-- Materialized lowered functions for guest slice G44. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS42.wf_288
  , lowerFn guestWm GuestWmS41.wf_285
  , lowerFn guestWm GuestWmS41.wf_284
  , lowerFn guestWm GuestWmS41.wf_282
  , lowerFn guestWm GuestWmS42.wf_286
  , lowerFn guestWm GuestWmS43.wf_296
  , lowerFn guestWm GuestWmS44.wf_305
  , lowerFn guestWm GuestWmS44.wf_307
  , lowerFn guestWm GuestWmS44.wf_308
  , lowerFn guestWm GuestWmS44.wf_309 ]

arisca_guest_chunk chunk :=
  288, 285, 284, 282, 286, 296, 305, 307, 308, 309

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G44. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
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
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG44
