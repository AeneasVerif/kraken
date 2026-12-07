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

/-! # Sharded Guest `InterpRealization` Slice G00 (`14` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG00

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G00. -/
@[expose] public def idxs : List Nat :=
  [0, 293, 295, 302, 291, 290, 294, 299, 300, 301, 298, 303, 1, 3]

/-- Materialized lowered functions for guest slice G00. -/
@[expose] public def slice : List Fn :=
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

arisca_guest_chunk chunk :=
  0, 293, 295, 302, 291, 290, 294, 299, 300, 301, 298, 303, 1, 3

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G00. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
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

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG00
