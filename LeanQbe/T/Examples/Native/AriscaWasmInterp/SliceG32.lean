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

/-! # Sharded Guest `InterpRealization` Slice G32 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG32

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G32. -/
@[expose] public def idxs : List Nat :=
  [272, 273, 271, 270, 266, 262, 269]

/-- Materialized lowered functions for guest slice G32. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS40.wf_272
  , lowerFn guestWm GuestWmS40.wf_273
  , lowerFn guestWm GuestWmS39.wf_271
  , lowerFn guestWm GuestWmS39.wf_270
  , lowerFn guestWm GuestWmS39.wf_266
  , lowerFn guestWm GuestWmS38.wf_262
  , lowerFn guestWm GuestWmS39.wf_269 ]

arisca_guest_chunk chunk :=
  272, 273, 271, 270, 266, 262, 269

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G32. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS40.wf_272); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS40.wf_273); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_271); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_270); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_266); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_262); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_269); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG32
