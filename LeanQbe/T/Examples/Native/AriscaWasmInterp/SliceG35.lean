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

/-! # Sharded Guest `InterpRealization` Slice G35 (`6` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG35

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G35. -/
@[expose] public def idxs : List Nat :=
  [182, 220, 215, 214, 208, 204]

/-- Materialized lowered functions for guest slice G35. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS26.wf_182
  , lowerFn guestWm GuestWmS32.wf_220
  , lowerFn guestWm GuestWmS32.wf_215
  , lowerFn guestWm GuestWmS31.wf_214
  , lowerFn guestWm GuestWmS30.wf_208
  , lowerFn guestWm GuestWmS29.wf_204 ]

arisca_guest_chunk chunk :=
  182, 220, 215, 214, 208, 204

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G35. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS26.wf_182); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_220); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_215); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS31.wf_214); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_208); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS29.wf_204); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG35
