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

/-! # Sharded Guest `InterpRealization` Slice G23 (`6` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG23

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G23. -/
@[expose] public def idxs : List Nat :=
  [141, 143, 160, 144, 145, 146]

/-- Materialized lowered functions for guest slice G23. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS20.wf_141
  , lowerFn guestWm GuestWmS20.wf_143
  , lowerFn guestWm GuestWmS23.wf_160
  , lowerFn guestWm GuestWmS21.wf_144
  , lowerFn guestWm GuestWmS21.wf_145
  , lowerFn guestWm GuestWmS21.wf_146 ]

arisca_guest_chunk chunk :=
  141, 143, 160, 144, 145, 146

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G23. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS20.wf_141); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_143); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_160); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_144); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_145); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_146); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG23
