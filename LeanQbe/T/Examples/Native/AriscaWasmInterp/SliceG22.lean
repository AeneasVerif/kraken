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

/-! # Sharded Guest `InterpRealization` Slice G22 (`6` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG22

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G22. -/
@[expose] public def idxs : List Nat :=
  [131, 137, 138, 139, 140, 142]

/-- Materialized lowered functions for guest slice G22. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS19.wf_131
  , lowerFn guestWm GuestWmS19.wf_137
  , lowerFn guestWm GuestWmS19.wf_138
  , lowerFn guestWm GuestWmS20.wf_139
  , lowerFn guestWm GuestWmS20.wf_140
  , lowerFn guestWm GuestWmS20.wf_142 ]

arisca_guest_chunk chunk :=
  131, 137, 138, 139, 140, 142

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G22. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS19.wf_131); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_137); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_138); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_139); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_140); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_142); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG22
