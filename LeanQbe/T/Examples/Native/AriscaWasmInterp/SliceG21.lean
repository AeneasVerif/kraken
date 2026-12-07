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

/-! # Sharded Guest `InterpRealization` Slice G21 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG21

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G21. -/
@[expose] public def idxs : List Nat :=
  [154, 152, 151, 136, 135, 133, 132]

/-- Materialized lowered functions for guest slice G21. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS22.wf_154
  , lowerFn guestWm GuestWmS22.wf_152
  , lowerFn guestWm GuestWmS22.wf_151
  , lowerFn guestWm GuestWmS19.wf_136
  , lowerFn guestWm GuestWmS19.wf_135
  , lowerFn guestWm GuestWmS19.wf_133
  , lowerFn guestWm GuestWmS19.wf_132 ]

arisca_guest_chunk chunk :=
  154, 152, 151, 136, 135, 133, 132

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G21. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS22.wf_154); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_152); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_151); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_136); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_135); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_133); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_132); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG21
