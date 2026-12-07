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

/-! # Sharded Guest `InterpRealization` Slice G18 (`5` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG18

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G18. -/
@[expose] public def idxs : List Nat :=
  [122, 124, 123, 125, 126]

/-- Materialized lowered functions for guest slice G18. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS17.wf_122
  , lowerFn guestWm GuestWmS17.wf_124
  , lowerFn guestWm GuestWmS17.wf_123
  , lowerFn guestWm GuestWmS17.wf_125
  , lowerFn guestWm GuestWmS18.wf_126 ]

arisca_guest_chunk chunk :=
  122, 124, 123, 125, 126

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G18. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS17.wf_122); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS17.wf_124); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS17.wf_123); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS17.wf_125); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_126); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG18
