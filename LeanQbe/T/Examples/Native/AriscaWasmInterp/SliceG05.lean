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

/-! # Sharded Guest `InterpRealization` Slice G05 (`5` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG05

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G05. -/
@[expose] public def idxs : List Nat :=
  [38, 27, 21, 35, 36]

/-- Materialized lowered functions for guest slice G05. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS05.wf_38
  , lowerFn guestWm GuestWmS03.wf_27
  , lowerFn guestWm GuestWmS02.wf_21
  , lowerFn guestWm GuestWmS04.wf_35
  , lowerFn guestWm GuestWmS05.wf_36 ]

arisca_guest_chunk chunk :=
  38, 27, 21, 35, 36

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G05. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS05.wf_38); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS03.wf_27); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_21); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_35); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS05.wf_36); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG05
