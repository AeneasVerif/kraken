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

/-! # Sharded Guest `InterpRealization` Slice G13 (`10` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG13

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G13. -/
@[expose] public def idxs : List Nat :=
  [95, 102, 101, 85, 100, 104, 94, 91, 93, 103]

/-- Materialized lowered functions for guest slice G13. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS13.wf_95
  , lowerFn guestWm GuestWmS14.wf_102
  , lowerFn guestWm GuestWmS14.wf_101
  , lowerFn guestWm GuestWmS12.wf_85
  , lowerFn guestWm GuestWmS14.wf_100
  , lowerFn guestWm GuestWmS14.wf_104
  , lowerFn guestWm GuestWmS13.wf_94
  , lowerFn guestWm GuestWmS13.wf_91
  , lowerFn guestWm GuestWmS13.wf_93
  , lowerFn guestWm GuestWmS14.wf_103 ]

arisca_guest_chunk chunk :=
  95, 102, 101, 85, 100, 104, 94, 91, 93, 103

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G13. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS13.wf_95); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_102); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_101); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_85); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_100); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_104); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_94); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_91); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_93); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_103); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG13
