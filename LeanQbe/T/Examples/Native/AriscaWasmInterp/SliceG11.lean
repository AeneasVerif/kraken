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

/-! # Sharded Guest `InterpRealization` Slice G11 (`6` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG11

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G11. -/
@[expose] public def idxs : List Nat :=
  [69, 70, 71, 75, 79, 73]

/-- Materialized lowered functions for guest slice G11. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS10.wf_69
  , lowerFn guestWm GuestWmS10.wf_70
  , lowerFn guestWm GuestWmS10.wf_71
  , lowerFn guestWm GuestWmS11.wf_75
  , lowerFn guestWm GuestWmS11.wf_79
  , lowerFn guestWm GuestWmS10.wf_73 ]

arisca_guest_chunk chunk :=
  69, 70, 71, 75, 79, 73

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G11. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS10.wf_69); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS10.wf_70); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS10.wf_71); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_75); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_79); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS10.wf_73); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG11
