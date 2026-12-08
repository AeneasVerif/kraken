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

/-! # Sharded Guest `InterpRealization` Slice G03 (`6` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG03

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G03. -/
@[expose] public def idxs : List Nat :=
  [15, 17, 19, 62, 65, 66]

/-- Materialized lowered functions for guest slice G03. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS01.wf_15
  , lowerFn guestWm GuestWmS02.wf_17
  , lowerFn guestWm GuestWmS02.wf_19
  , lowerFn guestWm GuestWmS09.wf_62
  , lowerFn guestWm GuestWmS09.wf_65
  , lowerFn guestWm GuestWmS09.wf_66 ]

arisca_guest_chunk chunk :=
  15, 17, 19, 62, 65, 66

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G03. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS01.wf_15); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_17); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_19); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_62); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_65); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_66); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG03
