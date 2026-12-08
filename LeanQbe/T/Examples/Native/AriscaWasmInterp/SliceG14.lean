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

/-! # Sharded Guest `InterpRealization` Slice G14 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG14

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G14. -/
@[expose] public def idxs : List Nat :=
  [86, 84, 82, 87, 90, 89, 88]

/-- Materialized lowered functions for guest slice G14. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS12.wf_86
  , lowerFn guestWm GuestWmS12.wf_84
  , lowerFn guestWm GuestWmS11.wf_82
  , lowerFn guestWm GuestWmS12.wf_87
  , lowerFn guestWm GuestWmS12.wf_90
  , lowerFn guestWm GuestWmS12.wf_89
  , lowerFn guestWm GuestWmS12.wf_88 ]

arisca_guest_chunk chunk :=
  86, 84, 82, 87, 90, 89, 88

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G14. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS12.wf_86); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_84); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_82); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_87); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_90); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_89); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_88); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG14
