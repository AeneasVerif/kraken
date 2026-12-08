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

/-! # Sharded Guest `InterpRealization` Slice G15 (`8` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG15

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G15. -/
@[expose] public def idxs : List Nat :=
  [97, 96, 98, 99, 105, 108, 107, 106]

/-- Materialized lowered functions for guest slice G15. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS13.wf_97
  , lowerFn guestWm GuestWmS13.wf_96
  , lowerFn guestWm GuestWmS13.wf_98
  , lowerFn guestWm GuestWmS14.wf_99
  , lowerFn guestWm GuestWmS14.wf_105
  , lowerFn guestWm GuestWmS15.wf_108
  , lowerFn guestWm GuestWmS15.wf_107
  , lowerFn guestWm GuestWmS14.wf_106 ]

arisca_guest_chunk chunk :=
  97, 96, 98, 99, 105, 108, 107, 106

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G15. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS13.wf_97); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_96); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_98); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_99); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_105); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_108); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_107); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_106); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG15
