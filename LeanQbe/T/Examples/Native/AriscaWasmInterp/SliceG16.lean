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

/-! # Sharded Guest `InterpRealization` Slice G16 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG16

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G16. -/
@[expose] public def idxs : List Nat :=
  [109, 110, 111, 113, 114, 112, 115]

/-- Materialized lowered functions for guest slice G16. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS15.wf_109
  , lowerFn guestWm GuestWmS15.wf_110
  , lowerFn guestWm GuestWmS15.wf_111
  , lowerFn guestWm GuestWmS15.wf_113
  , lowerFn guestWm GuestWmS15.wf_114
  , lowerFn guestWm GuestWmS15.wf_112
  , lowerFn guestWm GuestWmS16.wf_115 ]

arisca_guest_chunk chunk :=
  109, 110, 111, 113, 114, 112, 115

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G16. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS15.wf_109); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_110); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_111); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_113); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_114); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_112); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_115); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG16
