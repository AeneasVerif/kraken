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

/-! # Sharded Guest `InterpRealization` Slice G20 (`5` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG20

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G20. -/
@[expose] public def idxs : List Nat :=
  [156, 159, 158, 155, 153]

/-- Materialized lowered functions for guest slice G20. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS23.wf_156
  , lowerFn guestWm GuestWmS23.wf_159
  , lowerFn guestWm GuestWmS23.wf_158
  , lowerFn guestWm GuestWmS22.wf_155
  , lowerFn guestWm GuestWmS22.wf_153 ]

arisca_guest_chunk chunk :=
  156, 159, 158, 155, 153

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G20. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS23.wf_156); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_159); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_158); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_155); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_153); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG20
