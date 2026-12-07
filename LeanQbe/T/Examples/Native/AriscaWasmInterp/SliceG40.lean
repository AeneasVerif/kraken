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

/-! # Sharded Guest `InterpRealization` Slice G40 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG40

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G40. -/
@[expose] public def idxs : List Nat :=
  [304, 166, 165, 178, 171, 181, 184]

/-- Materialized lowered functions for guest slice G40. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS44.wf_304
  , lowerFn guestWm GuestWmS24.wf_166
  , lowerFn guestWm GuestWmS24.wf_165
  , lowerFn guestWm GuestWmS26.wf_178
  , lowerFn guestWm GuestWmS25.wf_171
  , lowerFn guestWm GuestWmS26.wf_181
  , lowerFn guestWm GuestWmS27.wf_184 ]

arisca_guest_chunk chunk :=
  304, 166, 165, 178, 171, 181, 184

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G40. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS44.wf_304); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_166); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_165); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS26.wf_178); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS25.wf_171); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS26.wf_181); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_184); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG40
