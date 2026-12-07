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

/-! # Sharded Guest `InterpRealization` Slice G30 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG30

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G30. -/
@[expose] public def idxs : List Nat :=
  [226, 258, 257, 198, 203, 253, 225]

/-- Materialized lowered functions for guest slice G30. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS33.wf_226
  , lowerFn guestWm GuestWmS38.wf_258
  , lowerFn guestWm GuestWmS37.wf_257
  , lowerFn guestWm GuestWmS28.wf_198
  , lowerFn guestWm GuestWmS29.wf_203
  , lowerFn guestWm GuestWmS36.wf_253
  , lowerFn guestWm GuestWmS33.wf_225 ]

arisca_guest_chunk chunk :=
  226, 258, 257, 198, 203, 253, 225

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G30. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS33.wf_226); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_258); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS37.wf_257); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_198); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS29.wf_203); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS36.wf_253); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_225); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG30
