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

/-! # Sharded Guest `InterpRealization` Slice G29 (`5` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG29

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G29. -/
@[expose] public def idxs : List Nat :=
  [227, 259, 256, 255, 254]

/-- Materialized lowered functions for guest slice G29. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS33.wf_227
  , lowerFn guestWm GuestWmS38.wf_259
  , lowerFn guestWm GuestWmS37.wf_256
  , lowerFn guestWm GuestWmS37.wf_255
  , lowerFn guestWm GuestWmS37.wf_254 ]

arisca_guest_chunk chunk :=
  227, 259, 256, 255, 254

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G29. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS33.wf_227); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_259); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS37.wf_256); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS37.wf_255); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS37.wf_254); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG29
