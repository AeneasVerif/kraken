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

/-! # Sharded Guest `InterpRealization` Slice G39 (`4` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG39

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G39. -/
@[expose] public def idxs : List Nat :=
  [174, 264, 260, 176]

/-- Materialized lowered functions for guest slice G39. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS25.wf_174
  , lowerFn guestWm GuestWmS39.wf_264
  , lowerFn guestWm GuestWmS38.wf_260
  , lowerFn guestWm GuestWmS25.wf_176 ]

arisca_guest_chunk chunk :=
  174, 264, 260, 176

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G39. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS25.wf_174); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS39.wf_264); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_260); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS25.wf_176); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG39
