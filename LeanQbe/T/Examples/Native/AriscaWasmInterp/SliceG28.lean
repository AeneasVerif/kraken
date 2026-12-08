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

/-! # Sharded Guest `InterpRealization` Slice G28 (`8` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG28

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G28. -/
@[expose] public def idxs : List Nat :=
  [237, 235, 233, 230, 232, 229, 223, 221]

/-- Materialized lowered functions for guest slice G28. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS34.wf_237
  , lowerFn guestWm GuestWmS34.wf_235
  , lowerFn guestWm GuestWmS34.wf_233
  , lowerFn guestWm GuestWmS33.wf_230
  , lowerFn guestWm GuestWmS34.wf_232
  , lowerFn guestWm GuestWmS33.wf_229
  , lowerFn guestWm GuestWmS33.wf_223
  , lowerFn guestWm GuestWmS32.wf_221 ]

arisca_guest_chunk chunk :=
  237, 235, 233, 230, 232, 229, 223, 221

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G28. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS34.wf_237); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_235); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_233); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_230); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_232); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_229); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_223); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_221); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG28
