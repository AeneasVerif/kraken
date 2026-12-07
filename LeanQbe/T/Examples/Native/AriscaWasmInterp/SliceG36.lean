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

/-! # Sharded Guest `InterpRealization` Slice G36 (`6` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG36

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G36. -/
@[expose] public def idxs : List Nat :=
  [212, 211, 210, 209, 207, 205]

/-- Materialized lowered functions for guest slice G36. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS31.wf_212
  , lowerFn guestWm GuestWmS31.wf_211
  , lowerFn guestWm GuestWmS31.wf_210
  , lowerFn guestWm GuestWmS30.wf_209
  , lowerFn guestWm GuestWmS30.wf_207
  , lowerFn guestWm GuestWmS30.wf_205 ]

arisca_guest_chunk chunk :=
  212, 211, 210, 209, 207, 205

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G36. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS31.wf_212); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS31.wf_211); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS31.wf_210); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_209); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_207); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS30.wf_205); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG36
