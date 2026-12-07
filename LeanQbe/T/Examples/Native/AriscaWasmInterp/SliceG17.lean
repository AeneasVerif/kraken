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

/-! # Sharded Guest `InterpRealization` Slice G17 (`6` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG17

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G17. -/
@[expose] public def idxs : List Nat :=
  [116, 118, 119, 117, 120, 121]

/-- Materialized lowered functions for guest slice G17. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS16.wf_116
  , lowerFn guestWm GuestWmS16.wf_118
  , lowerFn guestWm GuestWmS16.wf_119
  , lowerFn guestWm GuestWmS16.wf_117
  , lowerFn guestWm GuestWmS16.wf_120
  , lowerFn guestWm GuestWmS16.wf_121 ]

arisca_guest_chunk chunk :=
  116, 118, 119, 117, 120, 121

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G17. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS16.wf_116); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_118); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_119); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_117); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_120); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_121); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG17
