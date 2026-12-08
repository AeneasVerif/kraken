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

/-! # Sharded Guest `InterpRealization` Slice G08 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG08

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G08. -/
@[expose] public def idxs : List Nat :=
  [54, 56, 53, 51, 48, 32, 25]

/-- Materialized lowered functions for guest slice G08. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS07.wf_54
  , lowerFn guestWm GuestWmS08.wf_56
  , lowerFn guestWm GuestWmS07.wf_53
  , lowerFn guestWm GuestWmS07.wf_51
  , lowerFn guestWm GuestWmS07.wf_48
  , lowerFn guestWm GuestWmS04.wf_32
  , lowerFn guestWm GuestWmS03.wf_25 ]

arisca_guest_chunk chunk :=
  54, 56, 53, 51, 48, 32, 25

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G08. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS07.wf_54); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS08.wf_56); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_53); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_51); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_48); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_32); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS03.wf_25); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG08
