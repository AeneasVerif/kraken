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

/-! # Sharded Guest `InterpRealization` Slice G10 (`8` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG10

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G10. -/
@[expose] public def idxs : List Nat :=
  [39, 29, 24, 20, 18, 16, 67, 68]

/-- Materialized lowered functions for guest slice G10. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS05.wf_39
  , lowerFn guestWm GuestWmS04.wf_29
  , lowerFn guestWm GuestWmS03.wf_24
  , lowerFn guestWm GuestWmS02.wf_20
  , lowerFn guestWm GuestWmS02.wf_18
  , lowerFn guestWm GuestWmS02.wf_16
  , lowerFn guestWm GuestWmS09.wf_67
  , lowerFn guestWm GuestWmS09.wf_68 ]

arisca_guest_chunk chunk :=
  39, 29, 24, 20, 18, 16, 67, 68

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G10. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS05.wf_39); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_29); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS03.wf_24); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_20); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_18); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS02.wf_16); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_67); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_68); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG10
