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

/-! # Sharded Guest `InterpRealization` Slice G19 (`8` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG19

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G19. -/
@[expose] public def idxs : List Nat :=
  [129, 128, 127, 130, 149, 148, 150, 134]

/-- Materialized lowered functions for guest slice G19. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS18.wf_129
  , lowerFn guestWm GuestWmS18.wf_128
  , lowerFn guestWm GuestWmS18.wf_127
  , lowerFn guestWm GuestWmS18.wf_130
  , lowerFn guestWm GuestWmS21.wf_149
  , lowerFn guestWm GuestWmS21.wf_148
  , lowerFn guestWm GuestWmS22.wf_150
  , lowerFn guestWm GuestWmS19.wf_134 ]

arisca_guest_chunk chunk :=
  129, 128, 127, 130, 149, 148, 150, 134

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G19. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS18.wf_129); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_128); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_127); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_130); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_149); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_148); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_150); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_134); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG19
