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

/-! # Sharded Guest `InterpRealization` Slice G04 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG04

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G04. -/
@[expose] public def idxs : List Nat :=
  [63, 64, 61, 28, 44, 45, 43]

/-- Materialized lowered functions for guest slice G04. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS09.wf_63
  , lowerFn guestWm GuestWmS09.wf_64
  , lowerFn guestWm GuestWmS09.wf_61
  , lowerFn guestWm GuestWmS03.wf_28
  , lowerFn guestWm GuestWmS06.wf_44
  , lowerFn guestWm GuestWmS06.wf_45
  , lowerFn guestWm GuestWmS06.wf_43 ]

arisca_guest_chunk chunk :=
  63, 64, 61, 28, 44, 45, 43

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G04. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS09.wf_63); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_64); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS09.wf_61); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS03.wf_28); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_44); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_45); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS06.wf_43); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG04
