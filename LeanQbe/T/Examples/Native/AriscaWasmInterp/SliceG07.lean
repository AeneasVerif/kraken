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

/-! # Sharded Guest `InterpRealization` Slice G07 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG07

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G07. -/
@[expose] public def idxs : List Nat :=
  [49, 37, 34, 33, 52, 55, 57]

/-- Materialized lowered functions for guest slice G07. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS07.wf_49
  , lowerFn guestWm GuestWmS05.wf_37
  , lowerFn guestWm GuestWmS04.wf_34
  , lowerFn guestWm GuestWmS04.wf_33
  , lowerFn guestWm GuestWmS07.wf_52
  , lowerFn guestWm GuestWmS07.wf_55
  , lowerFn guestWm GuestWmS08.wf_57 ]

arisca_guest_chunk chunk :=
  49, 37, 34, 33, 52, 55, 57

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G07. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS07.wf_49); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS05.wf_37); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_34); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS04.wf_33); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_52); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS07.wf_55); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS08.wf_57); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG07
