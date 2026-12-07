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

/-! # Sharded Guest `InterpRealization` Slice G24 (`11` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG24

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G24. -/
@[expose] public def idxs : List Nat :=
  [147, 157, 297, 168, 167, 194, 218, 189, 219, 228, 263]

/-- Materialized lowered functions for guest slice G24. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS21.wf_147
  , lowerFn guestWm GuestWmS23.wf_157
  , lowerFn guestWm GuestWmS43.wf_297
  , lowerFn guestWm GuestWmS24.wf_168
  , lowerFn guestWm GuestWmS24.wf_167
  , lowerFn guestWm GuestWmS28.wf_194
  , lowerFn guestWm GuestWmS32.wf_218
  , lowerFn guestWm GuestWmS27.wf_189
  , lowerFn guestWm GuestWmS32.wf_219
  , lowerFn guestWm GuestWmS33.wf_228
  , lowerFn guestWm GuestWmS38.wf_263 ]

arisca_guest_chunk chunk :=
  147, 157, 297, 168, 167, 194, 218, 189, 219, 228, 263

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G24. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS21.wf_147); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_157); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_297); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_168); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_167); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_194); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_218); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_189); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_219); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_228); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_263); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG24
