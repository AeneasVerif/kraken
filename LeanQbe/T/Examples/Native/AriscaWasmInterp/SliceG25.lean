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

/-! # Sharded Guest `InterpRealization` Slice G25 (`7` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG25

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G25. -/
@[expose] public def idxs : List Nat :=
  [251, 241, 245, 249, 277, 224, 234]

/-- Materialized lowered functions for guest slice G25. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS36.wf_251
  , lowerFn guestWm GuestWmS35.wf_241
  , lowerFn guestWm GuestWmS35.wf_245
  , lowerFn guestWm GuestWmS36.wf_249
  , lowerFn guestWm GuestWmS40.wf_277
  , lowerFn guestWm GuestWmS33.wf_224
  , lowerFn guestWm GuestWmS34.wf_234 ]

arisca_guest_chunk chunk :=
  251, 241, 245, 249, 277, 224, 234

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G25. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS36.wf_251); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_241); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_245); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS36.wf_249); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS40.wf_277); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_224); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_234); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG25
