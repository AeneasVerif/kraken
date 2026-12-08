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

/-! # Sharded Guest `InterpRealization` Slice G27 (`8` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG27

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G27. -/
@[expose] public def idxs : List Nat :=
  [248, 246, 243, 239, 240, 236, 242, 238]

/-- Materialized lowered functions for guest slice G27. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS36.wf_248
  , lowerFn guestWm GuestWmS35.wf_246
  , lowerFn guestWm GuestWmS35.wf_243
  , lowerFn guestWm GuestWmS35.wf_239
  , lowerFn guestWm GuestWmS35.wf_240
  , lowerFn guestWm GuestWmS34.wf_236
  , lowerFn guestWm GuestWmS35.wf_242
  , lowerFn guestWm GuestWmS34.wf_238 ]

arisca_guest_chunk chunk :=
  248, 246, 243, 239, 240, 236, 242, 238

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G27. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS36.wf_248); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_246); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_243); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_239); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_240); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_236); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_242); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_238); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG27
