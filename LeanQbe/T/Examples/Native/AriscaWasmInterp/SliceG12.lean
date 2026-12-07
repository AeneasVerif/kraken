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

/-! # Sharded Guest `InterpRealization` Slice G12 (`9` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG12

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

/-- Topological indices for guest slice G12. -/
@[expose] public def idxs : List Nat :=
  [74, 72, 76, 78, 77, 80, 81, 83, 92]

/-- Materialized lowered functions for guest slice G12. -/
@[expose] public def slice : List Fn :=
  [ lowerFn guestWm GuestWmS10.wf_74
  , lowerFn guestWm GuestWmS10.wf_72
  , lowerFn guestWm GuestWmS11.wf_76
  , lowerFn guestWm GuestWmS11.wf_78
  , lowerFn guestWm GuestWmS11.wf_77
  , lowerFn guestWm GuestWmS11.wf_80
  , lowerFn guestWm GuestWmS11.wf_81
  , lowerFn guestWm GuestWmS12.wf_83
  , lowerFn guestWm GuestWmS13.wf_92 ]

arisca_guest_chunk chunk :=
  74, 72, 76, 78, 77, 80, 81, 83, 92

/-- Kernel-checked `encodeFnSliceChunk` proof for guest slice G12. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

/-- Kernel-checked correspondence between `idxs` and `slice`. -/
public theorem fns_eq :
    (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice := by
  dsimp only [idxs, slice]
  apply fm_map_cons (x := GuestWmS10.wf_74); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS10.wf_72); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_76); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_78); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_77); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_80); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_81); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_83); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_92); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG12
