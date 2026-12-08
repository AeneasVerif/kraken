/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab
meta import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

/-! # Sharded Host `InterpRealization` Slice H2 (`49` Fns) -/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH2

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-- Host function slice H2 (`[45..94)` of `baNativeHostMod.fns`). -/
@[expose] public def slice : List Fn :=
  (baNativeHostMod.fns.drop 45).take 49

arisca_host_chunk chunk := 45, 49

/-- Kernel-checked `encodeFnSliceChunk` proof for host slice H2. -/
public theorem chunk_eq : encodeFnSliceChunk slice = chunk := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH2
