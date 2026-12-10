/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import BvDecideQbe.CecInterp.InlFull
import LeanQbe.T.FlatLemmas
import BvDecideQbe.CecInterp.Elab
meta import BvDecideQbe.CecInterp.Elab

/-! # Sharded `cecUnit` `InterpRealization` Slice 10 -/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace BvDecideQbe.CecInterp.Slice10

open LeanQbe.T.Native
open BvDecideQbe.CecInterp.InlFull

cec_slice_chunk chunk := 10

public theorem chunk_eq : encodeFnSliceChunk slice10 = chunk := by
  t_kernel_rfl

end BvDecideQbe.CecInterp.Slice10
