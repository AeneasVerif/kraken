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

/-! # Sharded `cecUnit` `InterpRealization` Slices 04–06 -/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace BvDecideQbe.CecInterp.SliceG1

open LeanQbe.T.Native
open BvDecideQbe.CecInterp.InlFull

cec_slice_chunk chunk04 := 4
public theorem chunk04_eq : encodeFnSliceChunk slice04 = chunk04 := by t_kernel_rfl

cec_slice_chunk chunk05 := 5
public theorem chunk05_eq : encodeFnSliceChunk slice05 = chunk05 := by t_kernel_rfl

cec_slice_chunk chunk06 := 6
public theorem chunk06_eq : encodeFnSliceChunk slice06 = chunk06 := by t_kernel_rfl

end BvDecideQbe.CecInterp.SliceG1
