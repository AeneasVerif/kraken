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

/-! # Sharded `cecUnit` `InterpRealization` Slices 07–09 -/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace BvDecideQbe.CecInterp.SliceG2

open LeanQbe.T.Native
open BvDecideQbe.CecInterp.InlFull

cec_slice_chunk chunk07 := 7
public theorem chunk07_eq : encodeFnSliceChunk slice07 = chunk07 := by t_kernel_rfl

cec_slice_chunk chunk08 := 8
public theorem chunk08_eq : encodeFnSliceChunk slice08 = chunk08 := by t_kernel_rfl

cec_slice_chunk chunk09 := 9
public theorem chunk09_eq : encodeFnSliceChunk slice09 = chunk09 := by t_kernel_rfl

end BvDecideQbe.CecInterp.SliceG2
