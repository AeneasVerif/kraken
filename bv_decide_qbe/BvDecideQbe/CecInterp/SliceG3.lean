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

/-! # Sharded `cecUnit` `InterpRealization` Slices 10–12 -/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace BvDecideQbe.CecInterp.SliceG3

open LeanQbe.T.Native
open BvDecideQbe.CecInterp.InlFull

cec_slice_chunk chunk10 := 10
public theorem chunk10_eq : encodeFnSliceChunk slice10 = chunk10 := by t_kernel_rfl

cec_slice_chunk chunk11 := 11
public theorem chunk11_eq : encodeFnSliceChunk slice11 = chunk11 := by t_kernel_rfl

cec_slice_chunk chunk12 := 12
public theorem chunk12_eq : encodeFnSliceChunk slice12 = chunk12 := by t_kernel_rfl

end BvDecideQbe.CecInterp.SliceG3
