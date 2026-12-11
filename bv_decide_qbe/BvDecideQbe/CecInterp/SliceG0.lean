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

/-! # Sharded `cecUnit` `InterpRealization` Slices 00–03 -/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace BvDecideQbe.CecInterp.SliceG0

open LeanQbe.T.Native
open BvDecideQbe.CecInterp.InlFull

cec_slice_chunk chunk00 := 0
public theorem chunk00_eq : encodeFnSliceChunk slice00 = chunk00 := by t_kernel_rfl

cec_slice_chunk chunk01 := 1
public theorem chunk01_eq : encodeFnSliceChunk slice01 = chunk01 := by t_kernel_rfl

cec_slice_chunk chunk02 := 2
public theorem chunk02_eq : encodeFnSliceChunk slice02 = chunk02 := by t_kernel_rfl

cec_slice_chunk chunk03 := 3
public theorem chunk03_eq : encodeFnSliceChunk slice03 = chunk03 := by t_kernel_rfl

end BvDecideQbe.CecInterp.SliceG0
