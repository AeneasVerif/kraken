/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab
meta import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

/-! # Coalesced Guest `InterpRealization` Shard `SliceG0` (`148` Fns, `16` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 16384

public section

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG0

open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

arisca_guest_slice g0 := 0, 293, 295, 302, 291, 290, 294, 299, 300, 301, 298, 303, 1, 3
public theorem g0.chunk_eq : encodeFnSliceChunk g0.slice = g0.chunk := by t_kernel_rfl
arisca_guest_slice g1 := 2, 289, 292, 4, 6, 5, 7, 8, 13
public theorem g1.chunk_eq : encodeFnSliceChunk g1.slice = g1.chunk := by t_kernel_rfl
arisca_guest_slice g2 := 23, 14, 22, 12, 10, 11, 9, 15, 17, 19, 62, 65, 66
public theorem g2.chunk_eq : encodeFnSliceChunk g2.slice = g2.chunk := by t_kernel_rfl
arisca_guest_slice g3 := 63, 64, 61, 28, 44, 45, 43, 38, 27, 21, 35, 36
public theorem g3.chunk_eq : encodeFnSliceChunk g3.slice = g3.chunk := by t_kernel_rfl
arisca_guest_slice g4 := 46, 60, 50, 59, 58
public theorem g4.chunk_eq : encodeFnSliceChunk g4.slice = g4.chunk := by t_kernel_rfl
arisca_guest_slice g5 := 49, 37, 34, 33, 52, 55, 57
public theorem g5.chunk_eq : encodeFnSliceChunk g5.slice = g5.chunk := by t_kernel_rfl
arisca_guest_slice g6 := 54, 56, 53, 51, 48, 32, 25
public theorem g6.chunk_eq : encodeFnSliceChunk g6.slice = g6.chunk := by t_kernel_rfl
arisca_guest_slice g7 := 26, 47, 42, 31, 41, 30, 40
public theorem g7.chunk_eq : encodeFnSliceChunk g7.slice = g7.chunk := by t_kernel_rfl
arisca_guest_slice g8 := 39, 29, 24, 20, 18, 16, 67, 68
public theorem g8.chunk_eq : encodeFnSliceChunk g8.slice = g8.chunk := by t_kernel_rfl
arisca_guest_slice g9 := 69, 70, 71, 75, 79, 73
public theorem g9.chunk_eq : encodeFnSliceChunk g9.slice = g9.chunk := by t_kernel_rfl
arisca_guest_slice g10 := 74, 72, 76, 78, 77, 80, 81, 83, 92
public theorem g10.chunk_eq : encodeFnSliceChunk g10.slice = g10.chunk := by t_kernel_rfl
arisca_guest_slice g11 := 95, 102, 101, 85, 100, 104, 94, 91, 93, 103
public theorem g11.chunk_eq : encodeFnSliceChunk g11.slice = g11.chunk := by t_kernel_rfl
arisca_guest_slice g12 := 86, 84, 82, 87, 90, 89, 88
public theorem g12.chunk_eq : encodeFnSliceChunk g12.slice = g12.chunk := by t_kernel_rfl
arisca_guest_slice g13 := 97, 96, 98, 99, 105, 108, 107, 106
public theorem g13.chunk_eq : encodeFnSliceChunk g13.slice = g13.chunk := by t_kernel_rfl
arisca_guest_slice g14 := 109, 110, 111, 113, 114, 112, 115, 116, 118, 119, 117, 120, 121
public theorem g14.chunk_eq : encodeFnSliceChunk g14.slice = g14.chunk := by t_kernel_rfl
arisca_guest_slice g15 := 122, 124, 123, 125, 126, 129, 128, 127, 130, 149, 148, 150, 134
public theorem g15.chunk_eq : encodeFnSliceChunk g15.slice = g15.chunk := by t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG0
