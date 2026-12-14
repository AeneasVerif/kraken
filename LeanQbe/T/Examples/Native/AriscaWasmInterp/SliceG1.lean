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

/-! # Coalesced Guest `InterpRealization` Shard `SliceG1` (`162` Fns, `16` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 16384

public section

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG1

open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

arisca_guest_slice g16 := 156, 159, 158, 155, 153, 154, 152, 151, 136, 135, 133, 132
public theorem g16.chunk_eq : encodeFnSliceChunk g16.slice = g16.chunk := by t_kernel_rfl
arisca_guest_slice g17 := 131, 137, 138, 139, 140, 142, 141, 143, 160, 144, 145, 146
public theorem g17.chunk_eq : encodeFnSliceChunk g17.slice = g17.chunk := by t_kernel_rfl
arisca_guest_slice g18 := 147, 157, 297, 168, 167, 194, 218, 189, 219, 228, 263
public theorem g18.chunk_eq : encodeFnSliceChunk g18.slice = g18.chunk := by t_kernel_rfl
arisca_guest_slice g19 := 251, 241, 245, 249, 277, 224, 234, 231, 252, 186, 247, 250, 244
public theorem g19.chunk_eq : encodeFnSliceChunk g19.slice = g19.chunk := by t_kernel_rfl
arisca_guest_slice g20 := 248, 246, 243, 239, 240, 236, 242, 238
public theorem g20.chunk_eq : encodeFnSliceChunk g20.slice = g20.chunk := by t_kernel_rfl
arisca_guest_slice g21 := 237, 235, 233, 230, 232, 229, 223, 221, 227, 259, 256, 255, 254
public theorem g21.chunk_eq : encodeFnSliceChunk g21.slice = g21.chunk := by t_kernel_rfl
arisca_guest_slice g22 := 226, 258, 257, 198, 203, 253, 225, 222, 217, 213, 276, 275, 274
public theorem g22.chunk_eq : encodeFnSliceChunk g22.slice = g22.chunk := by t_kernel_rfl
arisca_guest_slice g23 := 272, 273, 271, 270, 266, 262, 269, 267, 268, 265, 261
public theorem g23.chunk_eq : encodeFnSliceChunk g23.slice = g23.chunk := by t_kernel_rfl
arisca_guest_slice g24 := 173, 190, 175, 197, 196, 188, 195, 182, 220, 215, 214, 208, 204
public theorem g24.chunk_eq : encodeFnSliceChunk g24.slice = g24.chunk := by t_kernel_rfl
arisca_guest_slice g25 := 212, 211, 210, 209, 207, 205, 206, 202, 201, 193, 192
public theorem g25.chunk_eq : encodeFnSliceChunk g25.slice = g25.chunk := by t_kernel_rfl
arisca_guest_slice g26 := 200, 199, 191, 187
public theorem g26.chunk_eq : encodeFnSliceChunk g26.slice = g26.chunk := by t_kernel_rfl
arisca_guest_slice g27 := 174, 264, 260, 176
public theorem g27.chunk_eq : encodeFnSliceChunk g27.slice = g27.chunk := by t_kernel_rfl
arisca_guest_slice g28 := 304, 166, 165, 178, 171, 181, 184, 185, 183, 180, 179, 172
public theorem g28.chunk_eq : encodeFnSliceChunk g28.slice = g28.chunk := by t_kernel_rfl
arisca_guest_slice g29 := 164, 177, 169, 170, 163
public theorem g29.chunk_eq : encodeFnSliceChunk g29.slice = g29.chunk := by t_kernel_rfl
arisca_guest_slice g30 := 162, 161, 216, 280, 281, 279, 278, 283, 287
public theorem g30.chunk_eq : encodeFnSliceChunk g30.slice = g30.chunk := by t_kernel_rfl
arisca_guest_slice g31 := 288, 285, 284, 282, 286, 296, 305, 307, 308, 309, 306
public theorem g31.chunk_eq : encodeFnSliceChunk g31.slice = g31.chunk := by t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG1
