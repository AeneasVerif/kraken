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

/-! # Sharded Guest `InterpRealization` Slice G4 (`48` Fns, `4` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG4

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

@[expose] public def idxs0 : List Nat :=
  [156, 159, 158, 155, 153, 154, 152, 151, 136, 135, 133, 132]

@[expose] public def slice0 : List Fn :=
  [ lowerFn guestWm GuestWmS23.wf_156
  , lowerFn guestWm GuestWmS23.wf_159
  , lowerFn guestWm GuestWmS23.wf_158
  , lowerFn guestWm GuestWmS22.wf_155
  , lowerFn guestWm GuestWmS22.wf_153
  , lowerFn guestWm GuestWmS22.wf_154
  , lowerFn guestWm GuestWmS22.wf_152
  , lowerFn guestWm GuestWmS22.wf_151
  , lowerFn guestWm GuestWmS19.wf_136
  , lowerFn guestWm GuestWmS19.wf_135
  , lowerFn guestWm GuestWmS19.wf_133
  , lowerFn guestWm GuestWmS19.wf_132 ]

arisca_guest_chunk chunk0 :=
  156, 159, 158, 155, 153, 154, 152, 151, 136, 135, 133, 132

public theorem chunk0_eq : encodeFnSliceChunk slice0 = chunk0 := by t_kernel_rfl

public theorem fns0_eq :
    (idxs0.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice0 := by
  dsimp only [idxs0, slice0]
  apply fm_map_cons (x := GuestWmS23.wf_156); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_159); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_158); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_155); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_153); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_154); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_152); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_151); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_136); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_135); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_133); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_132); · t_kernel_rfl
  rfl

@[expose] public def idxs1 : List Nat :=
  [131, 137, 138, 139, 140, 142, 141, 143, 160, 144, 145, 146]

@[expose] public def slice1 : List Fn :=
  [ lowerFn guestWm GuestWmS19.wf_131
  , lowerFn guestWm GuestWmS19.wf_137
  , lowerFn guestWm GuestWmS19.wf_138
  , lowerFn guestWm GuestWmS20.wf_139
  , lowerFn guestWm GuestWmS20.wf_140
  , lowerFn guestWm GuestWmS20.wf_142
  , lowerFn guestWm GuestWmS20.wf_141
  , lowerFn guestWm GuestWmS20.wf_143
  , lowerFn guestWm GuestWmS23.wf_160
  , lowerFn guestWm GuestWmS21.wf_144
  , lowerFn guestWm GuestWmS21.wf_145
  , lowerFn guestWm GuestWmS21.wf_146 ]

arisca_guest_chunk chunk1 :=
  131, 137, 138, 139, 140, 142, 141, 143, 160, 144, 145, 146

public theorem chunk1_eq : encodeFnSliceChunk slice1 = chunk1 := by t_kernel_rfl

public theorem fns1_eq :
    (idxs1.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice1 := by
  dsimp only [idxs1, slice1]
  apply fm_map_cons (x := GuestWmS19.wf_131); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_137); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_138); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_139); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_140); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_142); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_141); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS20.wf_143); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_160); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_144); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_145); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_146); · t_kernel_rfl
  rfl

@[expose] public def idxs2 : List Nat :=
  [147, 157, 297, 168, 167, 194, 218, 189, 219, 228, 263]

@[expose] public def slice2 : List Fn :=
  [ lowerFn guestWm GuestWmS21.wf_147
  , lowerFn guestWm GuestWmS23.wf_157
  , lowerFn guestWm GuestWmS43.wf_297
  , lowerFn guestWm GuestWmS24.wf_168
  , lowerFn guestWm GuestWmS24.wf_167
  , lowerFn guestWm GuestWmS28.wf_194
  , lowerFn guestWm GuestWmS32.wf_218
  , lowerFn guestWm GuestWmS27.wf_189
  , lowerFn guestWm GuestWmS32.wf_219
  , lowerFn guestWm GuestWmS33.wf_228
  , lowerFn guestWm GuestWmS38.wf_263 ]

arisca_guest_chunk chunk2 :=
  147, 157, 297, 168, 167, 194, 218, 189, 219, 228, 263

public theorem chunk2_eq : encodeFnSliceChunk slice2 = chunk2 := by t_kernel_rfl

public theorem fns2_eq :
    (idxs2.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice2 := by
  dsimp only [idxs2, slice2]
  apply fm_map_cons (x := GuestWmS21.wf_147); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS23.wf_157); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS43.wf_297); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_168); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS24.wf_167); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS28.wf_194); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_218); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_189); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS32.wf_219); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_228); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS38.wf_263); · t_kernel_rfl
  rfl

@[expose] public def idxs3 : List Nat :=
  [251, 241, 245, 249, 277, 224, 234, 231, 252, 186, 247, 250, 244]

@[expose] public def slice3 : List Fn :=
  [ lowerFn guestWm GuestWmS36.wf_251
  , lowerFn guestWm GuestWmS35.wf_241
  , lowerFn guestWm GuestWmS35.wf_245
  , lowerFn guestWm GuestWmS36.wf_249
  , lowerFn guestWm GuestWmS40.wf_277
  , lowerFn guestWm GuestWmS33.wf_224
  , lowerFn guestWm GuestWmS34.wf_234
  , lowerFn guestWm GuestWmS34.wf_231
  , lowerFn guestWm GuestWmS36.wf_252
  , lowerFn guestWm GuestWmS27.wf_186
  , lowerFn guestWm GuestWmS36.wf_247
  , lowerFn guestWm GuestWmS36.wf_250
  , lowerFn guestWm GuestWmS35.wf_244 ]

arisca_guest_chunk chunk3 :=
  251, 241, 245, 249, 277, 224, 234, 231, 252, 186, 247, 250, 244

public theorem chunk3_eq : encodeFnSliceChunk slice3 = chunk3 := by t_kernel_rfl

public theorem fns3_eq :
    (idxs3.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice3 := by
  dsimp only [idxs3, slice3]
  apply fm_map_cons (x := GuestWmS36.wf_251); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_241); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_245); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS36.wf_249); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS40.wf_277); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS33.wf_224); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_234); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS34.wf_231); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS36.wf_252); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS27.wf_186); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS36.wf_247); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS36.wf_250); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS35.wf_244); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG4
