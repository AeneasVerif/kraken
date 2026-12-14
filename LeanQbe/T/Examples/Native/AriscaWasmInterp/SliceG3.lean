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

/-! # Sharded Guest `InterpRealization` Slice G3 (`41` Fns, `4` Sub-Chunks) -/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG3

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Native.AriscaWasmInterp

@[expose] public def idxs0 : List Nat :=
  [86, 84, 82, 87, 90, 89, 88]

@[expose] public def slice0 : List Fn :=
  [ lowerFn guestWm GuestWmS12.wf_86
  , lowerFn guestWm GuestWmS12.wf_84
  , lowerFn guestWm GuestWmS11.wf_82
  , lowerFn guestWm GuestWmS12.wf_87
  , lowerFn guestWm GuestWmS12.wf_90
  , lowerFn guestWm GuestWmS12.wf_89
  , lowerFn guestWm GuestWmS12.wf_88 ]

arisca_guest_chunk chunk0 :=
  86, 84, 82, 87, 90, 89, 88

public theorem chunk0_eq : encodeFnSliceChunk slice0 = chunk0 := by t_kernel_rfl

public theorem fns0_eq :
    (idxs0.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice0 := by
  dsimp only [idxs0, slice0]
  apply fm_map_cons (x := GuestWmS12.wf_86); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_84); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS11.wf_82); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_87); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_90); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_89); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS12.wf_88); · t_kernel_rfl
  rfl

@[expose] public def idxs1 : List Nat :=
  [97, 96, 98, 99, 105, 108, 107, 106]

@[expose] public def slice1 : List Fn :=
  [ lowerFn guestWm GuestWmS13.wf_97
  , lowerFn guestWm GuestWmS13.wf_96
  , lowerFn guestWm GuestWmS13.wf_98
  , lowerFn guestWm GuestWmS14.wf_99
  , lowerFn guestWm GuestWmS14.wf_105
  , lowerFn guestWm GuestWmS15.wf_108
  , lowerFn guestWm GuestWmS15.wf_107
  , lowerFn guestWm GuestWmS14.wf_106 ]

arisca_guest_chunk chunk1 :=
  97, 96, 98, 99, 105, 108, 107, 106

public theorem chunk1_eq : encodeFnSliceChunk slice1 = chunk1 := by t_kernel_rfl

public theorem fns1_eq :
    (idxs1.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice1 := by
  dsimp only [idxs1, slice1]
  apply fm_map_cons (x := GuestWmS13.wf_97); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_96); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS13.wf_98); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_99); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_105); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_108); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_107); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS14.wf_106); · t_kernel_rfl
  rfl

@[expose] public def idxs2 : List Nat :=
  [109, 110, 111, 113, 114, 112, 115, 116, 118, 119, 117, 120, 121]

@[expose] public def slice2 : List Fn :=
  [ lowerFn guestWm GuestWmS15.wf_109
  , lowerFn guestWm GuestWmS15.wf_110
  , lowerFn guestWm GuestWmS15.wf_111
  , lowerFn guestWm GuestWmS15.wf_113
  , lowerFn guestWm GuestWmS15.wf_114
  , lowerFn guestWm GuestWmS15.wf_112
  , lowerFn guestWm GuestWmS16.wf_115
  , lowerFn guestWm GuestWmS16.wf_116
  , lowerFn guestWm GuestWmS16.wf_118
  , lowerFn guestWm GuestWmS16.wf_119
  , lowerFn guestWm GuestWmS16.wf_117
  , lowerFn guestWm GuestWmS16.wf_120
  , lowerFn guestWm GuestWmS16.wf_121 ]

arisca_guest_chunk chunk2 :=
  109, 110, 111, 113, 114, 112, 115, 116, 118, 119, 117, 120, 121

public theorem chunk2_eq : encodeFnSliceChunk slice2 = chunk2 := by t_kernel_rfl

public theorem fns2_eq :
    (idxs2.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice2 := by
  dsimp only [idxs2, slice2]
  apply fm_map_cons (x := GuestWmS15.wf_109); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_110); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_111); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_113); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_114); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS15.wf_112); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_115); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_116); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_118); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_119); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_117); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_120); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS16.wf_121); · t_kernel_rfl
  rfl

@[expose] public def idxs3 : List Nat :=
  [122, 124, 123, 125, 126, 129, 128, 127, 130, 149, 148, 150, 134]

@[expose] public def slice3 : List Fn :=
  [ lowerFn guestWm GuestWmS17.wf_122
  , lowerFn guestWm GuestWmS17.wf_124
  , lowerFn guestWm GuestWmS17.wf_123
  , lowerFn guestWm GuestWmS17.wf_125
  , lowerFn guestWm GuestWmS18.wf_126
  , lowerFn guestWm GuestWmS18.wf_129
  , lowerFn guestWm GuestWmS18.wf_128
  , lowerFn guestWm GuestWmS18.wf_127
  , lowerFn guestWm GuestWmS18.wf_130
  , lowerFn guestWm GuestWmS21.wf_149
  , lowerFn guestWm GuestWmS21.wf_148
  , lowerFn guestWm GuestWmS22.wf_150
  , lowerFn guestWm GuestWmS19.wf_134 ]

arisca_guest_chunk chunk3 :=
  122, 124, 123, 125, 126, 129, 128, 127, 130, 149, 148, 150, 134

public theorem chunk3_eq : encodeFnSliceChunk slice3 = chunk3 := by t_kernel_rfl

public theorem fns3_eq :
    (idxs3.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) = slice3 := by
  dsimp only [idxs3, slice3]
  apply fm_map_cons (x := GuestWmS17.wf_122); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS17.wf_124); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS17.wf_123); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS17.wf_125); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_126); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_129); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_128); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_127); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS18.wf_130); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_149); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS21.wf_148); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS22.wf_150); · t_kernel_rfl
  apply fm_map_cons (x := GuestWmS19.wf_134); · t_kernel_rfl
  rfl

end LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG3
