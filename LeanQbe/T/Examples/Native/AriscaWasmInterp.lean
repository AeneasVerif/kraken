/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.Base
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG0
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG1
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG2
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG3
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG4
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG5
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG6
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG7
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH0
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH1
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH2
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab
meta import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

/-!
# Sharded `InterpRealization` Backing Data (`LeanQbe.T.Examples.Native.AriscaWasmInterp`)

Assembles all `8` guest shard modules (`SliceG0..G7`, `32` sub-chunks, `310` Wasm functions)
and `4` host shards (`SliceH0..H3`, `115` QBE host functions) into `shippedAriscaFlatNat`
(`425` functions total), proved equal to `combineFnSliceChunks 425 (allChunks.map Prod.snd)`
in kernel `~26 ms` without forcing kernel `whnf` across un-materialized PHOAS lowering.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-- Topological index partition matching `AriscaWasmShipped.guestTopoPermIdxs`. -/
@[expose] public def guestSliceIdxs : List (List Nat) :=
  [ SliceG0.idxs0, SliceG0.idxs1, SliceG0.idxs2, SliceG0.idxs3, SliceG1.idxs0, SliceG1.idxs1,
    SliceG1.idxs2, SliceG1.idxs3, SliceG2.idxs0, SliceG2.idxs1, SliceG2.idxs2, SliceG2.idxs3,
    SliceG3.idxs0, SliceG3.idxs1, SliceG3.idxs2, SliceG3.idxs3, SliceG4.idxs0, SliceG4.idxs1,
    SliceG4.idxs2, SliceG4.idxs3, SliceG5.idxs0, SliceG5.idxs1, SliceG5.idxs2, SliceG5.idxs3,
    SliceG6.idxs0, SliceG6.idxs1, SliceG6.idxs2, SliceG6.idxs3, SliceG7.idxs0, SliceG7.idxs1,
    SliceG7.idxs2, SliceG7.idxs3 ]

/-- Sharded `(slice, chunk)` pairs for the `310` guest functions. -/
@[expose] public noncomputable def guestChunks : List (List Fn × ByteChunk) :=
  [ (SliceG0.slice0, SliceG0.chunk0)
  , (SliceG0.slice1, SliceG0.chunk1)
  , (SliceG0.slice2, SliceG0.chunk2)
  , (SliceG0.slice3, SliceG0.chunk3)
  , (SliceG1.slice0, SliceG1.chunk0)
  , (SliceG1.slice1, SliceG1.chunk1)
  , (SliceG1.slice2, SliceG1.chunk2)
  , (SliceG1.slice3, SliceG1.chunk3)
  , (SliceG2.slice0, SliceG2.chunk0)
  , (SliceG2.slice1, SliceG2.chunk1)
  , (SliceG2.slice2, SliceG2.chunk2)
  , (SliceG2.slice3, SliceG2.chunk3)
  , (SliceG3.slice0, SliceG3.chunk0)
  , (SliceG3.slice1, SliceG3.chunk1)
  , (SliceG3.slice2, SliceG3.chunk2)
  , (SliceG3.slice3, SliceG3.chunk3)
  , (SliceG4.slice0, SliceG4.chunk0)
  , (SliceG4.slice1, SliceG4.chunk1)
  , (SliceG4.slice2, SliceG4.chunk2)
  , (SliceG4.slice3, SliceG4.chunk3)
  , (SliceG5.slice0, SliceG5.chunk0)
  , (SliceG5.slice1, SliceG5.chunk1)
  , (SliceG5.slice2, SliceG5.chunk2)
  , (SliceG5.slice3, SliceG5.chunk3)
  , (SliceG6.slice0, SliceG6.chunk0)
  , (SliceG6.slice1, SliceG6.chunk1)
  , (SliceG6.slice2, SliceG6.chunk2)
  , (SliceG6.slice3, SliceG6.chunk3)
  , (SliceG7.slice0, SliceG7.chunk0)
  , (SliceG7.slice1, SliceG7.chunk1)
  , (SliceG7.slice2, SliceG7.chunk2)
  , (SliceG7.slice3, SliceG7.chunk3) ]

/-- Sharded `(slice, chunk)` pairs for the `115` host functions. -/
@[expose] public noncomputable def hostChunks : List (List Fn × ByteChunk) :=
  [ (SliceH0.slice, SliceH0.chunk)
  , (SliceH1.slice, SliceH1.chunk)
  , (SliceH2.slice, SliceH2.chunk)
  , (SliceH3.slice, SliceH3.chunk) ]

/-- Combined `36`-chunk `(slice, chunk)` list for the `425`-fn `shippedAriscaWasmUnit`. -/
@[expose] public noncomputable def allChunks : List (List Fn × ByteChunk) :=
  guestChunks ++ hostChunks

arisca_combine_chunks shippedAriscaFlatNat 425 :=
  SliceG0.chunk0, SliceG0.chunk1, SliceG0.chunk2, SliceG0.chunk3, SliceG1.chunk0,
  SliceG1.chunk1, SliceG1.chunk2, SliceG1.chunk3, SliceG2.chunk0, SliceG2.chunk1,
  SliceG2.chunk2, SliceG2.chunk3, SliceG3.chunk0, SliceG3.chunk1, SliceG3.chunk2,
  SliceG3.chunk3, SliceG4.chunk0, SliceG4.chunk1, SliceG4.chunk2, SliceG4.chunk3,
  SliceG5.chunk0, SliceG5.chunk1, SliceG5.chunk2, SliceG5.chunk3, SliceG6.chunk0,
  SliceG6.chunk1, SliceG6.chunk2, SliceG6.chunk3, SliceG7.chunk0, SliceG7.chunk1,
  SliceG7.chunk2, SliceG7.chunk3, SliceH0.chunk, SliceH1.chunk, SliceH2.chunk, SliceH3.chunk

/-- Kernel-checked equality between `shippedAriscaFlatNat` and `combineFnSliceChunks`. -/
public theorem shippedAriscaFlatNat_eq :
    shippedAriscaFlatNat = combineFnSliceChunks 425 (allChunks.map Prod.snd) := by
  t_kernel_rfl

/-- All guest sub-chunks concatenate to `(guestSliceIdxs.flatten.filterMap ...).map ...`. -/
public theorem guestChunks_flatten :
    (guestChunks.map Prod.fst).flatten =
      (guestSliceIdxs.flatten.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) := by
  rw [map_filterMap_flatten]
  dsimp only [guestChunks, guestSliceIdxs]
  apply flat_pair_cons (hp := SliceG0.fns0_eq)
  apply flat_pair_cons (hp := SliceG0.fns1_eq)
  apply flat_pair_cons (hp := SliceG0.fns2_eq)
  apply flat_pair_cons (hp := SliceG0.fns3_eq)
  apply flat_pair_cons (hp := SliceG1.fns0_eq)
  apply flat_pair_cons (hp := SliceG1.fns1_eq)
  apply flat_pair_cons (hp := SliceG1.fns2_eq)
  apply flat_pair_cons (hp := SliceG1.fns3_eq)
  apply flat_pair_cons (hp := SliceG2.fns0_eq)
  apply flat_pair_cons (hp := SliceG2.fns1_eq)
  apply flat_pair_cons (hp := SliceG2.fns2_eq)
  apply flat_pair_cons (hp := SliceG2.fns3_eq)
  apply flat_pair_cons (hp := SliceG3.fns0_eq)
  apply flat_pair_cons (hp := SliceG3.fns1_eq)
  apply flat_pair_cons (hp := SliceG3.fns2_eq)
  apply flat_pair_cons (hp := SliceG3.fns3_eq)
  apply flat_pair_cons (hp := SliceG4.fns0_eq)
  apply flat_pair_cons (hp := SliceG4.fns1_eq)
  apply flat_pair_cons (hp := SliceG4.fns2_eq)
  apply flat_pair_cons (hp := SliceG4.fns3_eq)
  apply flat_pair_cons (hp := SliceG5.fns0_eq)
  apply flat_pair_cons (hp := SliceG5.fns1_eq)
  apply flat_pair_cons (hp := SliceG5.fns2_eq)
  apply flat_pair_cons (hp := SliceG5.fns3_eq)
  apply flat_pair_cons (hp := SliceG6.fns0_eq)
  apply flat_pair_cons (hp := SliceG6.fns1_eq)
  apply flat_pair_cons (hp := SliceG6.fns2_eq)
  apply flat_pair_cons (hp := SliceG6.fns3_eq)
  apply flat_pair_cons (hp := SliceG7.fns0_eq)
  apply flat_pair_cons (hp := SliceG7.fns1_eq)
  apply flat_pair_cons (hp := SliceG7.fns2_eq)
  apply flat_pair_cons (hp := SliceG7.fns3_eq)
  rfl

/-- All `4` host chunks concatenate to `baNativeHostMod.fns`. -/
public theorem hostChunks_flatten :
    (hostChunks.map Prod.fst).flatten = baNativeHostMod.fns := by
  have hTail : SliceH3.slice = baNativeHostMod.fns.drop 94 := rfl
  have hAt45 : SliceH2.slice ++ SliceH3.slice =
      baNativeHostMod.fns.drop 45 :=
    drop_take_chain _ _ _ 45 49 rfl hTail
  have hAt30 : SliceH1.slice ++ (SliceH2.slice ++ SliceH3.slice) =
      baNativeHostMod.fns.drop 30 :=
    drop_take_chain _ _ _ 30 15 rfl hAt45
  have hAt0 : SliceH0.slice ++ (SliceH1.slice ++ (SliceH2.slice ++ SliceH3.slice)) =
      baNativeHostMod.fns.drop 0 :=
    drop_take_chain _ _ _ 0 30 rfl hAt30
  dsimp only [hostChunks]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact hAt0

private theorem guestChunks_slices :
    ∀ p ∈ guestChunks, encodeFnSliceChunk p.1 = p.2 := by
  intro p hp
  dsimp only [guestChunks] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact SliceG0.chunk0_eq
  · exact SliceG0.chunk1_eq
  · exact SliceG0.chunk2_eq
  · exact SliceG0.chunk3_eq
  · exact SliceG1.chunk0_eq
  · exact SliceG1.chunk1_eq
  · exact SliceG1.chunk2_eq
  · exact SliceG1.chunk3_eq
  · exact SliceG2.chunk0_eq
  · exact SliceG2.chunk1_eq
  · exact SliceG2.chunk2_eq
  · exact SliceG2.chunk3_eq
  · exact SliceG3.chunk0_eq
  · exact SliceG3.chunk1_eq
  · exact SliceG3.chunk2_eq
  · exact SliceG3.chunk3_eq
  · exact SliceG4.chunk0_eq
  · exact SliceG4.chunk1_eq
  · exact SliceG4.chunk2_eq
  · exact SliceG4.chunk3_eq
  · exact SliceG5.chunk0_eq
  · exact SliceG5.chunk1_eq
  · exact SliceG5.chunk2_eq
  · exact SliceG5.chunk3_eq
  · exact SliceG6.chunk0_eq
  · exact SliceG6.chunk1_eq
  · exact SliceG6.chunk2_eq
  · exact SliceG6.chunk3_eq
  · exact SliceG7.chunk0_eq
  · exact SliceG7.chunk1_eq
  · exact SliceG7.chunk2_eq
  · exact SliceG7.chunk3_eq

private theorem hostChunks_slices :
    ∀ p ∈ hostChunks, encodeFnSliceChunk p.1 = p.2 := by
  intro p hp
  dsimp only [hostChunks] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact SliceH0.chunk_eq
  · exact SliceH1.chunk_eq
  · exact SliceH2.chunk_eq
  · exact SliceH3.chunk_eq

/-- Every `(slice, chunk)` shard satisfies `encodeFnSliceChunk slice = chunk`. -/
public theorem allChunks_slices :
    ∀ p ∈ allChunks, encodeFnSliceChunk p.1 = p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hg | hh
  · exact guestChunks_slices p hg
  · exact hostChunks_slices p hh

end LeanQbe.T.Examples.Native.AriscaWasmInterp
