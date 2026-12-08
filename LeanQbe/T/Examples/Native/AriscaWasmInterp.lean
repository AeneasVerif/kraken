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
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG00
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG01
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG02
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG03
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG04
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG05
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG06
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG07
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG08
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG09
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG10
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG11
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG12
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG13
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG14
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG15
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG16
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG17
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG18
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG19
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG20
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG21
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG22
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG23
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG24
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG25
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG26
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG27
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG28
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG29
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG30
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG31
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG32
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG33
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG34
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG35
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG36
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG37
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG38
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG39
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG40
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG41
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG42
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG43
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG44
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG45
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH0
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH1
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH2
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceH3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab
meta import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

/-!
# Sharded `InterpRealization` Backing Data (`LeanQbe.T.Examples.Native.AriscaWasmInterp`)

Assembles all `46` guest shards (`SliceG00..G45`, `310` Wasm functions) and `4` host shards
(`SliceH0..H3`, `115` QBE host functions) into `shippedAriscaFlatNat` (`425` functions total),
proved equal to `combineFnSliceChunks 425 (allChunks.map Prod.snd)` in kernel `~26 ms` without
forcing kernel `whnf` across un-materialized PHOAS lowering.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-- Topological index partition matching `AriscaWasmShipped.guestTopoPermIdxs`. -/
@[expose] public def guestSliceIdxs : List (List Nat) :=
  [ SliceG00.idxs
  , SliceG01.idxs
  , SliceG02.idxs
  , SliceG03.idxs
  , SliceG04.idxs
  , SliceG05.idxs
  , SliceG06.idxs
  , SliceG07.idxs
  , SliceG08.idxs
  , SliceG09.idxs
  , SliceG10.idxs
  , SliceG11.idxs
  , SliceG12.idxs
  , SliceG13.idxs
  , SliceG14.idxs
  , SliceG15.idxs
  , SliceG16.idxs
  , SliceG17.idxs
  , SliceG18.idxs
  , SliceG19.idxs
  , SliceG20.idxs
  , SliceG21.idxs
  , SliceG22.idxs
  , SliceG23.idxs
  , SliceG24.idxs
  , SliceG25.idxs
  , SliceG26.idxs
  , SliceG27.idxs
  , SliceG28.idxs
  , SliceG29.idxs
  , SliceG30.idxs
  , SliceG31.idxs
  , SliceG32.idxs
  , SliceG33.idxs
  , SliceG34.idxs
  , SliceG35.idxs
  , SliceG36.idxs
  , SliceG37.idxs
  , SliceG38.idxs
  , SliceG39.idxs
  , SliceG40.idxs
  , SliceG41.idxs
  , SliceG42.idxs
  , SliceG43.idxs
  , SliceG44.idxs
  , SliceG45.idxs ]

/-- Sharded `(slice, chunk)` pairs for the `310` guest functions. -/
@[expose] public noncomputable def guestChunks : List (List Fn × ByteChunk) :=
  [ (SliceG00.slice, SliceG00.chunk)
  , (SliceG01.slice, SliceG01.chunk)
  , (SliceG02.slice, SliceG02.chunk)
  , (SliceG03.slice, SliceG03.chunk)
  , (SliceG04.slice, SliceG04.chunk)
  , (SliceG05.slice, SliceG05.chunk)
  , (SliceG06.slice, SliceG06.chunk)
  , (SliceG07.slice, SliceG07.chunk)
  , (SliceG08.slice, SliceG08.chunk)
  , (SliceG09.slice, SliceG09.chunk)
  , (SliceG10.slice, SliceG10.chunk)
  , (SliceG11.slice, SliceG11.chunk)
  , (SliceG12.slice, SliceG12.chunk)
  , (SliceG13.slice, SliceG13.chunk)
  , (SliceG14.slice, SliceG14.chunk)
  , (SliceG15.slice, SliceG15.chunk)
  , (SliceG16.slice, SliceG16.chunk)
  , (SliceG17.slice, SliceG17.chunk)
  , (SliceG18.slice, SliceG18.chunk)
  , (SliceG19.slice, SliceG19.chunk)
  , (SliceG20.slice, SliceG20.chunk)
  , (SliceG21.slice, SliceG21.chunk)
  , (SliceG22.slice, SliceG22.chunk)
  , (SliceG23.slice, SliceG23.chunk)
  , (SliceG24.slice, SliceG24.chunk)
  , (SliceG25.slice, SliceG25.chunk)
  , (SliceG26.slice, SliceG26.chunk)
  , (SliceG27.slice, SliceG27.chunk)
  , (SliceG28.slice, SliceG28.chunk)
  , (SliceG29.slice, SliceG29.chunk)
  , (SliceG30.slice, SliceG30.chunk)
  , (SliceG31.slice, SliceG31.chunk)
  , (SliceG32.slice, SliceG32.chunk)
  , (SliceG33.slice, SliceG33.chunk)
  , (SliceG34.slice, SliceG34.chunk)
  , (SliceG35.slice, SliceG35.chunk)
  , (SliceG36.slice, SliceG36.chunk)
  , (SliceG37.slice, SliceG37.chunk)
  , (SliceG38.slice, SliceG38.chunk)
  , (SliceG39.slice, SliceG39.chunk)
  , (SliceG40.slice, SliceG40.chunk)
  , (SliceG41.slice, SliceG41.chunk)
  , (SliceG42.slice, SliceG42.chunk)
  , (SliceG43.slice, SliceG43.chunk)
  , (SliceG44.slice, SliceG44.chunk)
  , (SliceG45.slice, SliceG45.chunk) ]

/-- Sharded `(slice, chunk)` pairs for the `115` host functions. -/
@[expose] public noncomputable def hostChunks : List (List Fn × ByteChunk) :=
  [ (SliceH0.slice, SliceH0.chunk)
  , (SliceH1.slice, SliceH1.chunk)
  , (SliceH2.slice, SliceH2.chunk)
  , (SliceH3.slice, SliceH3.chunk) ]

/-- Combined `50`-shard `(slice, chunk)` list for the `425`-fn `shippedAriscaWasmUnit`. -/
@[expose] public noncomputable def allChunks : List (List Fn × ByteChunk) :=
  guestChunks ++ hostChunks

arisca_combine_chunks shippedAriscaFlatNat 425 :=
  SliceG00.chunk, SliceG01.chunk, SliceG02.chunk, SliceG03.chunk, SliceG04.chunk,
  SliceG05.chunk, SliceG06.chunk, SliceG07.chunk, SliceG08.chunk, SliceG09.chunk,
  SliceG10.chunk, SliceG11.chunk, SliceG12.chunk, SliceG13.chunk, SliceG14.chunk,
  SliceG15.chunk, SliceG16.chunk, SliceG17.chunk, SliceG18.chunk, SliceG19.chunk,
  SliceG20.chunk, SliceG21.chunk, SliceG22.chunk, SliceG23.chunk, SliceG24.chunk,
  SliceG25.chunk, SliceG26.chunk, SliceG27.chunk, SliceG28.chunk, SliceG29.chunk,
  SliceG30.chunk, SliceG31.chunk, SliceG32.chunk, SliceG33.chunk, SliceG34.chunk,
  SliceG35.chunk, SliceG36.chunk, SliceG37.chunk, SliceG38.chunk, SliceG39.chunk,
  SliceG40.chunk, SliceG41.chunk, SliceG42.chunk, SliceG43.chunk, SliceG44.chunk,
  SliceG45.chunk, SliceH0.chunk, SliceH1.chunk, SliceH2.chunk, SliceH3.chunk

/-- Kernel-checked equality between `shippedAriscaFlatNat` and `combineFnSliceChunks`. -/
public theorem shippedAriscaFlatNat_eq :
    shippedAriscaFlatNat = combineFnSliceChunks 425 (allChunks.map Prod.snd) := by
  t_kernel_rfl

/-- All `46` guest chunks concatenate to `(guestSliceIdxs.flatten.filterMap ...).map ...`. -/
public theorem guestChunks_flatten :
    (guestChunks.map Prod.fst).flatten =
      (guestSliceIdxs.flatten.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm) := by
  rw [map_filterMap_flatten]
  dsimp only [guestChunks, guestSliceIdxs]
  apply flat_pair_cons (hp := SliceG00.fns_eq)
  apply flat_pair_cons (hp := SliceG01.fns_eq)
  apply flat_pair_cons (hp := SliceG02.fns_eq)
  apply flat_pair_cons (hp := SliceG03.fns_eq)
  apply flat_pair_cons (hp := SliceG04.fns_eq)
  apply flat_pair_cons (hp := SliceG05.fns_eq)
  apply flat_pair_cons (hp := SliceG06.fns_eq)
  apply flat_pair_cons (hp := SliceG07.fns_eq)
  apply flat_pair_cons (hp := SliceG08.fns_eq)
  apply flat_pair_cons (hp := SliceG09.fns_eq)
  apply flat_pair_cons (hp := SliceG10.fns_eq)
  apply flat_pair_cons (hp := SliceG11.fns_eq)
  apply flat_pair_cons (hp := SliceG12.fns_eq)
  apply flat_pair_cons (hp := SliceG13.fns_eq)
  apply flat_pair_cons (hp := SliceG14.fns_eq)
  apply flat_pair_cons (hp := SliceG15.fns_eq)
  apply flat_pair_cons (hp := SliceG16.fns_eq)
  apply flat_pair_cons (hp := SliceG17.fns_eq)
  apply flat_pair_cons (hp := SliceG18.fns_eq)
  apply flat_pair_cons (hp := SliceG19.fns_eq)
  apply flat_pair_cons (hp := SliceG20.fns_eq)
  apply flat_pair_cons (hp := SliceG21.fns_eq)
  apply flat_pair_cons (hp := SliceG22.fns_eq)
  apply flat_pair_cons (hp := SliceG23.fns_eq)
  apply flat_pair_cons (hp := SliceG24.fns_eq)
  apply flat_pair_cons (hp := SliceG25.fns_eq)
  apply flat_pair_cons (hp := SliceG26.fns_eq)
  apply flat_pair_cons (hp := SliceG27.fns_eq)
  apply flat_pair_cons (hp := SliceG28.fns_eq)
  apply flat_pair_cons (hp := SliceG29.fns_eq)
  apply flat_pair_cons (hp := SliceG30.fns_eq)
  apply flat_pair_cons (hp := SliceG31.fns_eq)
  apply flat_pair_cons (hp := SliceG32.fns_eq)
  apply flat_pair_cons (hp := SliceG33.fns_eq)
  apply flat_pair_cons (hp := SliceG34.fns_eq)
  apply flat_pair_cons (hp := SliceG35.fns_eq)
  apply flat_pair_cons (hp := SliceG36.fns_eq)
  apply flat_pair_cons (hp := SliceG37.fns_eq)
  apply flat_pair_cons (hp := SliceG38.fns_eq)
  apply flat_pair_cons (hp := SliceG39.fns_eq)
  apply flat_pair_cons (hp := SliceG40.fns_eq)
  apply flat_pair_cons (hp := SliceG41.fns_eq)
  apply flat_pair_cons (hp := SliceG42.fns_eq)
  apply flat_pair_cons (hp := SliceG43.fns_eq)
  apply flat_pair_cons (hp := SliceG44.fns_eq)
  apply flat_pair_cons (hp := SliceG45.fns_eq)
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
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl
  · exact SliceG00.chunk_eq
  · exact SliceG01.chunk_eq
  · exact SliceG02.chunk_eq
  · exact SliceG03.chunk_eq
  · exact SliceG04.chunk_eq
  · exact SliceG05.chunk_eq
  · exact SliceG06.chunk_eq
  · exact SliceG07.chunk_eq
  · exact SliceG08.chunk_eq
  · exact SliceG09.chunk_eq
  · exact SliceG10.chunk_eq
  · exact SliceG11.chunk_eq
  · exact SliceG12.chunk_eq
  · exact SliceG13.chunk_eq
  · exact SliceG14.chunk_eq
  · exact SliceG15.chunk_eq
  · exact SliceG16.chunk_eq
  · exact SliceG17.chunk_eq
  · exact SliceG18.chunk_eq
  · exact SliceG19.chunk_eq
  · exact SliceG20.chunk_eq
  · exact SliceG21.chunk_eq
  · exact SliceG22.chunk_eq
  · exact SliceG23.chunk_eq
  · exact SliceG24.chunk_eq
  · exact SliceG25.chunk_eq
  · exact SliceG26.chunk_eq
  · exact SliceG27.chunk_eq
  · exact SliceG28.chunk_eq
  · exact SliceG29.chunk_eq
  · exact SliceG30.chunk_eq
  · exact SliceG31.chunk_eq
  · exact SliceG32.chunk_eq
  · exact SliceG33.chunk_eq
  · exact SliceG34.chunk_eq
  · exact SliceG35.chunk_eq
  · exact SliceG36.chunk_eq
  · exact SliceG37.chunk_eq
  · exact SliceG38.chunk_eq
  · exact SliceG39.chunk_eq
  · exact SliceG40.chunk_eq
  · exact SliceG41.chunk_eq
  · exact SliceG42.chunk_eq
  · exact SliceG43.chunk_eq
  · exact SliceG44.chunk_eq
  · exact SliceG45.chunk_eq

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
