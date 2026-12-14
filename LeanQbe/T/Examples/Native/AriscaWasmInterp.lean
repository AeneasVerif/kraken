/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Wasm.Lower
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG0
public import LeanQbe.T.Examples.Native.AriscaWasmInterp.SliceG1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab
meta import LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

/-!
# Coalesced `InterpRealization` Backing Data (`LeanQbe.T.Examples.Native.AriscaWasmInterp`)

Assembles both guest shard modules (`SliceG0..G1`, `32` sub-chunks, `310` Wasm functions) and
`4` inline host chunks (`115` QBE host functions) into `shippedAriscaFlatNat` (`425` functions
total), proved equal to `combineFnSliceChunks 425 (allChunks.map Prod.snd)` in kernel without
forcing kernel `whnf` across un-materialized PHOAS lowering.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

universe u v w

/-- One step of `(idxs.filterMap f).map g = slice` without expanding `g`. -/
public theorem fm_map_cons {α : Type u} {β : Type v} {γ : Type w}
    (f : γ → Option α) (g : α → β)
    (i : γ) (is : List γ) (x : α) (xs : List β)
    (hx : f i = some x)
    (hrest : (is.filterMap f).map g = xs) :
    ((i :: is).filterMap f).map g = g x :: xs := by
  simp only [List.filterMap_cons, hx, List.map_cons, hrest]

/-- Map-after-filterMap distributes across `List.flatten`. -/
public theorem map_filterMap_flatten {α : Type u} {β : Type v} {γ : Type w}
    (f : γ → Option α) (g : α → β) :
    ∀ xss : List (List γ),
      (xss.flatten.filterMap f).map g =
        (xss.map (fun xs => (xs.filterMap f).map g)).flatten
  | [] => rfl
  | xs :: xss => by
      simp only [List.flatten_cons, List.filterMap_append, List.map_append, List.map_cons,
        map_filterMap_flatten f g xss]

/-- Step for showing `(ps.map Prod.fst).flatten = (xs.map f).flatten` without `simp`. -/
public theorem flat_pair_cons {α : Type u} {β : Type v} {γ : Type w}
    (p : List α × γ) (ps : List (List α × γ))
    (x : β) (f : β → List α) (xs : List β)
    (hp : p.1 = f x)
    (hrest : (ps.map Prod.fst).flatten = (xs.map f).flatten) :
    ((p :: ps).map Prod.fst).flatten = ((x :: xs).map f).flatten := by
  simp only [List.map_cons, List.flatten_cons, hp, hrest]

/-- Telescope `(xs.drop a).take b ++ xs.drop (a + b) = xs.drop a`. -/
public theorem drop_take_append {α : Type u} (xs : List α) (a b : Nat) :
    (xs.drop a).take b ++ xs.drop (a + b) = xs.drop a := by
  have h := List.take_append_drop b (xs.drop a)
  simpa [List.drop_drop, Nat.add_comm] using h

/-- Chain a contiguous `(xs.drop a).take b` slice ahead of `xs.drop (a + b) = rest`. -/
public theorem drop_take_chain {α : Type u} (xs slice rest : List α) (a b : Nat)
    (h1 : slice = (xs.drop a).take b)
    (h2 : rest = xs.drop (a + b)) :
    slice ++ rest = xs.drop a := by
  rw [h1, h2]
  exact drop_take_append xs a b

arisca_host_chunk hostChunk0 := 0, 30
arisca_host_chunk hostChunk1 := 30, 15
arisca_host_chunk hostChunk2 := 45, 49
arisca_host_chunk hostChunk3 := 94, 0

set_option maxRecDepth 16384 in
private theorem hostChunk0_eq :
    encodeFnSliceChunk ((baNativeHostMod.fns.drop 0).take 30) = hostChunk0 := by t_kernel_rfl

set_option maxRecDepth 16384 in
private theorem hostChunk1_eq :
    encodeFnSliceChunk ((baNativeHostMod.fns.drop 30).take 15) = hostChunk1 := by t_kernel_rfl

set_option maxRecDepth 16384 in
private theorem hostChunk2_eq :
    encodeFnSliceChunk ((baNativeHostMod.fns.drop 45).take 49) = hostChunk2 := by t_kernel_rfl

set_option maxRecDepth 16384 in
private theorem hostChunk3_eq :
    encodeFnSliceChunk (baNativeHostMod.fns.drop 94) = hostChunk3 := by t_kernel_rfl

/-- Topological index partition matching `AriscaWasmShipped.guestTopoPermIdxs`. -/
@[expose] public def guestSliceIdxs : List (List Nat) := [
  SliceG0.g0.idxs, SliceG0.g1.idxs, SliceG0.g2.idxs, SliceG0.g3.idxs, SliceG0.g4.idxs,
  SliceG0.g5.idxs, SliceG0.g6.idxs, SliceG0.g7.idxs, SliceG0.g8.idxs, SliceG0.g9.idxs,
  SliceG0.g10.idxs, SliceG0.g11.idxs, SliceG0.g12.idxs, SliceG0.g13.idxs, SliceG0.g14.idxs,
  SliceG0.g15.idxs, SliceG1.g16.idxs, SliceG1.g17.idxs, SliceG1.g18.idxs, SliceG1.g19.idxs,
  SliceG1.g20.idxs, SliceG1.g21.idxs, SliceG1.g22.idxs, SliceG1.g23.idxs, SliceG1.g24.idxs,
  SliceG1.g25.idxs, SliceG1.g26.idxs, SliceG1.g27.idxs, SliceG1.g28.idxs, SliceG1.g29.idxs,
  SliceG1.g30.idxs, SliceG1.g31.idxs ]

/-- Sharded `(slice, chunk)` pairs for the `310` guest functions. -/
@[expose] public noncomputable def guestChunks : List (List Fn × ByteChunk) :=
  [ (SliceG0.g0.slice, SliceG0.g0.chunk)
  , (SliceG0.g1.slice, SliceG0.g1.chunk)
  , (SliceG0.g2.slice, SliceG0.g2.chunk)
  , (SliceG0.g3.slice, SliceG0.g3.chunk)
  , (SliceG0.g4.slice, SliceG0.g4.chunk)
  , (SliceG0.g5.slice, SliceG0.g5.chunk)
  , (SliceG0.g6.slice, SliceG0.g6.chunk)
  , (SliceG0.g7.slice, SliceG0.g7.chunk)
  , (SliceG0.g8.slice, SliceG0.g8.chunk)
  , (SliceG0.g9.slice, SliceG0.g9.chunk)
  , (SliceG0.g10.slice, SliceG0.g10.chunk)
  , (SliceG0.g11.slice, SliceG0.g11.chunk)
  , (SliceG0.g12.slice, SliceG0.g12.chunk)
  , (SliceG0.g13.slice, SliceG0.g13.chunk)
  , (SliceG0.g14.slice, SliceG0.g14.chunk)
  , (SliceG0.g15.slice, SliceG0.g15.chunk)
  , (SliceG1.g16.slice, SliceG1.g16.chunk)
  , (SliceG1.g17.slice, SliceG1.g17.chunk)
  , (SliceG1.g18.slice, SliceG1.g18.chunk)
  , (SliceG1.g19.slice, SliceG1.g19.chunk)
  , (SliceG1.g20.slice, SliceG1.g20.chunk)
  , (SliceG1.g21.slice, SliceG1.g21.chunk)
  , (SliceG1.g22.slice, SliceG1.g22.chunk)
  , (SliceG1.g23.slice, SliceG1.g23.chunk)
  , (SliceG1.g24.slice, SliceG1.g24.chunk)
  , (SliceG1.g25.slice, SliceG1.g25.chunk)
  , (SliceG1.g26.slice, SliceG1.g26.chunk)
  , (SliceG1.g27.slice, SliceG1.g27.chunk)
  , (SliceG1.g28.slice, SliceG1.g28.chunk)
  , (SliceG1.g29.slice, SliceG1.g29.chunk)
  , (SliceG1.g30.slice, SliceG1.g30.chunk)
  , (SliceG1.g31.slice, SliceG1.g31.chunk) ]

/-- Sharded `(slice, chunk)` pairs for the `115` host functions. -/
@[expose] public noncomputable def hostChunks : List (List Fn × ByteChunk) :=
  [ ((baNativeHostMod.fns.drop 0).take 30, hostChunk0)
  , ((baNativeHostMod.fns.drop 30).take 15, hostChunk1)
  , ((baNativeHostMod.fns.drop 45).take 49, hostChunk2)
  , (baNativeHostMod.fns.drop 94, hostChunk3) ]

/-- Combined `36`-chunk `(slice, chunk)` list for the `425`-fn `shippedAriscaWasmUnit`. -/
@[expose] public noncomputable def allChunks : List (List Fn × ByteChunk) :=
  guestChunks ++ hostChunks

arisca_combine_chunks shippedAriscaFlatNat 425 :=
  SliceG0.g0.chunk, SliceG0.g1.chunk, SliceG0.g2.chunk, SliceG0.g3.chunk, SliceG0.g4.chunk,
  SliceG0.g5.chunk, SliceG0.g6.chunk, SliceG0.g7.chunk, SliceG0.g8.chunk, SliceG0.g9.chunk,
  SliceG0.g10.chunk, SliceG0.g11.chunk, SliceG0.g12.chunk, SliceG0.g13.chunk, SliceG0.g14.chunk,
  SliceG0.g15.chunk, SliceG1.g16.chunk, SliceG1.g17.chunk, SliceG1.g18.chunk, SliceG1.g19.chunk,
  SliceG1.g20.chunk, SliceG1.g21.chunk, SliceG1.g22.chunk, SliceG1.g23.chunk, SliceG1.g24.chunk,
  SliceG1.g25.chunk, SliceG1.g26.chunk, SliceG1.g27.chunk, SliceG1.g28.chunk, SliceG1.g29.chunk,
  SliceG1.g30.chunk, SliceG1.g31.chunk, hostChunk0, hostChunk1, hostChunk2, hostChunk3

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
  apply flat_pair_cons (hp := SliceG0.g0.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g1.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g2.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g3.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g4.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g5.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g6.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g7.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g8.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g9.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g10.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g11.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g12.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g13.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g14.fns_eq)
  apply flat_pair_cons (hp := SliceG0.g15.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g16.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g17.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g18.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g19.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g20.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g21.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g22.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g23.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g24.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g25.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g26.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g27.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g28.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g29.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g30.fns_eq)
  apply flat_pair_cons (hp := SliceG1.g31.fns_eq)
  rfl

/-- All `4` host chunks concatenate to `baNativeHostMod.fns`. -/
public theorem hostChunks_flatten :
    (hostChunks.map Prod.fst).flatten = baNativeHostMod.fns := by
  have hTail : baNativeHostMod.fns.drop 94 = baNativeHostMod.fns.drop 94 := rfl
  have hAt45 : (baNativeHostMod.fns.drop 45).take 49 ++ baNativeHostMod.fns.drop 94 =
      baNativeHostMod.fns.drop 45 :=
    drop_take_chain _ _ _ 45 49 rfl hTail
  have hAt30 : (baNativeHostMod.fns.drop 30).take 15 ++
      ((baNativeHostMod.fns.drop 45).take 49 ++ baNativeHostMod.fns.drop 94) =
      baNativeHostMod.fns.drop 30 :=
    drop_take_chain _ _ _ 30 15 rfl hAt45
  have hAt0 : (baNativeHostMod.fns.drop 0).take 30 ++
      ((baNativeHostMod.fns.drop 30).take 15 ++
        ((baNativeHostMod.fns.drop 45).take 49 ++ baNativeHostMod.fns.drop 94)) =
      baNativeHostMod.fns.drop 0 :=
    drop_take_chain _ _ _ 0 30 rfl hAt30
  dsimp only [hostChunks]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact hAt0

private theorem forall_mem_cons {α : Type 1} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ h => exact hxs y h

private theorem guestChunks_slices :
    ∀ p ∈ guestChunks, encodeFnSliceChunk p.1 = p.2 :=
  forall_mem_cons SliceG0.g0.chunk_eq <|
  forall_mem_cons SliceG0.g1.chunk_eq <|
  forall_mem_cons SliceG0.g2.chunk_eq <|
  forall_mem_cons SliceG0.g3.chunk_eq <|
  forall_mem_cons SliceG0.g4.chunk_eq <|
  forall_mem_cons SliceG0.g5.chunk_eq <|
  forall_mem_cons SliceG0.g6.chunk_eq <|
  forall_mem_cons SliceG0.g7.chunk_eq <|
  forall_mem_cons SliceG0.g8.chunk_eq <|
  forall_mem_cons SliceG0.g9.chunk_eq <|
  forall_mem_cons SliceG0.g10.chunk_eq <|
  forall_mem_cons SliceG0.g11.chunk_eq <|
  forall_mem_cons SliceG0.g12.chunk_eq <|
  forall_mem_cons SliceG0.g13.chunk_eq <|
  forall_mem_cons SliceG0.g14.chunk_eq <|
  forall_mem_cons SliceG0.g15.chunk_eq <|
  forall_mem_cons SliceG1.g16.chunk_eq <|
  forall_mem_cons SliceG1.g17.chunk_eq <|
  forall_mem_cons SliceG1.g18.chunk_eq <|
  forall_mem_cons SliceG1.g19.chunk_eq <|
  forall_mem_cons SliceG1.g20.chunk_eq <|
  forall_mem_cons SliceG1.g21.chunk_eq <|
  forall_mem_cons SliceG1.g22.chunk_eq <|
  forall_mem_cons SliceG1.g23.chunk_eq <|
  forall_mem_cons SliceG1.g24.chunk_eq <|
  forall_mem_cons SliceG1.g25.chunk_eq <|
  forall_mem_cons SliceG1.g26.chunk_eq <|
  forall_mem_cons SliceG1.g27.chunk_eq <|
  forall_mem_cons SliceG1.g28.chunk_eq <|
  forall_mem_cons SliceG1.g29.chunk_eq <|
  forall_mem_cons SliceG1.g30.chunk_eq <|
  forall_mem_cons SliceG1.g31.chunk_eq <|
  fun _ h => nomatch h

private theorem hostChunks_slices :
    ∀ p ∈ hostChunks, encodeFnSliceChunk p.1 = p.2 :=
  forall_mem_cons hostChunk0_eq <|
  forall_mem_cons hostChunk1_eq <|
  forall_mem_cons hostChunk2_eq <|
  forall_mem_cons hostChunk3_eq <|
  fun _ h => nomatch h

/-- Every `(slice, chunk)` shard satisfies `encodeFnSliceChunk slice = chunk`. -/
public theorem allChunks_slices :
    ∀ p ∈ allChunks, encodeFnSliceChunk p.1 = p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hg | hh
  · exact guestChunks_slices p hg
  · exact hostChunks_slices p hh

end LeanQbe.T.Examples.Native.AriscaWasmInterp
