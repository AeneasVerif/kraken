/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Examples.Native.CecProc
public import BvDecideQbe.CecInterp.InlFull
public import BvDecideQbe.CecInterp.Slice00
public import BvDecideQbe.CecInterp.Slice01
public import BvDecideQbe.CecInterp.Slice02
public import BvDecideQbe.CecInterp.Slice03
public import BvDecideQbe.CecInterp.Slice04
public import BvDecideQbe.CecInterp.Slice05
public import BvDecideQbe.CecInterp.Slice06
public import BvDecideQbe.CecInterp.Slice07
public import BvDecideQbe.CecInterp.Slice08
public import BvDecideQbe.CecInterp.Slice09
public import BvDecideQbe.CecInterp.Slice10
public import BvDecideQbe.CecInterp.Slice11
public import BvDecideQbe.CecInterp.Slice12
import LeanQbe.T.FlatLemmas
import BvDecideQbe.CecInterp.Elab
meta import BvDecideQbe.CecInterp.Elab

/-!
# Sharded Pre-Materialized `InterpRealization` for `cecUnit` (`BvDecideQbe.CecInterp`)

Assembles all `13` shards (`Slice00..Slice12`, `520` functions total = `418` plan-inlined Kissat +
`63` `bbCoreModule` + `39` `cecCoreModule`) into `cecFlatNat` and registers
`@[expose, interp_realization] cecInterpRealLit : InterpRealization cecUnit` via
`CecProc.cecInterpRealizationOfChunks` so `LeanQbe.Attest.runExec` / `probeExec` reads a literal
`Nat` in `O(1)` without kernel `whnf` re-reduction of `cecPlanLinkedMod`.
-/

set_option autoImplicit false

namespace BvDecideQbe.CecInterp

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.CecProc
open BvDecideQbe.CecInterp.InlFull

/-- Combined `13`-shard `(slice, chunk)` list for the `520`-fn `cecUnit`. -/
@[expose] public noncomputable def allChunks : List (List Fn × ByteChunk) :=
  [ (slice00, Slice00.chunk)
  , (slice01, Slice01.chunk)
  , (slice02, Slice02.chunk)
  , (slice03, Slice03.chunk)
  , (slice04, Slice04.chunk)
  , (slice05, Slice05.chunk)
  , (slice06, Slice06.chunk)
  , (slice07, Slice07.chunk)
  , (slice08, Slice08.chunk)
  , (slice09, Slice09.chunk)
  , (slice10, Slice10.chunk)
  , (slice11, Slice11.chunk)
  , (slice12, Slice12.chunk) ]

cec_combine_chunks cecFlatNat 520 :=
  Slice00.chunk, Slice01.chunk, Slice02.chunk, Slice03.chunk, Slice04.chunk,
  Slice05.chunk, Slice06.chunk, Slice07.chunk, Slice08.chunk, Slice09.chunk,
  Slice10.chunk, Slice11.chunk, Slice12.chunk

public theorem cecUnit_fns_length : cecUnit.mod.fns.length = 520 := by
  rw [← slices_flatten]
  t_kernel_rfl

public theorem cecInterp_hpart :
    (allChunks.map Prod.fst).flatten = cecUnit.mod.fns := by
  change allSlicesList.flatten = cecUnit.mod.fns
  exact slices_flatten

public theorem cecInterp_hslices :
    ∀ p ∈ allChunks, encodeFnSliceChunk p.1 = p.2 := by
  intro p hp
  dsimp only [allChunks] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Slice00.chunk_eq
  · exact Slice01.chunk_eq
  · exact Slice02.chunk_eq
  · exact Slice03.chunk_eq
  · exact Slice04.chunk_eq
  · exact Slice05.chunk_eq
  · exact Slice06.chunk_eq
  · exact Slice07.chunk_eq
  · exact Slice08.chunk_eq
  · exact Slice09.chunk_eq
  · exact Slice10.chunk_eq
  · exact Slice11.chunk_eq
  · exact Slice12.chunk_eq

public theorem cecInterp_hflat :
    cecFlatNat = combineFnSliceChunks cecUnit.mod.fns.length (allChunks.map Prod.snd) := by
  rw [cecUnit_fns_length]
  t_kernel_rfl

/-- Pre-materialized `@[interp_realization]` for the `520`-fn `cecUnit` (`<= std3`), registered
after `CecProc.cecInterpRealization` so `runExec` selects it automatically. -/
@[expose, interp_realization] public noncomputable def cecInterpRealLit :
    InterpRealization cecUnit :=
  cecInterpRealizationOfChunks cecFlatNat allChunks
    cecInterp_hpart cecInterp_hslices cecInterp_hflat

end BvDecideQbe.CecInterp
