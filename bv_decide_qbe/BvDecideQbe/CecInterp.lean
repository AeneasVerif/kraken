/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Examples.Native.CecProc
public import BvDecideQbe.CecInterp.InlFull
public import BvDecideQbe.CecInterp.SliceG0
public import BvDecideQbe.CecInterp.SliceG1
public import BvDecideQbe.CecInterp.SliceG2
public import BvDecideQbe.CecInterp.SliceG3
import LeanQbe.T.FlatLemmas
import BvDecideQbe.CecInterp.Elab
meta import BvDecideQbe.CecInterp.Elab

/-!
# Sharded Pre-Materialized `InterpRealization` for `cecUnit` (`BvDecideQbe.CecInterp`)

Assembles all `13` slice chunks across `4` balanced shard modules (`SliceG0..SliceG3`, `520`
functions total = `418` plan-inlined Kissat + `63` `bbCoreModule` + `39` `cecCoreModule`) into
`cecFlatNat` and registers `@[expose, interp_realization] cecInterpRealLit : InterpRealization
cecUnit` via `CecProc.cecInterpRealizationOfChunks` so `LeanQbe.Attest.runExec` / `probeExec`
reads a literal `Nat` in `O(1)` without kernel `whnf` re-reduction of `cecPlanLinkedMod`.
-/

set_option autoImplicit false

namespace BvDecideQbe.CecInterp

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.CecProc
open BvDecideQbe.CecInterp.InlFull

/-- Combined `13`-slice `(slice, chunk)` list for the `520`-fn `cecUnit`. -/
@[expose] public noncomputable def allChunks : List (List Fn × ByteChunk) :=
  [ (slice00, SliceG0.chunk00)
  , (slice01, SliceG0.chunk01)
  , (slice02, SliceG0.chunk02)
  , (slice03, SliceG0.chunk03)
  , (slice04, SliceG1.chunk04)
  , (slice05, SliceG1.chunk05)
  , (slice06, SliceG1.chunk06)
  , (slice07, SliceG2.chunk07)
  , (slice08, SliceG2.chunk08)
  , (slice09, SliceG2.chunk09)
  , (slice10, SliceG3.chunk10)
  , (slice11, SliceG3.chunk11)
  , (slice12, SliceG3.chunk12) ]

cec_combine_chunks cecFlatNat 520 :=
  SliceG0.chunk00, SliceG0.chunk01, SliceG0.chunk02, SliceG0.chunk03,
  SliceG1.chunk04, SliceG1.chunk05, SliceG1.chunk06,
  SliceG2.chunk07, SliceG2.chunk08, SliceG2.chunk09,
  SliceG3.chunk10, SliceG3.chunk11, SliceG3.chunk12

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
  · exact SliceG0.chunk00_eq
  · exact SliceG0.chunk01_eq
  · exact SliceG0.chunk02_eq
  · exact SliceG0.chunk03_eq
  · exact SliceG1.chunk04_eq
  · exact SliceG1.chunk05_eq
  · exact SliceG1.chunk06_eq
  · exact SliceG2.chunk07_eq
  · exact SliceG2.chunk08_eq
  · exact SliceG2.chunk09_eq
  · exact SliceG3.chunk10_eq
  · exact SliceG3.chunk11_eq
  · exact SliceG3.chunk12_eq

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
