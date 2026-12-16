/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Bitblast.Src.Split
import BvDecideQbe.CecInterp.InlFull
import BvDecideQbe.CecInterp.SliceG0
import BvDecideQbe.CecInterp.SliceG1
import BvDecideQbe.CecInterp.SliceG2
import BvDecideQbe.CecInterp.SliceG3
import LeanQbe.T.FlatLemmas
import BvDecideQbe.CecInterp.Elab
meta import Lean
meta import BvDecideQbe.InterpFast
meta import BvDecideQbe.CecInterp.Elab
meta import BvDecideQbe.CecInterp.SliceG0
meta import BvDecideQbe.CecInterp.SliceG1
meta import BvDecideQbe.CecInterp.SliceG2
meta import BvDecideQbe.CecInterp.SliceG3
meta import LeanQbe.T.Examples.Bitblast.Src.Split
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc

/-!
# Sharded Pre-Materialized `InterpRealization` for `bvSolveBufUnit` (`BvDecideQbe.BvSolveInterp`)

Reuses all `12` Kissat + Bitblast Core `ByteChunk` shards (`SliceG0..SliceG3`, `chunk00..chunk11`,
`481` functions) verbatim from `BvDecideQbe.CecInterp`, materializes only the `2`-function tail
`[bvSolveBytesFn, bvSolveBufFn]`, and registers `@[expose, interp_realization] bvSolveInterpRealLit
: InterpRealization bvSolveBufUnit` so `LeanQbe.Attest.runExec` / `probeExec` on `.interpOnly` /
portable hosts reads a literal `Nat` in `O(1)`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536

namespace BvDecideQbe.BvSolveInterp

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open BvDecideQbe.CecInterp
open BvDecideQbe.CecInterp.InlFull

private def sliceTail : List Fn :=
  [bvSolveBytesFn, bvSolveBufFn]

meta section
open Lean Elab Command

run_cmd do
  let bc := encodeFnSliceChunk [bvSolveBytesFn, bvSolveBufFn]
  let valE := mkApp2 (mkConst ``ByteChunk.mk) (mkRawNatLit bc.len) (mkRawNatLit bc.val)
  let fullNm := (← getCurrNamespace) ++ `chunkTail
  liftCoreM do
    addDecl (.defnDecl {
      name := fullNm
      levelParams := []
      type := mkConst ``ByteChunk
      value := valE
      hints := .abbrev
      safety := .safe
    }) (forceExpose := true)
    modifyEnv (Lean.addNoncomputable · fullNm)
end

private theorem chunkTail_eq : encodeFnSliceChunk sliceTail = chunkTail := by
  t_kernel_rfl

/-- Combined `13`-slice `(slice, chunk)` list for the `483`-fn `bvSolveBufUnit`. -/
private noncomputable def allChunks : List (List Fn × ByteChunk) :=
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
  , (sliceTail, chunkTail) ]

cec_combine_chunks bvSolveFlatNat 483 :=
  SliceG0.chunk00, SliceG0.chunk01, SliceG0.chunk02, SliceG0.chunk03,
  SliceG1.chunk04, SliceG1.chunk05, SliceG1.chunk06,
  SliceG2.chunk07, SliceG2.chunk08, SliceG2.chunk09,
  SliceG3.chunk10, SliceG3.chunk11, chunkTail

private theorem bvSolveInterp_hpart :
    (allChunks.map Prod.fst).flatten = bvSolveBufUnit.mod.fns := by
  have hK : [ slice00, slice01, slice02, slice03, slice04, slice05, slice06
            , slice07, slice08, slice09 ].flatten =
      (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan fullPlan).fns :=
    kissatSlices_flatten.trans Inl.Full.inlFns_eq.symm
  have hB : slice10 ++ slice11 = bbCoreFns :=
    List.take_append_drop 32 bbCoreModule.fns
  have hBb : LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns =
      bbCoreFns ++ [bvSolveBytesFn] := bitblastFns_split
  change (slice00 ++ (slice01 ++ (slice02 ++ (slice03 ++ (slice04 ++
      (slice05 ++ (slice06 ++ (slice07 ++ (slice08 ++ (slice09 ++
        (slice10 ++ (slice11 ++ (sliceTail ++ []))))))))))))) =
    ((LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan fullPlan).fns ++
      LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns) ++ [bvSolveBufFn]
  have hK' : slice00 ++ (slice01 ++ (slice02 ++ (slice03 ++ (slice04 ++
      (slice05 ++ (slice06 ++ (slice07 ++ (slice08 ++ (slice09 ++ []))))))))) =
      (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan fullPlan).fns := hK
  rw [List.append_nil] at hK'
  rw [hBb, List.append_nil]
  have hTail : sliceTail = [bvSolveBytesFn] ++ [bvSolveBufFn] := rfl
  rw [hTail, ← List.append_assoc slice10 slice11 ([bvSolveBytesFn] ++ [bvSolveBufFn]), hB]
  simp only [← hK', List.append_assoc]

private theorem bvSolveInterp_hslices :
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
  · exact chunkTail_eq

private theorem bvSolveInterp_hflat :
    bvSolveFlatNat =
      combineFnSliceChunks bvSolveBufUnit.mod.fns.length (allChunks.map Prod.snd) := by
  rw [bvSolveBufUnit_fns_length]
  t_kernel_rfl

public theorem bvSolveInterpRealLit_refines :
    ∃ fm, decodeFlatModule bvSolveFlatNat = some fm ∧ fm.Refines bvSolveBufUnit.mod :=
  (bvSolveBufInterpRealizationOfChunks bvSolveFlatNat allChunks
    bvSolveInterp_hpart bvSolveInterp_hslices bvSolveInterp_hflat).refines

/-- Pre-materialized `@[interp_realization]` for the `483`-fn `bvSolveBufUnit` (`<= std3`),
registered after `NativeBvSolveProc.bvSolveBufInterpRealization` with slim public imports (`0`
public `Kissat.Build.Inl.*` / `SliceG*` imports) so `runExec` / `probeExec` selects it
automatically on `.interpOnly` / portable hosts. -/
@[expose, interp_realization] public noncomputable def bvSolveInterpRealLit :
    InterpRealization bvSolveBufUnit where
  flatNat := bvSolveFlatNat
  noExterns := bvSolveBufUnit_externs
  refines := bvSolveInterpRealLit_refines

end BvDecideQbe.BvSolveInterp
