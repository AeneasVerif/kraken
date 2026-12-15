/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks

/-! # Global Metadata, Label Table & Sortedness for Amd64 `NativeAriscaWasm` (`151` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

meta section

open Lean Meta Elab Command LeanQbe.T.AsmV2.ImageCheckElabCore

run_cmd do
  let ns ← getCurrNamespace
  let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
  let mut sketches : Array (Nat × Nat × Array (String × Nat)) := Array.mkEmpty 151
  for j in [:151] do
    let dsE := mkConst (ns ++ Name.mkSimple s!"ds{j}")
    let (items, byteLen, brEnd) ←
      liftTermElabM <| withCurrHeartbeats <| sketchProgram rcE dsE
    let lbls := items.filterMap fun it =>
      if it.kind == 0 then some (it.name, it.pc) else none
    sketches := sketches.push (byteLen, brEnd, lbls)
  let exportsE := mkListExpr (mkConst ``String) [mkStrLit "bv_solve_bytes_arisca_native"]
  discard <| liftTermElabM <| withCurrHeartbeats <|
    emitX64ImgMetaFromSketches (ns ++ `shippedAriscaMeta) sketches exportsE
      (sortSlices := 1) (emitSorted := false)

end

x64_sorted_shard sort0 := shippedAriscaMeta at 0 of 12
x64_sorted_shard sort1 := shippedAriscaMeta at 1 of 12
x64_sorted_shard sort2 := shippedAriscaMeta at 2 of 12
x64_sorted_shard sort3 := shippedAriscaMeta at 3 of 12
x64_sorted_shard sort4 := shippedAriscaMeta at 4 of 12
x64_sorted_shard sort5 := shippedAriscaMeta at 5 of 12
x64_sorted_shard sort6 := shippedAriscaMeta at 6 of 12
x64_sorted_shard sort7 := shippedAriscaMeta at 7 of 12
x64_sorted_shard sort8 := shippedAriscaMeta at 8 of 12
x64_sorted_shard sort9 := shippedAriscaMeta at 9 of 12
x64_sorted_shard sort10 := shippedAriscaMeta at 10 of 12
x64_sorted_shard sort11 := shippedAriscaMeta at 11 of 12

x64_chain_sorted shippedAriscaMetaSorted := shippedAriscaMeta with
  [ sort0, sort1, sort2, sort3, sort4, sort5, sort6, sort7, sort8, sort9, sort10, sort11 ]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
