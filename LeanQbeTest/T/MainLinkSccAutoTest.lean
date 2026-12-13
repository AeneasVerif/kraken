/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Scc
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Arch-Free Unit & Axiom-Audit Suite for `MainLinkSccAuto` (`MainLinkSccAutoTest`)

Strictly arch-free leaf test (`0` `public import`, `0` Amd64/Arm64 imports, `<= std3`):
1. Loads the out-of-order 6-function mini-kernel SCC (`lookup_const`, `fact_rec`, 3-fn
   `whnf ↔ infer ↔ defeq`, `check_expr`) via `cpp0_file! (wf := true, cyclic := true)` and
   verifies Tarjan `sccOrder` condensation & `partitionSccs` classification.
2. Verifies `tightExtMinEntry`, `mergeBudgetModules`, `sccOrderModule`, and `collectModuleTables`.
3. `#assert_std3` axiom audit on all core `MainLinkSccAuto` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.MainLinkSccAutoTest

open LeanQbe.T LeanQbe.T.LinkRec
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

-- Arch-isolation guard: zero Amd64 or Arm64 imports
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "MainLinkSccAutoTest leaked arch imports: {arch.toList}"

/-! ## 1. `cpp0_file! (wf := true, cyclic := true)` & Tarjan SCC Partitioning -/

cpp0_file! (wf := true, cyclic := true) mini_lk "LeanQbeTest/T/main_link_scc_auto_mini_lk.cpp"

private def miniLkCleanMod : Module :=
  { fns := mini_lk_fns, externs := [], exits := [] }

theorem miniLkCleanMod_cyclic_props :
    miniLkCleanMod.checkAcyclic = false ∧
    LinkRec.checkCyclic miniLkCleanMod = true ∧
    checkModuleSccOrder miniLkCleanMod (sccOrder miniLkCleanMod.fns) = true :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

private def miniLkPart : List SccKind := partitionSccs miniLkCleanMod

private def partSummary (ps : List SccKind) : List (Bool × List Sym) :=
  ps.map fun k => (k.isAcyc, k.fns.map Fn.name)

theorem miniLkPart_counts :
    miniLkPart.length = 4 ∧
    (miniLkPart.filter (·.isAcyc)).length = 2 ∧
    (miniLkPart.filter fun s => !s.isAcyc).length = 2 :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

theorem miniLkPart_shape :
    ((partSummary miniLkPart).any fun (isA, nms) => isA && nms == ["lookup_const"]) = true ∧
    ((partSummary miniLkPart).any fun (isA, nms) => !isA && nms == ["fact_rec"]) = true ∧
    ((partSummary miniLkPart).any fun (isA, nms) =>
      !isA && nms.length == 3 &&
      nms.contains "whnf" && nms.contains "infer" && nms.contains "defeq") = true ∧
    (partSummary miniLkPart).getLast? = some (true, ["check_expr"]) :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

theorem miniLk_sccOrderModule_ok :
    (sccOrderModule miniLkCleanMod).fns.length = 6 ∧
    LinkRec.checkCyclic (sccOrderModule miniLkCleanMod) = true :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

/-! ## 2. `tightExtMinEntry` & `mergeBudgetModules` Unit Checks -/

private def sigA : SigEntry := ("a", [i64], [i64])
private def sigB : SigEntry := ("b", [i64], [i64])
private def sigRec : SigEntry := ("rec_fn", [i64], [i64])

theorem tightExtMinEntry_checks :
    tightExtMinEntry 32 8 [sigRec] [(sigA, 24), (sigB, 80)] [sigRec, sigA, sigB] = some 120 ∧
    tightExtMinEntry 32 8 [sigRec] [(sigA, 24)] [sigRec] = some 40 ∧
    tightExtMinEntry 32 8 [sigRec] [(sigA, 24)] [sigB] = none :=
  ⟨rfl, rfl, rfl⟩

private def dummyFn (nm : Sym) : Fn := ⟨nm, [i64], [i64], fun _ _ _ => .hlt⟩

private def bmX : BudgetModule :=
  { fns := [⟨dummyFn "f", 40, 88⟩, ⟨dummyFn "g", 56, 72⟩] }
private def bmA : BudgetModule :=
  { fns := [⟨dummyFn "f", 48, 64⟩, ⟨dummyFn "g", 32, 96⟩] }
private def bmBad : BudgetModule :=
  { fns := [⟨dummyFn "f", 48, 64⟩, ⟨dummyFn "h", 32, 96⟩] }

theorem mergeBudgetModules_checks :
    (match mergeBudgetModules bmX bmA with
      | .ok m => m.fns.map (fun b => (b.toFn.name, b.maxFrame, b.minEntry)) ==
          [("f", 48, 88), ("g", 56, 96)]
      | .error _ => false) = true ∧
    (mergeBudgetModules bmX bmBad).isOk = false :=
  ⟨rfl, rfl⟩

/-! ## 3. Strict `<= std3` Axiom Audit -/

#assert_std3 LeanQbe.T.tightExtMinEntry_checkBudgetCallees
#assert_std3 LeanQbe.T.computeBudgetFnTables_spec
#assert_std3 LeanQbe.T.computeSccBudgetsTables_spec
#assert_std3 LeanQbe.T.autoBudgetModuleTables_toModule
#assert_std3 LeanQbe.T.mergeBudgetModules_toModule
#assert_std3 LeanQbe.T.autoSccChunksTables_sound
#assert_std3 LeanQbe.T.autoSccChunksTables_partition_tight
#assert_std3 LeanQbe.T.autoSccChunksTables_link_fnSpec
#assert_std3 LeanQbe.T.autoSccChunksTables_link_linked
#assert_std3 LeanQbe.T.autoSccChunksTables_link_host
#assert_std3 LeanQbe.T.autoSccChunksTables_link_host_nil
#assert_std3 LeanQbe.T.autoSccChunksTables_link_host_clean
#assert_std3 LeanQbe.T.AutoLinkedSccTables.fnSpec_host_nil
#assert_std3 LeanQbeTest.T.MainLinkSccAutoTest.mini_lk_fns_wf
#assert_std3 LeanQbeTest.T.MainLinkSccAutoTest.miniLkCleanMod_cyclic_props
#assert_std3 LeanQbeTest.T.MainLinkSccAutoTest.miniLkPart_counts
#assert_std3 LeanQbeTest.T.MainLinkSccAutoTest.miniLkPart_shape
#assert_std3 LeanQbeTest.T.MainLinkSccAutoTest.miniLk_sccOrderModule_ok

end LeanQbeTest.T.MainLinkSccAutoTest
