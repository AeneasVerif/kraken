/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Layer 2 (`Tc`) Reification Bridge (`Lk3cFullKernelArm64TcFlat`)

Isolated kernel check (`<= 16 GB` RSS, `<= std3`) proving
`lkFkTcArm64FlatFns = (sccOrder lkFkTcEngine_fns).flatten.map reifyFn` and
`lkFkTcArm64BudgetMod_fns_scc_eq : lkFkTcArm64BudgetMod.toModule.fns =
(sccOrder lkFkTcEngine_fns).flatten`, closing the Layer 2 source-to-`BudgetMod` reification link.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcFlat

open LeanQbe.T LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64TcFlat"

public section

private theorem mem_of_nthOpt {α : Type 1} : ∀ {xs : List α} {n : Nat} {x : α},
    nthOpt xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (mem_of_nthOpt h)

private theorem mem_of_mem_flatten_sccOrder {fns : List Fn} {f : Fn}
    (hf : f ∈ (sccOrder fns).flatten) : f ∈ fns := by
  obtain ⟨scc, hscc, hmem⟩ := List.mem_flatten.mp hf
  simp only [sccOrder, List.mem_filterMap] at hscc
  obtain ⟨is, _, his⟩ := hscc
  split at his
  · cases his
  · cases his
    obtain ⟨idx, _, hopt⟩ := List.mem_filterMap.mp hmem
    exact mem_of_nthOpt hopt

theorem lkFkTcArm64FlatFns_eq :
    lkFkTcArm64FlatFns = (sccOrder lkFkTcEngine_fns).flatten.map reifyFn := by
  t_kernel_rfl

/-- Exact Layer 2 source-to-`BudgetMod` equality (`<= std3`): connects `lkFkTcArm64BudgetMod`
directly to the Tarjan-SCC-ordered real Lean 4.38.0 `lkFkTcEngine_fns` source functions. -/
theorem lkFkTcArm64BudgetMod_fns_scc_eq :
    lkFkTcArm64BudgetMod.toModule.fns = (sccOrder lkFkTcEngine_fns).flatten :=
  lkFkTcArm64BudgetMod_fns_flat_eq.trans
    (map_toFn_eq_of_reify_eq
      (fun _ hf => lkFkTcEngine_fns_wf _ (mem_of_mem_flatten_sccOrder hf))
      lkFkTcArm64FlatFns_eq)

end

end LeanQbeTest.T.Lk3cFullKernelArm64TcFlat
