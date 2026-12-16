/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3WpElab
public import LeanQbe.T.Det.OpDet
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Native.AriscaCheck
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.InlineDet
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Qbe3WpElab

/-!
# Lightweight `@[qbe_ops_det]` Registry for `cecUnit` and `ariscaUnit` (`BvDecideUnitsDet`)

Arch-free (`0` Amd64/Arm64 imports, `0` Wasm guest imports, `<= std3`) lightweight registry
registering `@[qbe_ops_det]` theorems for:
- `ariscaUnit` (`45` fns)
- `cecUnit` (`520` fns)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.BvDecideUnitsDet

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.CecProc (cecUnit)
open LeanQbe.T.Examples.Native.AriscaCheck (ariscaUnit)

/-- `ariscaUnit.mod` (`45` fns) satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem ariscaUnit_opsDet : ariscaUnit.mod.opsDet = true :=
  Module.opsDet_of_exprOpsDet (fun _ hfn => ariscaUnit.modOk.wf_mem hfn) (by t_kernel_rfl)

/-- `cecUnit.mod` (`520` fns) satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem cecUnit_opsDet : cecUnit.mod.opsDet = true := by
  have hKwf : ∀ fn ∈ LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.fns, fn.Wf := fun fn hfn =>
    LeanQbe.T.Examples.Cec.KissatLink.cecLinked_uninl_moduleOk.wf_mem
      (List.mem_append_left _ (List.mem_append_left _ hfn))
  have hKDet : LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet hKwf (by t_kernel_rfl)
  have hKPlan :
      (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
        LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan).opsDet = true :=
    Module.inlinePlan_opsDet LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan hKwf hKDet
  have hBb : LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinked_moduleOk.wf_mem
        (List.mem_append_left _ (List.mem_append_right _ hfn)))
      (by t_kernel_rfl)
  have hCec : LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinked_moduleOk.wf_mem
        (List.mem_append_right _ hfn))
      (by t_kernel_rfl)
  simp only [cecUnit, LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod,
    LeanQbe.T.Examples.Cec.KissatLink.cecLinkedModOf,
    LeanQbe.T.Examples.Cec.KissatLink.cecKbCoreModOf,
    Module.link, Module.opsDet, List.all_append, Bool.and_eq_true]
  exact ⟨⟨hKPlan, hBb⟩, hCec⟩

#assert_std3 ariscaUnit_opsDet
#assert_std3 cecUnit_opsDet

end LeanQbe.T.Examples.Native.BvDecideUnitsDet
