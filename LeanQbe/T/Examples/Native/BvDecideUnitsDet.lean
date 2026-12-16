/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3WpElab
public import LeanQbe.T.Det.OpDet
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
import LeanQbe.T.Wasm.LowerOpsDet
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.InlineDet
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Qbe3WpElab

/-!
# Lightweight `@[qbe_ops_det]` Registry for `bv_decide_qbe` Units (`BvDecideUnitsDet`)

Arch-free (`0` Amd64/Arm64 imports, `<= std3`) lightweight registry registering `@[qbe_ops_det]`
theorems for the `3` `QbeUnit`s used by `bv_decide_qbe`:
- `ariscaUnit` (`45` fns)
- `cecUnit` (`520` fns)
- `shippedAriscaWasmUnit` (`425` fns: `310` C++20 Wasm guest via `Wasm.lowerModule_opsDet_mem` +
  `115` bitblast/ARiSCA host, zero kernel reduction of the `310`-fn Wasm guest)

Also defines the monomorphic constant `shippedAriscaWasmMod := shippedAriscaWasmUnit.mod` so the
in-kernel PHOAS JIT bridge shares a single cache key across all files.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.BvDecideUnitsDet

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native
open LeanQbe.T.Examples.Native.CecProc (cecUnit)
open LeanQbe.T.Examples.Native.AriscaCheck (ariscaUnit)
open LeanQbe.T.Examples.Native.AriscaWasm (ariscaWasmUnit)
open LeanQbe.T.Examples.Native.AriscaWasmShipped
  (shippedAriscaWasmUnit shippedAriscaWasmGuestPkg guestTopoOrigMod guestTopoOrigMod_sub)
open LeanQbe.T.Examples.Arisca.Build.GuestWm (guestWm)
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver (baNativeHostMod baNativeHostMod_wf)
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative (baClosedMod)

/-- Canonical monomorphic `Module` constant for `shippedAriscaWasmUnit.mod` (`425` fns). -/
@[expose] public def shippedAriscaWasmMod : Module :=
  shippedAriscaWasmUnit.mod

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

private theorem baNativeHostMod_opsDet : baNativeHostMod.opsDet = true :=
  Module.opsDet_of_exprOpsDet baNativeHostMod_wf (by t_kernel_rfl)

/-- `shippedAriscaWasmUnit.mod` (`425` fns) satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det shippedAriscaWasmUnit]
public theorem shippedAriscaWasmUnit_opsDet : shippedAriscaWasmMod.opsDet = true := by
  have hGuest : guestTopoOrigMod.opsDet = true :=
    List.all_eq_true.mpr fun fn hfn =>
      lowerModule_opsDet_mem guestWm fn (guestTopoOrigMod_sub fn hfn)
  have hHost : baNativeHostMod.opsDet = true := baNativeHostMod_opsDet
  change (guestTopoOrigMod.fns ++ baNativeHostMod.fns).all Fn.opsDet = true
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨hGuest, hHost⟩

/-- `shippedAriscaWasmUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance shippedAriscaWasmUnit_noStackAlloc :
    ModuleNoStackAlloc shippedAriscaWasmUnit.mod :=
  ModuleNoStackAlloc.of_opsDet shippedAriscaWasmUnit_opsDet

#assert_std3 ariscaUnit_opsDet
#assert_std3 cecUnit_opsDet
#assert_std3 shippedAriscaWasmUnit_opsDet
#assert_std3 shippedAriscaWasmUnit_noStackAlloc

end LeanQbe.T.Examples.Native.BvDecideUnitsDet
