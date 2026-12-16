/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Qbe3WpElab
public import LeanQbe.T.Det.OpDet
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.AcCrpLia
public import LeanQbe.T.Examples.GrindCheckers.AC.Proc
public import LeanQbe.T.Examples.GrindCheckers.CC.Proc
public import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProofs
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Proofs
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.InlineDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Qbe3WpElab

/-!
# Operational Determinism (`opsDet`) & `ModuleNoStackAlloc` Registry for Production `QbeUnit`s

Arch-free (`0` Amd64/Arm64 imports, `<= std3`) registry providing `*_opsDet` (`U.mod.opsDet = true`)
and `*_noStackAlloc` (`ModuleNoStackAlloc U.mod`) theorems for all `16` production `QbeUnit`s
used by the zero-axiom PHOAS 3-`ByteArray` `Qbe3Wp` trigger:
- Core unheld units (`10`): `lratUnit`, `cecUnit`, `cecFdUnit`, `ariscaUnit`, `checkCoreExtUnit`,
  `acUnit`, `ccUnit`, `lfkDirectFlatUnit`, `curve25519Unit`, `collatzUnit`.
- Read-only Bao1x / hardware-verification units (`6`): `elabAigUnit`, `verilogSpanUnit`,
  `wordAigAllUnit`, `shardCoverUnit`, `mulCutUnit`, `hmacHkdfUnit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.Qbe3WpProdUnitsDet

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.LratBytes (lratUnit)
open LeanQbe.T.Examples.Native.CecProc (cecUnit)
open LeanQbe.T.Examples.Native.CecFrontDoorProc (cecFdUnit cecFdMod cecFdWrapMod cecFdWrap_moduleOk)
open LeanQbe.T.Examples.Native.AriscaCheck (ariscaUnit)
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub (checkCoreExtUnit)
open LeanQbe.T.Examples.GrindCheckers.AC (acUnit)
open LeanQbe.T.Examples.GrindCheckers.CC (ccUnit)
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect (lfkDirectFlatUnit)
open LeanQbe.T.Examples.Native.Curve25519Limbs (curve25519Unit)
open LeanQbe.T.Examples.Native.Collatz (collatzUnit)
open LeanQbe.T.Examples.Cec.ElabAigNative (elabAigUnit)
open LeanQbe.T.Examples.Cec.VerilogSpanNative (verilogSpanUnit)
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative (wordAigAllUnit)
open LeanQbe.T.Examples.Cec.ShardCoverNative (shardCoverUnit)
open LeanQbe.T.Examples.Cec.MulCutNative (mulCutUnit)
open LeanQbe.T.Examples.Crypto.HmacHkdf (hmacHkdfUnit)

private theorem unit_opsDet_of_exprOpsDet (U : QbeUnit) (h : U.mod.exprOpsDet = true) :
    U.mod.opsDet = true :=
  Module.opsDet_of_exprOpsDet (fun _ hfn => U.modOk.wf_mem hfn) h

private theorem list_all_split {α : Type _} (p : α → Bool) (n : Nat) (xs : List α)
    (h1 : (xs.take n).all p = true) (h2 : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, h1, h2]; rfl

/-! ## 1. Core Unheld Production `QbeUnit`s (`10`) -/

/-- `collatzUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem collatzUnit_opsDet : collatzUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet collatzUnit (by t_kernel_rfl)

/-- `collatzUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance collatzUnit_noStackAlloc : ModuleNoStackAlloc collatzUnit.mod :=
  ModuleNoStackAlloc.of_opsDet collatzUnit_opsDet

/-- `curve25519Unit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem curve25519Unit_opsDet : curve25519Unit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet curve25519Unit (by t_kernel_rfl)

/-- `curve25519Unit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance curve25519Unit_noStackAlloc : ModuleNoStackAlloc curve25519Unit.mod :=
  ModuleNoStackAlloc.of_opsDet curve25519Unit_opsDet

/-- `lratUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem lratUnit_opsDet : lratUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet lratUnit (by t_kernel_rfl)

/-- `lratUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance lratUnit_noStackAlloc : ModuleNoStackAlloc lratUnit.mod :=
  ModuleNoStackAlloc.of_opsDet lratUnit_opsDet

/-- `acUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem acUnit_opsDet : acUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet acUnit (by t_kernel_rfl)

/-- `acUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance acUnit_noStackAlloc : ModuleNoStackAlloc acUnit.mod :=
  ModuleNoStackAlloc.of_opsDet acUnit_opsDet

/-- `ccUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem ccUnit_opsDet : ccUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet ccUnit (by t_kernel_rfl)

/-- `ccUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance ccUnit_noStackAlloc : ModuleNoStackAlloc ccUnit.mod :=
  ModuleNoStackAlloc.of_opsDet ccUnit_opsDet

/-- `ariscaUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem ariscaUnit_opsDet : ariscaUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet ariscaUnit (by t_kernel_rfl)

/-- `ariscaUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance ariscaUnit_noStackAlloc : ModuleNoStackAlloc ariscaUnit.mod :=
  ModuleNoStackAlloc.of_opsDet ariscaUnit_opsDet

/-- `cecUnit.mod` (`cecPlanLinkedMod`) satisfies `Module.opsDet = true` (`<= std3`). -/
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

/-- `cecUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public theorem cecUnit_noStackAlloc : ModuleNoStackAlloc cecUnit.mod :=
  ModuleNoStackAlloc.of_opsDet cecUnit_opsDet

/-- `cecFdUnit.mod` (`cecFdMod`) satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem cecFdUnit_opsDet : cecFdUnit.mod.opsDet = true := by
  have hPlan : LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod.opsDet = true :=
    cecUnit_opsDet
  have hPair : LeanQbe.T.Examples.Cec.FrontDoor.Src.Module.cecFrontDoorPairModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn =>
        LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full.cecFrontDoorPair_moduleOk.wf_mem hfn)
      (by t_kernel_rfl)
  have hWrap : cecFdWrapMod.opsDet = true :=
    Module.opsDet_of_exprOpsDet (fun fn hfn => cecFdWrap_moduleOk.wf_mem hfn) (by t_kernel_rfl)
  simp only [cecFdUnit, cecFdMod, LeanQbe.T.Examples.Cec.FrontDoor.Link.cecFrontDoorLinkedMod,
    Module.link, Module.opsDet, List.all_append, Bool.and_eq_true]
  exact ⟨⟨hPlan, hPair⟩, hWrap⟩

/-- `cecFdUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public theorem cecFdUnit_noStackAlloc : ModuleNoStackAlloc cecFdUnit.mod :=
  ModuleNoStackAlloc.of_opsDet cecFdUnit_opsDet

private theorem cce_exprOpsDet0 :
    (checkCoreExtUnit.mod.fns.take 80).all Fn.exprOpsDet = true := by t_kernel_rfl

private theorem cce_exprOpsDet1 :
    ((checkCoreExtUnit.mod.fns.drop 80).take 70).all Fn.exprOpsDet = true := by t_kernel_rfl

private theorem cce_exprOpsDet2 :
    ((checkCoreExtUnit.mod.fns.drop 150).take 60).all Fn.exprOpsDet = true := by t_kernel_rfl

private theorem cce_exprOpsDet3 :
    ((checkCoreExtUnit.mod.fns.drop 210).take 90).all Fn.exprOpsDet = true := by t_kernel_rfl

private theorem cce_exprOpsDet4 :
    (checkCoreExtUnit.mod.fns.drop 300).all Fn.exprOpsDet = true := by t_kernel_rfl

/-- `checkCoreExtUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem checkCoreExtUnit_opsDet : checkCoreExtUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet checkCoreExtUnit
    (list_all_split Fn.exprOpsDet 80 checkCoreExtUnit.mod.fns cce_exprOpsDet0
      (list_all_split Fn.exprOpsDet 70 (checkCoreExtUnit.mod.fns.drop 80) cce_exprOpsDet1 (by
        rw [List.drop_drop]
        exact list_all_split Fn.exprOpsDet 60 (checkCoreExtUnit.mod.fns.drop 150) cce_exprOpsDet2
          (by
            rw [List.drop_drop]
            exact list_all_split Fn.exprOpsDet 90 (checkCoreExtUnit.mod.fns.drop 210)
              cce_exprOpsDet3 (by rw [List.drop_drop]; exact cce_exprOpsDet4)))))

/-- `checkCoreExtUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance checkCoreExtUnit_noStackAlloc : ModuleNoStackAlloc checkCoreExtUnit.mod :=
  ModuleNoStackAlloc.of_opsDet checkCoreExtUnit_opsDet

private theorem lfk_exprOpsDet0 :
    (lfkDirectFlatUnit.mod.fns.take 60).all Fn.exprOpsDet = true := by t_kernel_rfl

private theorem lfk_exprOpsDet1 :
    (lfkDirectFlatUnit.mod.fns.drop 60).all Fn.exprOpsDet = true := by t_kernel_rfl

/-- `lfkDirectFlatUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem lfkDirectFlatUnit_opsDet : lfkDirectFlatUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet lfkDirectFlatUnit
    (list_all_split Fn.exprOpsDet 60 lfkDirectFlatUnit.mod.fns lfk_exprOpsDet0 lfk_exprOpsDet1)

/-- `lfkDirectFlatUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance lfkDirectFlatUnit_noStackAlloc : ModuleNoStackAlloc lfkDirectFlatUnit.mod :=
  ModuleNoStackAlloc.of_opsDet lfkDirectFlatUnit_opsDet

/-! ## 2. Read-Only Hardware / Bao1x Production `QbeUnit`s (`6`) -/

/-- `elabAigUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem elabAigUnit_opsDet : elabAigUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet elabAigUnit (by t_kernel_rfl)

/-- `elabAigUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance elabAigUnit_noStackAlloc : ModuleNoStackAlloc elabAigUnit.mod :=
  ModuleNoStackAlloc.of_opsDet elabAigUnit_opsDet

/-- `verilogSpanUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem verilogSpanUnit_opsDet : verilogSpanUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet verilogSpanUnit (by t_kernel_rfl)

/-- `verilogSpanUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance verilogSpanUnit_noStackAlloc : ModuleNoStackAlloc verilogSpanUnit.mod :=
  ModuleNoStackAlloc.of_opsDet verilogSpanUnit_opsDet

/-- `wordAigAllUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem wordAigAllUnit_opsDet : wordAigAllUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet wordAigAllUnit (by t_kernel_rfl)

/-- `wordAigAllUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance wordAigAllUnit_noStackAlloc : ModuleNoStackAlloc wordAigAllUnit.mod :=
  ModuleNoStackAlloc.of_opsDet wordAigAllUnit_opsDet

/-- `shardCoverUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem shardCoverUnit_opsDet : shardCoverUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet shardCoverUnit (by t_kernel_rfl)

/-- `shardCoverUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance shardCoverUnit_noStackAlloc : ModuleNoStackAlloc shardCoverUnit.mod :=
  ModuleNoStackAlloc.of_opsDet shardCoverUnit_opsDet

/-- `mulCutUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem mulCutUnit_opsDet : mulCutUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet mulCutUnit (by t_kernel_rfl)

/-- `mulCutUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance mulCutUnit_noStackAlloc : ModuleNoStackAlloc mulCutUnit.mod :=
  ModuleNoStackAlloc.of_opsDet mulCutUnit_opsDet

/-- `hmacHkdfUnit.mod` satisfies `Module.opsDet = true` (`<= std3`). -/
@[qbe_ops_det] public theorem hmacHkdfUnit_opsDet : hmacHkdfUnit.mod.opsDet = true :=
  unit_opsDet_of_exprOpsDet hmacHkdfUnit (by t_kernel_rfl)

/-- `hmacHkdfUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance hmacHkdfUnit_noStackAlloc : ModuleNoStackAlloc hmacHkdfUnit.mod :=
  ModuleNoStackAlloc.of_opsDet hmacHkdfUnit_opsDet

/-! ## 3. `<= std3` Axiom Audit Bundle (All `16` Units: `opsDet` + `ModuleNoStackAlloc`) -/

/-- Single batched conjunction covering all `16` production `QbeUnit` `*_opsDet` and
`*_noStackAlloc` theorems for one-pass `#assert_std3` verification. -/
public theorem prodUnitsDet_std3_bundle :
    (collatzUnit.mod.opsDet = true ∧ ModuleNoStackAlloc collatzUnit.mod) ∧
    (curve25519Unit.mod.opsDet = true ∧ ModuleNoStackAlloc curve25519Unit.mod) ∧
    (lratUnit.mod.opsDet = true ∧ ModuleNoStackAlloc lratUnit.mod) ∧
    (acUnit.mod.opsDet = true ∧ ModuleNoStackAlloc acUnit.mod) ∧
    (ccUnit.mod.opsDet = true ∧ ModuleNoStackAlloc ccUnit.mod) ∧
    (ariscaUnit.mod.opsDet = true ∧ ModuleNoStackAlloc ariscaUnit.mod) ∧
    (cecUnit.mod.opsDet = true ∧ ModuleNoStackAlloc cecUnit.mod) ∧
    (cecFdUnit.mod.opsDet = true ∧ ModuleNoStackAlloc cecFdUnit.mod) ∧
    (checkCoreExtUnit.mod.opsDet = true ∧ ModuleNoStackAlloc checkCoreExtUnit.mod) ∧
    (lfkDirectFlatUnit.mod.opsDet = true ∧ ModuleNoStackAlloc lfkDirectFlatUnit.mod) ∧
    (elabAigUnit.mod.opsDet = true ∧ ModuleNoStackAlloc elabAigUnit.mod) ∧
    (verilogSpanUnit.mod.opsDet = true ∧ ModuleNoStackAlloc verilogSpanUnit.mod) ∧
    (wordAigAllUnit.mod.opsDet = true ∧ ModuleNoStackAlloc wordAigAllUnit.mod) ∧
    (shardCoverUnit.mod.opsDet = true ∧ ModuleNoStackAlloc shardCoverUnit.mod) ∧
    (mulCutUnit.mod.opsDet = true ∧ ModuleNoStackAlloc mulCutUnit.mod) ∧
    (hmacHkdfUnit.mod.opsDet = true ∧ ModuleNoStackAlloc hmacHkdfUnit.mod) :=
  ⟨⟨collatzUnit_opsDet, collatzUnit_noStackAlloc⟩,
   ⟨curve25519Unit_opsDet, curve25519Unit_noStackAlloc⟩,
   ⟨lratUnit_opsDet, lratUnit_noStackAlloc⟩,
   ⟨acUnit_opsDet, acUnit_noStackAlloc⟩,
   ⟨ccUnit_opsDet, ccUnit_noStackAlloc⟩,
   ⟨ariscaUnit_opsDet, ariscaUnit_noStackAlloc⟩,
   ⟨cecUnit_opsDet, cecUnit_noStackAlloc⟩,
   ⟨cecFdUnit_opsDet, cecFdUnit_noStackAlloc⟩,
   ⟨checkCoreExtUnit_opsDet, checkCoreExtUnit_noStackAlloc⟩,
   ⟨lfkDirectFlatUnit_opsDet, lfkDirectFlatUnit_noStackAlloc⟩,
   ⟨elabAigUnit_opsDet, elabAigUnit_noStackAlloc⟩,
   ⟨verilogSpanUnit_opsDet, verilogSpanUnit_noStackAlloc⟩,
   ⟨wordAigAllUnit_opsDet, wordAigAllUnit_noStackAlloc⟩,
   ⟨shardCoverUnit_opsDet, shardCoverUnit_noStackAlloc⟩,
   ⟨mulCutUnit_opsDet, mulCutUnit_noStackAlloc⟩,
   ⟨hmacHkdfUnit_opsDet, hmacHkdfUnit_noStackAlloc⟩⟩

#assert_std3 prodUnitsDet_std3_bundle

end LeanQbe.T.Examples.Native.Qbe3WpProdUnitsDet
