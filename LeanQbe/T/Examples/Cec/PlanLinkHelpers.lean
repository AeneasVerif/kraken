/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Cec.KissatLink
import LeanQbe.T.FlatLemmas

/-!
# Shared Linking Helpers over `cecPlanLinkedMod` (`Cec.PlanLinkHelpers`)

Factors the repeated `ofTable_elim_nodup`, `cecPlanLinkedMod_fns_length`, single-extern
`cec_check_bytes` linking (`ModuleOk.link`), and `Env.linkUnion_noExit` scaffolding shared across
`Cec/{FrontDoor,FrontDoor19,Bmc}/Link.lean`, `Cec/HybLink.lean`, and `Cec/HybLinkedPlanBridge.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.PlanLinkHelpers

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec.Driver (cecCheckBytesSpec)
open LeanQbe.T.Examples.Cec.Proofs.Full (cecCheckBytesFn)
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan

/-- Eliminate `Env.ofTable tbl` at a unique entry `e ∈ tbl` whose table names are duplicate-free. -/
theorem ofTable_elim_nodup {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (Env.ofTable_cons_self _ _ _ _ _ _).mp h
    · have hne : a.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      exact ih hmem hnd.2 ((Env.ofTable_cons_ne hne _ _ _ _).mp h)

/-- Base function count of `cecPlanLinkedMod` (`418` Kissat + `63` Bitblast + `39` CEC Core). -/
theorem cecPlanLinkedMod_fns_length : cecPlanLinkedMod.fns.length = 520 := by
  have hInlLen : (kissatModule.inlinePlan fullPlan).fns.length = kissatModule.fns.length := by
    have hs := congrArg List.length (Module.inlinePlan_sigs kissatModule fullPlan)
    simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil,
      List.length_map] at hs
    exact hs
  have hK : kissatModule.fns.length = 418 := by t_kernel_rfl
  have hB : LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.length = 63 := rfl
  have hC : LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns.length = 39 := rfl
  simp only [cecPlanLinkedMod, cecLinkedModOf, cecKbCoreModOf, Module.link, List.length_append,
    hInlLen, hK, hB, hC]

/-- Link any front-end module `M` whose sole extern is `cec_check_bytes` (declared in `tbl`)
onto `cecPlanLinkedMod`, yielding `ModuleOk (Env.linkUnion ...) (cecPlanLinkedMod.link M)`. -/
theorem cecPlanLinked_link_cecCheckBytes_ok
    {M : Module} {tbl : List SpecEntry}
    (hM : ModuleOk (Env.ofTable tbl) M)
    (hExt : M.externs = [⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩])
    (hEx : M.exits = [])
    (hDisjBool : (M.fns.map Fn.name).all (fun s => !cecPlanLinkedMod.names.elem s) = true)
    (hNodup : (tbl.map SpecEntry.name).Nodup)
    (hRow : ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cecCheckBytesSpec, true⟩ ∈ tbl) :
    ModuleOk (Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv M (Env.ofTable tbl))
      (cecPlanLinkedMod.link M) := by
  refine ModuleOk.link cecPlanLinked_moduleOk hM rfl hEx ?_ ?_ ?_
  · intro s hs hmem
    have hall := List.all_eq_true.mp hDisjBool s hs
    have hel : cecPlanLinkedMod.names.elem s = true := List.elem_eq_true_of_mem hmem
    rw [hel] at hall
    cases hall
  · intro s hs
    rw [hExt, List.map_cons, List.map_nil] at hs
    rcases List.mem_singleton.mp hs with rfl
    have hmem := cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)
    change cecCheckBytesFn.sig ∈ cecPlanLinkedMod.sigs
    exact List.mem_append_left _ (List.mem_map_of_mem hmem)
  · intro e he xs m Q X h
    rw [hExt] at he
    rcases List.mem_singleton.mp he with rfl
    have heff := ofTable_elim_nodup hRow hNodup h
    exact cecLinkedEnvOf_cecCheckBytesSpec (kissatModule.inlinePlan fullPlan) heff

/-- Exit-insensitivity of `Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv M (Env.ofTable tbl)`
whenever every row of `tbl` has `noExit = true`. -/
theorem cecPlanLinked_link_noExit {M : Module} {tbl : List SpecEntry}
    (hNoExit : tbl.all (fun e => e.noExit) = true) :
    ∀ f as bs xs m Q X X',
      Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv M (Env.ofTable tbl) f as bs xs m Q X →
      Env.linkUnion cecPlanLinkedMod cecPlanLinkedEnv M (Env.ofTable tbl) f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ =>
      cecLinkedEnvOf_noExit (kissatModule.inlinePlan fullPlan) f as bs xs m Q X X')
    (fun f as bs xs m Q X X' _ =>
      Env.ofTable_noExit (fun e he => List.all_eq_true.mp hNoExit e he) f as bs xs m Q X X')

end LeanQbe.T.Examples.Cec.PlanLinkHelpers
