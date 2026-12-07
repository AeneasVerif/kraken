/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
import LeanQbe.T.FlatLemmas

/-!
# Closed Plan-Linked Bitblast+Kissat Module (`Bitblast.Proofs.FullNvKbMod`)

Cert-free (`0` `Kissat.Build.Inl.*` / `BenchmarkCertKit` / `NvKit` imports) definition and
`ModuleOk` proof for `kbPlanLinkedMod` / `kbPlanLinkedEnv` matching `KLinked.kbMod`, factored out
of `Bitblast.Proofs.FullNvKb` so `fastinterp_bench` stays completely decoupled from heavy `InlSeg`
and non-vacuity kernel witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge

/-- Arch-free closed linked module matching `KLinked.kbMod` when instantiated at
`kissatUnsatPkg`. -/
@[expose] public def kbPlanLinkedMod (pkg : KissatUnsatPkg) : Module :=
  bitblastPlanLinkedModOfPkg pkg fullPlan

/-- Canonical linked environment for `kbPlanLinkedMod pkg`. -/
@[expose] public def kbPlanLinkedEnv (pkg : KissatUnsatPkg) : Env :=
  bitblastLinkedEnvOfPkg pkg

private theorem hDisjBool :
    (kissatModule.fns.map Fn.name).all
      (fun s => !(bitblastModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

private theorem hDisjKissat :
    ∀ s ∈ kissatModule.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name := by
  intro s hs hbb
  have h1 := List.all_eq_true.mp hDisjBool s hs
  rw [List.contains_iff_mem.mpr hbb] at h1
  cases h1

/-- Closed `ModuleOk` for `kbPlanLinkedMod pkg` under `kbPlanLinkedEnv pkg`. -/
public theorem kbPlanLinked_moduleOk (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule) :
    ModuleOk (kbPlanLinkedEnv pkg) (kbPlanLinkedMod pkg) := by
  have hExt : pkg.mod.externs = [] := by rw [hmod]; rfl
  have hEx : pkg.mod.exits = [] := by rw [hmod]; rfl
  have hDisj : ∀ s ∈ pkg.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name := by
    rw [hmod]; exact hDisjKissat
  exact bitblastPlanLinkedEnv_moduleOk pkg fullPlan hEntry hExt hEx hDisj

end LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
