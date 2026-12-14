/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Decide
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_decision_variable
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision_level
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide_core
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide

/-!
# Segment Certificate Hub for `Kissat.Src.Decide` (`Proofs.Decide`)

Upward-only hub establishing `specs_nodup`, `specs_noExit`, `specs_sigs`, and
`SegCert deps Src.Decide.fns Spec.Decide.specs`.
Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Decide
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Decide

/-- Downstream callee specification environment required by `Proofs.Decide.cert`. -/
public abbrev deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Limits.specs ++ Spec.Heap.specs ++ Spec.Tiers.specs ++
    [⟨"kissat_assign", [i64, i32, i32], [], assignSpec, true⟩]

public theorem specs_nodup : (Spec.Decide.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Decide.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Decide.specs.map SpecEntry.sig = Src.Decide.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Kissat.Src.Decide` (`5` functions). -/
public theorem cert : SegCert deps Src.Decide.fns Spec.Decide.specs := by
  intro Γ hdeps hrows
  have hF64 : Γ.Sat Spec.Float64.specs := by sat_proj hdeps
  have hLim : Γ.Sat Spec.Limits.specs := by sat_proj hdeps
  have hHp : Γ.Sat Spec.Heap.specs := by sat_proj hdeps
  have hTi : Γ.Sat Spec.Tiers.specs := by sat_proj hdeps
  have hLog10 : Γ.Has "f64u_log10_u64" Spec.Float64.f64uLog10U64Spec :=
    SpecTable.has_at hF64 12 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec := SpecTable.has_at hF64 5 rfl (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    SpecTable.has_at hF64 9 rfl (by xfree)
  have hLcg : Γ.Has "kissat_lcg_next" lcgNextSpec := SpecTable.has_at hLim 10 rfl (by xfree)
  have hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec := SpecTable.has_at hLim 11 rfl (by xfree)
  have hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec := SpecTable.has_at hLim 12 rfl (by xfree)
  have hMode : Γ.Has "kissat_mode_state_init" modeStateInitSpec :=
    SpecTable.has_at hLim 15 rfl (by xfree)
  have hPop : Γ.Has "kissat_pop_heap" Spec.Heap.popHeapSpec :=
    SpecTable.has_at hHp 3 rfl (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" Spec.Tiers.decisionRateInitSpec :=
    SpecTable.has_at hTi 15 rfl (by xfree)
  have hAssign : Γ.Has "kissat_assign" assignSpec :=
    SpecTable.has_at hdeps.right 0 rfl assignSpec_xfree
  have hNext : Γ.Has "kissat_next_decision_variable" nextDecVarSpec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hRandLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hRand : Γ.Has "kissat_next_random_decision" randecVarSpec :=
    SpecTable.has_at hrows 2 rfl (by xfree)
  have hCore : Γ.Has "kissat_decide_core" decideCoreSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  exact ⟨SpecEntry.Impl.of (kissat_next_decision_variable_wp Γ hPop),
         SpecEntry.Impl.of (kissat_next_random_decision_level_wp Γ hMode hGet64 hSet64
           hLog10 hToU64 hMul hLcg),
         SpecEntry.Impl.of (kissat_next_random_decision_wp Γ hRandLvl),
         SpecEntry.Impl.of (kissat_decide_core_wp Γ hRand hNext hAssign),
         SpecEntry.Impl.of (kissat_decide_wp Γ hCore hDrInit),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Decide.fns, Spec.Decide.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
