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
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_decision_variable
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision_level
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide_core
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide

/-!
# Segment Certificate Hub for `Kissat.Src.Decide` (`Proofs.Decide`)

Upward-only hub establishing `specs_nodup`, `specs_noExit`, `specs_xfree`, `specs_sigs`,
and `SegCert deps Src.Decide.fns Spec.Decide.specs`.
Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open LeanQbe.T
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

public theorem nextDecVarSpec_xfree : Spec.XFree nextDecVarSpec := by xfree

public theorem randecVarLvlSpec_xfree : Spec.XFree randecVarLvlSpec := by xfree

public theorem randecVarSpec_xfree : Spec.XFree randecVarSpec := by xfree

public theorem decideCoreSpec_xfree : Spec.XFree decideCoreSpec := by xfree

public theorem decideSpec_xfree : Spec.XFree decideSpec := by xfree

public theorem specs_nodup : (Spec.Decide.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : ∀ e ∈ Spec.Decide.specs, e.noExit = true := by
  intro e he
  simp only [Spec.Decide.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem specs_xfree : ∀ e ∈ Spec.Decide.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Decide.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact nextDecVarSpec_xfree
  · exact randecVarLvlSpec_xfree
  · exact randecVarSpec_xfree
  · exact decideCoreSpec_xfree
  · exact decideSpec_xfree

public theorem specs_sigs :
    Spec.Decide.specs.map SpecEntry.sig = Src.Decide.fns.map Fn.sig := rfl

public theorem mem_kissat_next_decision_variable :
    ⟨"kissat_next_decision_variable", [i64], [i64], nextDecVarSpec, true⟩ ∈
      Spec.Decide.specs := by simp [Spec.Decide.specs]

public theorem mem_kissat_next_random_decision_level :
    ⟨"kissat_next_random_decision_level", [i64, i64], [i64], randecVarLvlSpec, true⟩ ∈
      Spec.Decide.specs := by simp [Spec.Decide.specs]

public theorem mem_kissat_next_random_decision :
    ⟨"kissat_next_random_decision", [i64], [i64], randecVarSpec, true⟩ ∈
      Spec.Decide.specs := by simp [Spec.Decide.specs]

public theorem mem_kissat_decide_core :
    ⟨"kissat_decide_core", [i64], [i64], decideCoreSpec, true⟩ ∈
      Spec.Decide.specs := by simp [Spec.Decide.specs]

public theorem mem_kissat_decide :
    ⟨"kissat_decide", [i64], [i64], decideSpec, true⟩ ∈
      Spec.Decide.specs := by simp [Spec.Decide.specs]

public theorem has_kissat_next_decision_variable {Γ : Env} (h : Γ.Sat Spec.Decide.specs) :
    Γ.Has "kissat_next_decision_variable" nextDecVarSpec :=
  Env.Sat.has h mem_kissat_next_decision_variable nextDecVarSpec_xfree

public theorem has_kissat_next_random_decision_level {Γ : Env}
    (h : Γ.Sat Spec.Decide.specs) :
    Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec :=
  Env.Sat.has h mem_kissat_next_random_decision_level randecVarLvlSpec_xfree

public theorem has_kissat_next_random_decision {Γ : Env} (h : Γ.Sat Spec.Decide.specs) :
    Γ.Has "kissat_next_random_decision" randecVarSpec :=
  Env.Sat.has h mem_kissat_next_random_decision randecVarSpec_xfree

public theorem has_kissat_decide_core {Γ : Env} (h : Γ.Sat Spec.Decide.specs) :
    Γ.Has "kissat_decide_core" decideCoreSpec :=
  Env.Sat.has h mem_kissat_decide_core decideCoreSpec_xfree

public theorem has_kissat_decide {Γ : Env} (h : Γ.Sat Spec.Decide.specs) :
    Γ.Has "kissat_decide" decideSpec :=
  Env.Sat.has h mem_kissat_decide decideSpec_xfree

/-- Canonical segment certificate for `Kissat.Src.Decide` (`5` functions). -/
public theorem cert : SegCert deps Src.Decide.fns Spec.Decide.specs := by
  intro Γ hdeps hrows
  have hLog10 : Γ.Has "f64u_log10_u64" f64uLog10U64Spec :=
    hdeps.has (e := ⟨"f64u_log10_u64", [i64], [i64], f64uLog10U64Spec, true⟩)
      (by simp [deps, Spec.Float64.specs]) (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    hdeps.has (e := ⟨"f64u_mul", [i64, i64], [i64], f64uMulSpec, true⟩)
      (by simp [deps, Spec.Float64.specs]) (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec :=
    hdeps.has (e := ⟨"f64u_to_u64", [i64], [i64], f64uToU64Spec, true⟩)
      (by simp [deps, Spec.Float64.specs]) (by xfree)
  have hLcg : Γ.Has "kissat_lcg_next" lcgNextSpec :=
    hdeps.has (e := ⟨"kissat_lcg_next", [i64], [i64], lcgNextSpec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec :=
    hdeps.has (e := ⟨"kissat_ext_get64", [i64, i64], [i64], extGet64Spec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec :=
    hdeps.has (e := ⟨"kissat_ext_set64", [i64, i64, i64], [], extSet64Spec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hMode : Γ.Has "kissat_mode_state_init" modeStateInitSpec :=
    hdeps.has (e := ⟨"kissat_mode_state_init", [i64], [], modeStateInitSpec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hPop : Γ.Has "kissat_pop_heap" popHeapSpec :=
    hdeps.has (e := ⟨"kissat_pop_heap", [i64], [i64], popHeapSpec, true⟩)
      (by simp [deps, Spec.Heap.specs]) (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec :=
    hdeps.has (e := ⟨"kissat_decision_rate_init", [i64], [], decisionRateInitSpec, true⟩)
      (by simp [deps, Spec.Tiers.specs]) (by xfree)
  have hAssign : Γ.Has "kissat_assign" assignSpec :=
    hdeps.has (e := ⟨"kissat_assign", [i64, i32, i32], [], assignSpec, true⟩)
      (by simp [deps]) assignSpec_xfree
  have hNext := has_kissat_next_decision_variable hrows
  have hRandLvl := has_kissat_next_random_decision_level hrows
  have hRand := has_kissat_next_random_decision hrows
  have hCore := has_kissat_decide_core hrows
  exact ⟨SpecEntry.Impl.of (kissat_next_decision_variable_wp Γ hPop),
         SpecEntry.Impl.of (kissat_next_random_decision_level_wp Γ hMode hGet64 hSet64
           hLog10 hToU64 hMul hLcg),
         SpecEntry.Impl.of (kissat_next_random_decision_wp Γ hRandLvl),
         SpecEntry.Impl.of (kissat_decide_core_wp Γ hRand hNext hAssign),
         SpecEntry.Impl.of (kissat_decide_wp Γ hCore hDrInit),
         ⟨⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
