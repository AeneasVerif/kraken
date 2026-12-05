/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Restart
public import LeanQbe.T.Examples.Kissat.Proofs.Restart.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restarting
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restart
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_switch_search_mode

/-!
# Canonical FrameCalc Segment Certificate for `Kissat.Src.Restart` (`Proofs.Restart`)

Exports `deps`, `specs_{nodup,noExit,xfree,sigs}`, `mem_kissat_*`, `has_kissat_*`,
and `cert : SegCert deps Src.Restart.fns Spec.Restart.specs` (`3/3` functions).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Restart

/-- Canonical upstream dependency table for `Src.Restart.fns`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Limits.specs ++ Spec.Heap.specs ++ Spec.Tiers.specs ++
    Spec.Decide.specs ++ [⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩]

public theorem restartingSpec_xfree : Spec.XFree restartingSpec := by xfree
public theorem restartSpec_xfree : Spec.XFree restartSpec := by xfree
public theorem switchModeSpec_xfree : Spec.XFree switchModeSpec := by xfree

public theorem specs_nodup : (Spec.Restart.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : ∀ e ∈ Spec.Restart.specs, e.noExit = true := by
  intro e he
  simp only [Spec.Restart.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

public theorem specs_xfree : ∀ e ∈ Spec.Restart.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Restart.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact restartingSpec_xfree
  · exact restartSpec_xfree
  · exact switchModeSpec_xfree

public theorem specs_sigs :
    Spec.Restart.specs.map SpecEntry.sig = Src.Restart.fns.map Fn.sig := rfl

public theorem mem_kissat_restarting :
    ⟨"kissat_restarting", [i64], [i64], restartingSpec, true⟩ ∈ Spec.Restart.specs := by
  simp [Spec.Restart.specs]

public theorem mem_kissat_restart :
    ⟨"kissat_restart", [i64], [], restartSpec, true⟩ ∈ Spec.Restart.specs := by
  simp [Spec.Restart.specs]

public theorem mem_kissat_switch_search_mode :
    ⟨"kissat_switch_search_mode", [i64], [], switchModeSpec, true⟩ ∈ Spec.Restart.specs := by
  simp [Spec.Restart.specs]

public theorem has_kissat_restarting {Γ : Env} (h : Γ.Sat Spec.Restart.specs) :
    Γ.Has "kissat_restarting" restartingSpec :=
  h.has mem_kissat_restarting restartingSpec_xfree

public theorem has_kissat_restart {Γ : Env} (h : Γ.Sat Spec.Restart.specs) :
    Γ.Has "kissat_restart" restartSpec :=
  h.has mem_kissat_restart restartSpec_xfree

public theorem has_kissat_switch_search_mode {Γ : Env} (h : Γ.Sat Spec.Restart.specs) :
    Γ.Has "kissat_switch_search_mode" switchModeSpec :=
  h.has mem_kissat_switch_search_mode switchModeSpec_xfree

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Restart` (`3` functions). -/
public theorem cert : SegCert deps Src.Restart.fns Spec.Restart.specs := by
  intro Γ hDeps _
  have hFl : Γ.Sat Spec.Float64.specs := fun _ he => hDeps _ (by simp [deps, he])
  have hLi : Γ.Sat Spec.Limits.specs := fun _ he => hDeps _ (by simp [deps, he])
  have hHe : Γ.Sat Spec.Heap.specs := fun _ he => hDeps _ (by simp [deps, he])
  have hTi : Γ.Sat Spec.Tiers.specs := fun _ he => hDeps _ (by simp [deps, he])
  have hDe : Γ.Sat Spec.Decide.specs := fun _ he => hDeps _ (by simp [deps, he])
  have hBt : Γ.Sat [⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩] :=
    fun _ he => hDeps _ (by simp [deps, he])
  have hSub : Γ.Has "f64u_sub" f64uSubSpec :=
    hFl.has mem_f64u_sub (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    hFl.has mem_f64u_mul (by xfree)
  have hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec :=
    hFl.has mem_f64u_log10_u64 (by xfree)
  have hTo : Γ.Has "f64u_to_u64" f64uToU64Spec :=
    hFl.has mem_f64u_to_u64 (by xfree)
  have hWm4Get : Γ.Has "kissat_get_watermark4" getWatermark4Spec :=
    hFl.has mem_kissat_get_watermark4 (by xfree)
  have hWm4Set : Γ.Has "kissat_set_watermark4" setWatermark4Spec :=
    hFl.has mem_kissat_set_watermark4 (by xfree)
  have hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec :=
    hFl.has mem_kissat_nlogpown (by xfree)
  have hIlog : Γ.Has "kissat_ilog10" ilog10Spec :=
    hLi.has (e := ⟨"kissat_ilog10", [i64], [i64], ilog10Spec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec :=
    hLi.has (e := ⟨"kissat_ext_get64", [i64, i64], [i64], extGet64Spec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec :=
    hLi.has (e := ⟨"kissat_ext_set64", [i64, i64, i64], [], extSet64Spec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hEmaSwap : Γ.Has "kissat_swap_averages" swapAveragesSpec :=
    hLi.has (e := ⟨"kissat_swap_averages", [i64, i64, i64], [], swapAveragesSpec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec :=
    hHe.has mem_kissat_bubble_up (by xfree)
  have hHeapDown : Γ.Has "kissat_bubble_down" bubbleDownSpec :=
    hHe.has mem_kissat_bubble_down (by xfree)
  have hHeapPush : Γ.Has "kissat_push_heap" pushHeapSpec :=
    hHe.has mem_kissat_push_heap (by xfree)
  have hSync : Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec :=
    hTi.has mem_kissat_sync_tier_limits (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec :=
    hTi.has mem_kissat_decision_rate_init (by xfree)
  have hNextDec : Γ.Has "kissat_next_decision_variable" nextDecVarSpec :=
    hDe.has (e := ⟨"kissat_next_decision_variable", [i64], [i64], nextDecVarSpec, true⟩)
      (by simp [Spec.Decide.specs]) (by xfree)
  have hRandLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec :=
    hDe.has (e := ⟨"kissat_next_random_decision_level", [i64, i64], [i64], randecVarLvlSpec, true⟩)
      (by simp [Spec.Decide.specs]) (by xfree)
  have hBack : Γ.Has "kissat_backtrack" backtrackSpec :=
    hBt.has (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩)
      (by simp) backtrackSpec_xfree
  exact
    ⟨ SpecEntry.Impl.of (kissat_restarting_wp Γ hSub hMul hLog hTo)
    , SpecEntry.Impl.of (kissat_restart_wp Γ hRandLvl hNextDec hBack)
    , SpecEntry.Impl.of (kissat_switch_search_mode_wp Γ hWm4Get hWm4Set hHeapUp hHeapDown
        hHeapPush hNlog hTo hSync hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul)
    , trivial ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Restart
