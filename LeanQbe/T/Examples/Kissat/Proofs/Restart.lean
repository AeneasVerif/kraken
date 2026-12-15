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
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restarting
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restart
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_switch_search_mode

/-!
# Canonical FrameCalc Segment Certificate for `Kissat.Src.Restart` (`Proofs.Restart`)

Exports `deps`, `specs_{nodup,noExit,sigs}`, `subsysCert`, and
`cert : SegCert deps Src.Restart.fns Spec.Restart.specs` (`3/3` functions).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Restart

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proofs.Lib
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

public theorem specs_nodup : (Spec.Restart.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Restart.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Restart.specs.map SpecEntry.sig = Src.Restart.fns.map Fn.sig := rfl

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Restart` (`3` functions). -/
public theorem cert : SegCert deps Src.Restart.fns Spec.Restart.specs := by
  intro Γ hDeps _
  have hFl : Γ.Sat Spec.Float64.specs := by sat_proj hDeps
  have hLi : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hHe : Γ.Sat Spec.Heap.specs := by sat_proj hDeps
  have hTi : Γ.Sat Spec.Tiers.specs := by sat_proj hDeps
  have hDe : Γ.Sat Spec.Decide.specs := by sat_proj hDeps
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec := SpecTable.has_at hFl 4 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec := SpecTable.has_at hFl 5 rfl (by xfree)
  have hLog : Γ.Has "f64u_log10_u64" Spec.Float64.f64uLog10U64Spec :=
    SpecTable.has_at hFl 12 rfl (by xfree)
  have hTo : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec := SpecTable.has_at hFl 9 rfl (by xfree)
  have hWm4Get : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hFl 14 rfl (by xfree)
  have hWm4Set : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hFl 15 rfl (by xfree)
  have hNlog : Γ.Has "kissat_nlogpown" Spec.Float64.kissatNlogpownSpec :=
    SpecTable.has_at hFl 13 rfl (by xfree)
  have hIlog : Γ.Has "kissat_ilog10" ilog10Spec := SpecTable.has_at hLi 1 rfl (by xfree)
  have hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec := SpecTable.has_at hLi 11 rfl (by xfree)
  have hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec := SpecTable.has_at hLi 12 rfl (by xfree)
  have hEmaSwap : Γ.Has "kissat_swap_averages" swapAveragesSpec :=
    SpecTable.has_at hLi 16 rfl (by xfree)
  have hHeapUp : Γ.Has "kissat_bubble_up" Spec.Heap.bubbleUpSpec :=
    SpecTable.has_at hHe 0 rfl (by xfree)
  have hHeapDown : Γ.Has "kissat_bubble_down" Spec.Heap.bubbleDownSpec :=
    SpecTable.has_at hHe 1 rfl (fun _ _ _ _ _ h => h)
  have hHeapPush := SpecTable.has_at hHe 2 rfl (fun _ _ _ _ _ h => h)
  have hSync : Γ.Has "kissat_sync_tier_limits" Spec.Tiers.syncTierLimitsSpec :=
    SpecTable.has_at hTi 3 rfl (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" Spec.Tiers.decisionRateInitSpec :=
    SpecTable.has_at hTi 15 rfl (by xfree)
  have hNextDec : Γ.Has "kissat_next_decision_variable" nextDecVarSpec :=
    SpecTable.has_at hDe 0 rfl (by xfree)
  have hRandLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec :=
    SpecTable.has_at hDe 1 rfl (by xfree)
  have hBack : Γ.Has "kissat_backtrack" backtrackSpec :=
    SpecTable.has_at hDeps.right 0 rfl backtrackSpec_xfree
  exact
    ⟨ SpecEntry.Impl.of (kissat_restarting_wp Γ hSub hMul hIlog)
    , SpecEntry.Impl.of (kissat_restart_wp Γ hRandLvl hNextDec hBack)
    , SpecEntry.Impl.of (kissat_switch_search_mode_wp Γ hWm4Get hWm4Set hHeapUp hHeapDown
        hHeapPush hNlog hTo hSync hEmaSwap hDrInit hIlog hGet64 hSet64 hLog hMul)
    , trivial ⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Restart.fns, Spec.Restart.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Restart
