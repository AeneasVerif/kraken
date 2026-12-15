/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_order
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_polar
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_scan
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky

/-!
# Canonical Upward-Only Certificate Hub for `Lucky` (`Proofs.Lucky`)

Assembles `SegCert deps Src.Lucky.fns Spec.Lucky.specs` from the `4` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Lucky.*` (`0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Lucky

/-- Small-footprint upstream specification table covering all `extern` callees of `Src.Lucky`
(`Arena`, `Analyze`, plus `kissat_assign`, `kissat_backtrack`, `kissat_search_propagate`). -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Analyze.specs ++
    [ ⟨"kissat_assign", [i64, i32, i32], [], luckyAssignSpec, true⟩
    , ⟨"kissat_backtrack", [i64, i64], [], luckyBacktrackSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], luckyPropagateSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Lucky.specs.map SpecEntry.sig = Src.Lucky.fns.map Fn.sig := rfl

public theorem cert : SegCert deps Src.Lucky.fns Spec.Lucky.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := hDeps.left.left
  have hAn : Γ.Sat Spec.Analyze.specs := hDeps.left.right
  have hExt := hDeps.right
  have hNext := SpecTable.has_at hAr 0 rfl (fun _ _ _ _ _ h => h)
  have hAna : Γ.Has "kissat_analyze" Spec.Analyze.analyzeSpec :=
    SpecTable.has_at hAn 4 rfl (fun _ _ _ _ _ h => h)
  have hAssign : Γ.Has "kissat_assign" luckyAssignSpec :=
    SpecTable.has_at hExt 0 rfl luckyAssignSpec_xfree
  have hBt : Γ.Has "kissat_backtrack" luckyBacktrackSpec :=
    SpecTable.has_at hExt 1 rfl luckyBacktrackSpec_xfree
  have hProp : Γ.Has "kissat_search_propagate" luckyPropagateSpec :=
    SpecTable.has_at hExt 2 rfl luckyPropagateSpec_xfree
  have hOrd : Γ.Has "kissat_lucky_order" Spec.Lucky.luckyOrderSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hScan : Γ.Has "kissat_lucky_scan" Spec.Lucky.luckyScanSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hPolar : Γ.Has "kissat_lucky_polar" Spec.Lucky.luckyPolarSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  simp only [Src.Lucky.fns, Spec.Lucky.specs]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_order_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_scan_wp Γ hOrd hAssign hBt hProp hAna⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_polar_wp Γ hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_wp Γ hPolar hScan hAssign hBt hProp⟩

public theorem specs_noExit : Spec.Lucky.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Lucky.fns, Spec.Lucky.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
