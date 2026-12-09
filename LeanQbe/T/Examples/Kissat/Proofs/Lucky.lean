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
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hAna := Spec.Analyze.has_kissat_analyze hAn
  have hAssign : Γ.Has "kissat_assign" luckyAssignSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_assign", [i64, i32, i32], [], luckyAssignSpec, true⟩)
      (List.mem_of_getElem? (i := 0) rfl) luckyAssignSpec_xfree
  have hBt : Γ.Has "kissat_backtrack" luckyBacktrackSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_backtrack", [i64, i64], [], luckyBacktrackSpec, true⟩)
      (List.mem_of_getElem? (i := 1) rfl) luckyBacktrackSpec_xfree
  have hProp : Γ.Has "kissat_search_propagate" luckyPropagateSpec :=
    Env.Sat.has hExt
      (e := ⟨"kissat_search_propagate", [i64], [i64], luckyPropagateSpec, true⟩)
      (List.mem_of_getElem? (i := 2) rfl) luckyPropagateSpec_xfree
  have hOrd := Spec.Lucky.has_kissat_lucky_order hOwn
  have hScan := Spec.Lucky.has_kissat_lucky_scan hOwn
  have hPolar := Spec.Lucky.has_kissat_lucky_polar hOwn
  simp only [Src.Lucky.fns, Spec.Lucky.specs]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_order_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_scan_wp Γ hOrd hAssign hBt hProp hAna⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_polar_wp Γ hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_wp Γ hPolar hScan hAssign hBt hProp⟩

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
