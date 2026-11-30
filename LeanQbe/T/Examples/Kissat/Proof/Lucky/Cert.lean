/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Analyze.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
public import LeanQbe.T.Examples.Kissat.Proof.Lucky.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_order
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_polar
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_scan
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky
import LeanQbe.T.Examples.Kissat.Proof.Lucky.Shim

/-!
# Stage-2a Segment Certificate Shell for `Kissat.Src.Lucky` (`Proof.Lucky.Cert`)

Re-exports `deps`, `specs_sigs`, `specs_nodup`, `specs_noExit`, and `cert` by delegating all `4`
functions (`kissat_lucky_order`, `kissat_lucky_scan`, `kissat_lucky_polar`, `kissat_lucky`) to
the per-function FrameCalc WP proofs in `Proofs.Lucky.*` via `Proof.Lucky.Shim`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Lucky

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proof.Lib
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Src.Lucky
open LeanQbe.T.Examples.Kissat.Proof.Lucky.Spec
open LeanQbe.T.Examples.Kissat.Proof.Lucky.Shim

/-- Canonical upstream specification table covering all `extern` callees of
`Src.Lucky` (`Arena`, `Backtrack`, `PropSearch`, `Analyze`). -/
@[expose] def deps : List SpecEntry :=
  Arena.Spec.specs ++ Backtrack.Spec.specs ++
  PropSearch.Spec.specs ++ Analyze.Spec.specs

theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.Lucky.fns.map Fn.sig := rfl

theorem specs_nodup : (Spec.specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : Spec.specs.all SpecEntry.noExit = true := rfl

private theorem luckyOrdSpec_xfree : Spec.luckyOrdSpec.XFree := by
  unfold Spec.luckyOrdSpec; exact FullContract.toSpec_xfree _

private theorem luckyScanSpec_xfree : Spec.luckyScanSpec.XFree := by
  unfold Spec.luckyScanSpec; exact M6HdrContract.toSpec_xfree _

private theorem luckyPolarSpec_xfree : Spec.luckyPolarSpec.XFree := by
  unfold Spec.luckyPolarSpec; exact FullContract.toSpec_xfree _

/-- Canonical segment certificate for `Kissat.Src.Lucky` (`4` functions). -/
theorem cert : SegCert deps Src.Lucky.fns Spec.specs := by
  intro Γ hdeps hSat
  have hAr : Γ.Sat Arena.Spec.specs := fun e he => hdeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl he)))
  have hBk : Γ.Sat Backtrack.Spec.specs := fun e he => hdeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inr he)))
  have hPr : Γ.Sat PropSearch.Spec.specs := fun e he => hdeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inr he))
  have hAn : Γ.Sat Analyze.Spec.specs := fun e he => hdeps e (by
    simp only [deps, List.mem_append]; exact Or.inr he)
  have hOrd := SpecTable.has_at hSat 0 rfl luckyOrdSpec_xfree
  have hScan := SpecTable.has_at hSat 1 rfl luckyScanSpec_xfree
  have hPolar := SpecTable.has_at hSat 2 rfl luckyPolarSpec_xfree
  have hAssign := Backtrack.Spec.has_kissat_assign hBk
  have hBt := Backtrack.Spec.has_kissat_backtrack hBk
  have hProp := PropSearch.Spec.has_kissat_search_propagate hPr
  have hAna := SpecTable.has_at hAn 4 rfl
    (by unfold Analyze.Spec.analyzeSpec; exact M6HdrContract.toSpec_xfree _)
  have hNext := LeanQbe.T.Examples.Kissat.Spec.Arena.has_kissat_arena_next hAr
  exact
    ⟨ SpecEntry.Impl.of (fun a m Q X hs =>
        Proofs.Lucky.kissat_lucky_order_wp Γ a m Q X (luckyOrder_legacy_le a m Q X hs))
    , SpecEntry.Impl.of (legacy_luckyScan_of_framed fun c =>
        Proofs.Lucky.kissat_lucky_scan_wp_framed Γ (luckyExtraFrame c) (luckyExtraFrame_cfgEq c)
          (adapt_luckyOrder c hOrd) (adapt_assign c hAssign) (adapt_backtrack c hBt)
          (adapt_propagate c hProp) (adapt_analyze c hAna))
    , SpecEntry.Impl.of (fun a m Q X hs =>
        Proofs.Lucky.kissat_lucky_polar_wp Γ hNext a m Q X (luckyPolar_legacy_le a m Q X hs))
    , SpecEntry.Impl.of (legacy_lucky_of_framed fun c =>
        Proofs.Lucky.kissat_lucky_wp_framed Γ false (luckyExtraFrame c) (luckyExtraFrame_cfgEq c)
          (adapt_luckyPolar c hPolar) (adapt_luckyScan c hScan) (adapt_assign c hAssign)
          (adapt_backtrack c hBt) (adapt_propagate c hProp))
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Lucky
