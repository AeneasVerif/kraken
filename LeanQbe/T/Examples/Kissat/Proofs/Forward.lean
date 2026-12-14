/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Forward
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_remove_duplicated_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_flush_large
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_reconnect_irredundant
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_scan_literal
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_check_clause
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_connect_subsumer
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_collect_and_sort
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_subsume_during_elimination

/-!
# Canonical Upward-Only Certificate Hub for `Forward` (`Proofs.Forward`)

Assembles `SegCert deps Src.Forward.fns Spec.Forward.specs` from the `8` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Forward.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Forward

/-- Small-footprint upstream specification table covering all `extern` callees of `Src.Forward`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Clause.specs ++ Spec.Dense.specs ++ Spec.Limits.specs ++
    Spec.Backbone.specs ++
    [ ⟨"kissat_factor_flush_large", [i64], [], Spec.Watch.factorFlushLargeSpec, true⟩
    , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
    , ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩
    , ⟨"kissat_flush_binary_watches", [i64], [], flushBinaryWatchesSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Forward.specs.map SpecEntry.sig = Src.Forward.fns.map Fn.sig := rfl

public theorem specs_noExit :
    Spec.Forward.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Forward.fns Spec.Forward.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := by sat_proj hDeps
  have hCl : Γ.Sat Spec.Clause.specs := by sat_proj hDeps
  have hDn : Γ.Sat Spec.Dense.specs := by sat_proj hDeps
  have hLim : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hExt := hDeps.right
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    SpecTable.has_at hCl 4 rfl (by xfree)
  have hAddBin : Γ.Has "kissat_new_binary_clause" Spec.Clause.addBinTopSpec :=
    SpecTable.has_at hCl 3 rfl (by xfree)
  have hFlushU : Γ.Has "kissat_dense_flush_units" Spec.Dense.denseFlushUnitsSpec :=
    SpecTable.has_at hDn 9 rfl (by xfree)
  have hMarkRem : Γ.Has "kissat_forward_mark_removed_clause"
      Spec.Dense.forwardMarkRemovedClauseSpec :=
    SpecTable.has_at hDn 10 rfl (by xfree)
  have hDec : Γ.Has "kissat_dec_clause_count" Spec.Limits.decClauseCountSpec :=
    SpecTable.has_at hLim 13 rfl (by xfree)
  have hMarkAdd : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLim 14 rfl (by xfree)
  have hFactorFlush : Γ.Has "kissat_factor_flush_large" Spec.Watch.factorFlushLargeSpec :=
    SpecTable.has_at hExt 0 rfl (by unfold Spec.Watch.factorFlushLargeSpec; xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hExt 1 rfl pushWatchSpec_xfree
  have hDedup : Γ.Has "kissat_remove_duplicated_binaries"
      Spec.Forward.removeDuplicatedBinariesSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hFlushL : Γ.Has "kissat_forward_flush_large" Spec.Forward.forwardFlushLargeSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hRec : Γ.Has "kissat_forward_reconnect_irredundant"
      Spec.Forward.forwardReconnectIrredundantSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hScan : Γ.Has "kissat_forward_scan_literal" Spec.Forward.forwardScanLiteralSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hChk : Γ.Has "kissat_forward_check_clause" Spec.Forward.forwardCheckClauseSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  have hConn : Γ.Has "kissat_forward_connect_subsumer" Spec.Forward.forwardConnectSubsumerSpec :=
    SpecTable.has_at hOwn 5 rfl (by xfree)
  have hCol : Γ.Has "kissat_forward_collect_and_sort" Spec.Forward.forwardCollectAndSortSpec :=
    SpecTable.has_at hOwn 6 rfl (by xfree)
  simp only [Src.Forward.fns, Spec.Forward.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_remove_duplicated_binaries_wp Γ hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_flush_large_wp Γ hFactorFlush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_forward_reconnect_irredundant_wp Γ hFlushL hNext hMarkRem hDec hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_scan_literal_wp Γ hMarkRem hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_forward_check_clause_wp Γ hScan hMarkRem hDec hMarkAdd hUnit hFlushU hAddBin⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_connect_subsumer_wp Γ hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_collect_and_sort_wp Γ hNext hMarkRem hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_forward_subsume_during_elimination_wp Γ hRec hDedup hFlushU hCol hFlushL hChk hConn
        hNext⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Forward.fns, Spec.Forward.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
