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
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_remove_duplicated_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_flush_large
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_dense_roundtrip
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_reconnect_irredundant
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_scan_literal
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_check_clause
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_connect_subsumer
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_collect_and_sort
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_subsume_during_elimination

/-!
# Canonical Upward-Only Certificate Hub for `Forward` (`Proofs.Forward`)

Assembles `SegCert deps Src.Forward.fns Spec.Forward.specs` from the `9` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Forward.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open LeanQbe.T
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

public theorem cert : SegCert deps Src.Forward.fns Spec.Forward.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he)))))
  have hCl : Γ.Sat Spec.Clause.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he)))))
  have hDn : Γ.Sat Spec.Dense.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr he))))
  have hLim : Γ.Sat Spec.Limits.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inr he)))
  have hBk : Γ.Sat Spec.Backbone.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inr he))
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    Env.Sat.has hCl
      (e := ⟨"kissat_assign_unit", [i64, i32], [.bool], Spec.Clause.assignUnitSpec, true⟩)
      (by simp [Spec.Clause.specs]) (by xfree)
  have hAddBin : Γ.Has "kissat_new_binary_clause" Spec.Clause.addBinTopSpec :=
    Env.Sat.has hCl
      (e := ⟨"kissat_new_binary_clause", [i64, i32, i32], [i64], Spec.Clause.addBinTopSpec, true⟩)
      (by simp [Spec.Clause.specs]) (by xfree)
  have hFlushU := Spec.Dense.has_kissat_dense_flush_units hDn
  have hMarkRem := Spec.Dense.has_kissat_forward_mark_removed_clause hDn
  have hDec : Γ.Has "kissat_dec_clause_count" Spec.Limits.decClauseCountSpec :=
    Env.Sat.has hLim
      (e := ⟨"kissat_dec_clause_count", [i64, i32], [], Spec.Limits.decClauseCountSpec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hMarkAdd : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    Env.Sat.has hLim
      (e := ⟨"kissat_mark_added_literal", [i64, i32], [], Spec.Limits.markAddedLiteralSpec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hCount : Γ.Has "kissat_count_watches" Spec.Backbone.countWatchesSpec :=
    Env.Sat.has hBk
      (e := ⟨"kissat_count_watches", [i64, i32], [i64], Spec.Backbone.countWatchesSpec, true⟩)
      (by simp [Spec.Backbone.specs]) (by xfree)
  have hFactorFlush : Γ.Has "kissat_factor_flush_large" Spec.Watch.factorFlushLargeSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_factor_flush_large", [i64], [], Spec.Watch.factorFlushLargeSpec, true⟩)
      (by simp [deps]) (by unfold Spec.Watch.factorFlushLargeSpec; xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩)
      (by simp [deps]) pushWatchSpec_xfree
  have hFlushBin : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_binary_watches", [i64], [], flushBinaryWatchesSpec, true⟩)
      (by simp [deps]) flushBinaryWatchesSpec_xfree
  have hDedup := Spec.Forward.has_kissat_remove_duplicated_binaries hOwn
  have hFlushL := Spec.Forward.has_kissat_forward_flush_large hOwn
  have hRec := Spec.Forward.has_kissat_forward_reconnect_irredundant hOwn
  have hScan := Spec.Forward.has_kissat_forward_scan_literal hOwn
  have hChk := Spec.Forward.has_kissat_forward_check_clause hOwn
  have hConn := Spec.Forward.has_kissat_forward_connect_subsumer hOwn
  have hCol := Spec.Forward.has_kissat_forward_collect_and_sort hOwn
  simp only [Src.Forward.fns, Spec.Forward.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_remove_duplicated_binaries_wp Γ hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_flush_large_wp Γ hFactorFlush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_dense_roundtrip_wp Γ hFlushL hFlushBin hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_reconnect_irredundant_wp Γ hFlushL hNext hDec hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_scan_literal_wp Γ hCount hMarkRem hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_forward_check_clause_wp Γ hScan hMarkRem hDec hMarkAdd hUnit hFlushU hAddBin⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_connect_subsumer_wp Γ hCount hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_collect_and_sort_wp Γ hNext hMarkRem hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_forward_subsume_during_elimination_wp Γ hRec hDedup hFlushU hCol hFlushL hChk hConn
        hNext⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
