/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_remove_duplicated_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_dense_roundtrip
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_reconnect_irredundant
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_scan_literal
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_check_clause
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_connect_subsumer
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_collect_and_sort
public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_subsume_during_elimination
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Forward` (`Spec.Forward`)

Re-exports all `9` per-function `Forward` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Forward.fns` 1-to-1 (`9` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_remove_duplicated_binaries", [i64], [.bool], removeDuplicatedBinariesSpec, true⟩
  , ⟨"kissat_forward_flush_large", [i64], [], forwardFlushLargeSpec, true⟩
  , ⟨"kissat_forward_dense_roundtrip", [i64], [], forwardDenseRoundtripSpec, true⟩
  , ⟨"kissat_forward_reconnect_irredundant", [i64], [], forwardReconnectIrredundantSpec, true⟩
  , ⟨"kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32],
      forwardScanLiteralSpec, true⟩
  , ⟨"kissat_forward_check_clause", [i64, i32], [.bool], forwardCheckClauseSpec, true⟩
  , ⟨"kissat_forward_connect_subsumer", [i64, i32], [], forwardConnectSubsumerSpec, true⟩
  , ⟨"kissat_forward_collect_and_sort", [i64], [i64], forwardCollectAndSortSpec, true⟩
  , ⟨"kissat_forward_subsume_during_elimination", [i64, i64], [i64],
      forwardSubsumeDuringEliminationSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact removeDuplicatedBinariesSpec_xfree
  · exact forwardFlushLargeSpec_xfree
  · exact forwardDenseRoundtripSpec_xfree
  · exact forwardReconnectIrredundantSpec_xfree
  · exact forwardScanLiteralSpec_xfree
  · exact forwardCheckClauseSpec_xfree
  · exact forwardConnectSubsumerSpec_xfree
  · exact forwardCollectAndSortSpec_xfree
  · exact forwardSubsumeDuringEliminationSpec_xfree

theorem mem_kissat_remove_duplicated_binaries :
    ⟨"kissat_remove_duplicated_binaries", [i64], [.bool],
      removeDuplicatedBinariesSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_forward_flush_large :
    ⟨"kissat_forward_flush_large", [i64], [], forwardFlushLargeSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_forward_dense_roundtrip :
    ⟨"kissat_forward_dense_roundtrip", [i64], [], forwardDenseRoundtripSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_forward_reconnect_irredundant :
    ⟨"kissat_forward_reconnect_irredundant", [i64], [],
      forwardReconnectIrredundantSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_forward_scan_literal :
    ⟨"kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32],
      forwardScanLiteralSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem mem_kissat_forward_check_clause :
    ⟨"kissat_forward_check_clause", [i64, i32], [.bool], forwardCheckClauseSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem mem_kissat_forward_connect_subsumer :
    ⟨"kissat_forward_connect_subsumer", [i64, i32], [], forwardConnectSubsumerSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem mem_kissat_forward_collect_and_sort :
    ⟨"kissat_forward_collect_and_sort", [i64], [i64], forwardCollectAndSortSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem mem_kissat_forward_subsume_during_elimination :
    ⟨"kissat_forward_subsume_during_elimination", [i64, i64], [i64],
      forwardSubsumeDuringEliminationSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))

theorem has_kissat_remove_duplicated_binaries {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_remove_duplicated_binaries" removeDuplicatedBinariesSpec :=
  Env.Sat.has h mem_kissat_remove_duplicated_binaries removeDuplicatedBinariesSpec_xfree

theorem has_kissat_forward_flush_large {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec :=
  Env.Sat.has h mem_kissat_forward_flush_large forwardFlushLargeSpec_xfree

theorem has_kissat_forward_dense_roundtrip {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_dense_roundtrip" forwardDenseRoundtripSpec :=
  Env.Sat.has h mem_kissat_forward_dense_roundtrip forwardDenseRoundtripSpec_xfree

theorem has_kissat_forward_reconnect_irredundant {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_reconnect_irredundant" forwardReconnectIrredundantSpec :=
  Env.Sat.has h mem_kissat_forward_reconnect_irredundant forwardReconnectIrredundantSpec_xfree

theorem has_kissat_forward_scan_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_scan_literal" forwardScanLiteralSpec :=
  Env.Sat.has h mem_kissat_forward_scan_literal forwardScanLiteralSpec_xfree

theorem has_kissat_forward_check_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_check_clause" forwardCheckClauseSpec :=
  Env.Sat.has h mem_kissat_forward_check_clause forwardCheckClauseSpec_xfree

theorem has_kissat_forward_connect_subsumer {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_connect_subsumer" forwardConnectSubsumerSpec :=
  Env.Sat.has h mem_kissat_forward_connect_subsumer forwardConnectSubsumerSpec_xfree

theorem has_kissat_forward_collect_and_sort {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_collect_and_sort" forwardCollectAndSortSpec :=
  Env.Sat.has h mem_kissat_forward_collect_and_sort forwardCollectAndSortSpec_xfree

theorem has_kissat_forward_subsume_during_elimination {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_forward_subsume_during_elimination" forwardSubsumeDuringEliminationSpec :=
  Env.Sat.has h mem_kissat_forward_subsume_during_elimination
    forwardSubsumeDuringEliminationSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
