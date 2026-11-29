/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_is_ws
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_is_digit
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_ws_comments
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_ws1
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_read_nat
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_next_lit
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_check_model
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_skip_clause

/-!
# Canonical Upward-Only Specification Hub for `Dimacs` (`Spec.Dimacs`)

Re-exports all per-function `Dimacs` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `mem_*`, and `has_*` (zero `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dimacs

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Dimacs.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_is_ws", [i64], [.bool], kissatIsWsSpec, true⟩
  , ⟨"kissat_is_digit", [i64], [.bool], kissatIsDigitSpec, true⟩
  , ⟨"kissat_skip_ws_comments", [i64, i64], [i64], kissatSkipWsCommentsSpec, true⟩
  , ⟨"kissat_skip_ws1", [i64, i64], [.bool], kissatSkipWs1Spec, true⟩
  , ⟨"kissat_read_nat", [i64, i64], [.bool], kissatReadNatSpec, true⟩
  , ⟨"kissat_parse_header", [i64, i64, i64], [.bool], kissatParseHeaderSpec, true⟩
  , ⟨"kissat_next_lit", [i64, i64], [i64], kissatNextLitSpec, true⟩
  , ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64], kissatCheckModelSpec, true⟩
  , ⟨"kissat_skip_clause", [i64, i64], [.bool], kissatSkipClauseSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem mem_kissat_is_ws :
    ⟨"kissat_is_ws", [i64], [.bool], kissatIsWsSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_is_digit :
    ⟨"kissat_is_digit", [i64], [.bool], kissatIsDigitSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_skip_ws_comments :
    ⟨"kissat_skip_ws_comments", [i64, i64], [i64], kissatSkipWsCommentsSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_skip_ws1 :
    ⟨"kissat_skip_ws1", [i64, i64], [.bool], kissatSkipWs1Spec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_read_nat :
    ⟨"kissat_read_nat", [i64, i64], [.bool], kissatReadNatSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem mem_kissat_parse_header :
    ⟨"kissat_parse_header", [i64, i64, i64], [.bool], kissatParseHeaderSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem mem_kissat_next_lit :
    ⟨"kissat_next_lit", [i64, i64], [i64], kissatNextLitSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem mem_kissat_check_model :
    ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64], kissatCheckModelSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem mem_kissat_skip_clause :
    ⟨"kissat_skip_clause", [i64, i64], [.bool], kissatSkipClauseSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    List.mem_cons_self)))))))

theorem has_kissat_is_ws {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_is_ws" kissatIsWsSpec :=
  Env.Sat.has h mem_kissat_is_ws kissatIsWsSpec_xfree

theorem has_kissat_is_digit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_is_digit" kissatIsDigitSpec :=
  Env.Sat.has h mem_kissat_is_digit kissatIsDigitSpec_xfree

theorem has_kissat_skip_ws_comments {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_skip_ws_comments" kissatSkipWsCommentsSpec :=
  Env.Sat.has h mem_kissat_skip_ws_comments kissatSkipWsCommentsSpec_xfree

theorem has_kissat_skip_ws1 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_skip_ws1" kissatSkipWs1Spec :=
  Env.Sat.has h mem_kissat_skip_ws1 kissatSkipWs1Spec_xfree

theorem has_kissat_read_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_read_nat" kissatReadNatSpec :=
  Env.Sat.has h mem_kissat_read_nat kissatReadNatSpec_xfree

theorem has_kissat_parse_header {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_parse_header" kissatParseHeaderSpec :=
  Env.Sat.has h mem_kissat_parse_header kissatParseHeaderSpec_xfree

theorem has_kissat_next_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_next_lit" kissatNextLitSpec :=
  Env.Sat.has h mem_kissat_next_lit kissatNextLitSpec_xfree

theorem has_kissat_check_model {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_check_model" kissatCheckModelSpec :=
  Env.Sat.has h mem_kissat_check_model kissatCheckModelSpec_xfree

theorem has_kissat_skip_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_skip_clause" kissatSkipClauseSpec :=
  Env.Sat.has h mem_kissat_skip_clause kissatSkipClauseSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Dimacs
