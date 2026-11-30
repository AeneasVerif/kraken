/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.Base
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pnum
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pch
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pvarint
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_parse_aig
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_parse_art_header_and_tables
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Parse` (`Arisca.Spec.Parse`)

Re-exports all `5` per-function `Parse` contracts and defines `specs`,
`specs_nodup`, `specs_noExit`, `specs_xfree`, `mem_*`, and `has_*`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Parse

open LeanQbe.T

/-- Canonical `5`-row `SpecEntry` table matching `Parse` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"ar_pnum", [i64, i64, i64], [.bool, i64, i32], arPnumSpec, true⟩
  , ⟨"ar_pch", [i64, i64, i64, i8], [.bool, i64], arPchSpec, true⟩
  , ⟨"ar_pvarint", [i64, i64, i64], [.bool, i64, i32], arPvarintSpec, true⟩
  , ⟨"ar_parse_aig", [i64, i64, i64], [.bool], arParseAigSpec, true⟩
  , ⟨"ar_parse_art_header_and_tables", [i64, i64, i64], [.bool],
      arParseArtHeaderAndTablesSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact arPnumSpec_xfree
  · exact arPchSpec_xfree
  · exact arPvarintSpec_xfree
  · exact arParseAigSpec_xfree
  · exact arParseArtHeaderAndTablesSpec_xfree

theorem mem_ar_pnum :
    ⟨"ar_pnum", [i64, i64, i64], [.bool, i64, i32], arPnumSpec, true⟩ ∈ specs :=
List.mem_cons_self

theorem mem_ar_pch :
    ⟨"ar_pch", [i64, i64, i64, i8], [.bool, i64], arPchSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_ar_pvarint :
    ⟨"ar_pvarint", [i64, i64, i64], [.bool, i64, i32], arPvarintSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_ar_parse_aig :
    ⟨"ar_parse_aig", [i64, i64, i64], [.bool], arParseAigSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_ar_parse_art_header_and_tables :
    ⟨"ar_parse_art_header_and_tables", [i64, i64, i64], [.bool],
      arParseArtHeaderAndTablesSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_ar_pnum {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_pnum" arPnumSpec :=
  T.Env.Sat.has h mem_ar_pnum arPnumSpec_xfree

theorem has_ar_pch {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_pch" arPchSpec :=
  T.Env.Sat.has h mem_ar_pch arPchSpec_xfree

theorem has_ar_pvarint {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_pvarint" arPvarintSpec :=
  T.Env.Sat.has h mem_ar_pvarint arPvarintSpec_xfree

theorem has_ar_parse_aig {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_parse_aig" arParseAigSpec :=
  T.Env.Sat.has h mem_ar_parse_aig arParseAigSpec_xfree

theorem has_ar_parse_art_header_and_tables {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_parse_art_header_and_tables" arParseArtHeaderAndTablesSpec :=
  T.Env.Sat.has h mem_ar_parse_art_header_and_tables arParseArtHeaderAndTablesSpec_xfree

end LeanQbe.T.Examples.Arisca.Spec.Parse

end
