/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_header
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_body
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_read_add_lits
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rat_exhaustive
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rat_check
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rup_check
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_check_prf
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lrat_check_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `LratBytes` (`LratBytes.Spec.Prog`)

Re-exports all `8` per-function `LratBytes` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching `lratBytesFns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes.Spec.Prog

open LeanQbe.T
open LeanQbe.T.Examples.LratBytes

/-- Canonical `8`-row `SpecEntry` table matching `lratBytesFns` 1-to-1 (`noExit = true`). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"lb_parse_dimacs_header", [i64, i64, i64], [i64], lbParseDimacsHeaderSpec, true⟩
  , ⟨"lb_parse_dimacs_body", [i64, i64], [i64], lbParseDimacsBodySpec, true⟩
  , ⟨"lb_read_add_lits", [i64, i64], [i64], lbReadAddLitsSpec, true⟩
  , ⟨"lb_rat_exhaustive", [i64, i64, i64, i64], [i64], lbRatExhaustiveSpec, true⟩
  , ⟨"lb_rat_check", [i64, i64, i64, i64, i64], [i64], lbRatCheckSpec, true⟩
  , ⟨"lb_rup_check", [i64, i64, i64, i64], [i64], lbRupCheckSpec, true⟩
  , ⟨"lb_check_prf", [i64, i64], [i64], lbCheckPrfSpec, true⟩
  , ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytesExactSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lbParseDimacsHeaderSpec_xfree
  · exact lbParseDimacsBodySpec_xfree
  · exact lbReadAddLitsSpec_xfree
  · exact lbRatExhaustiveSpec_xfree
  · exact lbRatCheckSpec_xfree
  · exact lbRupCheckSpec_xfree
  · exact lbCheckPrfSpec_xfree
  · exact lratCheckBytesExactSpec_xfree

theorem mem_lb_parse_dimacs_header :
    ⟨"lb_parse_dimacs_header", [i64, i64, i64], [i64], lbParseDimacsHeaderSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_lb_parse_dimacs_header {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec :=
  Env.Sat.has h mem_lb_parse_dimacs_header lbParseDimacsHeaderSpec_xfree

theorem mem_lb_parse_dimacs_body :
    ⟨"lb_parse_dimacs_body", [i64, i64], [i64], lbParseDimacsBodySpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_lb_parse_dimacs_body {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lb_parse_dimacs_body" lbParseDimacsBodySpec :=
  Env.Sat.has h mem_lb_parse_dimacs_body lbParseDimacsBodySpec_xfree

theorem mem_lb_read_add_lits :
    ⟨"lb_read_add_lits", [i64, i64], [i64], lbReadAddLitsSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_lb_read_add_lits {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lb_read_add_lits" lbReadAddLitsSpec :=
  Env.Sat.has h mem_lb_read_add_lits lbReadAddLitsSpec_xfree

theorem mem_lb_rat_exhaustive :
    ⟨"lb_rat_exhaustive", [i64, i64, i64, i64], [i64], lbRatExhaustiveSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_lb_rat_exhaustive {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lb_rat_exhaustive" lbRatExhaustiveSpec :=
  Env.Sat.has h mem_lb_rat_exhaustive lbRatExhaustiveSpec_xfree

theorem mem_lb_rat_check :
    ⟨"lb_rat_check", [i64, i64, i64, i64, i64], [i64], lbRatCheckSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_lb_rat_check {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lb_rat_check" lbRatCheckSpec :=
  Env.Sat.has h mem_lb_rat_check lbRatCheckSpec_xfree

theorem mem_lb_rup_check :
    ⟨"lb_rup_check", [i64, i64, i64, i64], [i64], lbRupCheckSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_lb_rup_check {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lb_rup_check" lbRupCheckSpec :=
  Env.Sat.has h mem_lb_rup_check lbRupCheckSpec_xfree

theorem mem_lb_check_prf :
    ⟨"lb_check_prf", [i64, i64], [i64], lbCheckPrfSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_lb_check_prf {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lb_check_prf" lbCheckPrfSpec :=
  Env.Sat.has h mem_lb_check_prf lbCheckPrfSpec_xfree

theorem mem_lrat_check_bytes :
    ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      lratCheckBytesExactSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem has_lrat_check_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec :=
  Env.Sat.has h mem_lrat_check_bytes lratCheckBytesExactSpec_xfree

end LeanQbe.T.Examples.LratBytes.Spec.Prog

end
