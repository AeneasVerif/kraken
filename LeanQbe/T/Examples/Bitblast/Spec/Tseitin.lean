/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_coi_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_lit_bytes
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dec
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_lit
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dimacs_hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_clause_end
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dimacs_write
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Tseitin` (`Spec.Tseitin`)

Re-exports all `8` per-function `Tseitin` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching
`Src.Tseitin.fns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.Tseitin

open LeanQbe.T

/-- Canonical `8`-row `SpecEntry` table matching `Src.Tseitin.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_coi_mark", [i64, i32], [], bvCoiMarkSpec, true⟩
  , ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩
  , ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩
  , ⟨"bv_write_dec", [i64, i32], [i64], bvWriteDecSpec, true⟩
  , ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩
  , ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩
  , ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩
  , ⟨"bv_dimacs_write", [i64, i32], [.bool], bvDimacsWriteSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvCoiMarkSpec_xfree
  · exact bvDecLenSpec_xfree
  · exact bvLitBytesSpec_xfree
  · exact bvWriteDecSpec_xfree
  · exact bvWriteLitSpec_xfree
  · exact bvWriteDimacsHdrSpec_xfree
  · exact bvWriteClauseEndSpec_xfree
  · exact bvDimacsWriteSpec_xfree

theorem mem_bv_coi_mark :
    ⟨"bv_coi_mark", [i64, i32], [], bvCoiMarkSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_coi_mark {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_coi_mark" bvCoiMarkSpec :=
  Env.Sat.has h mem_bv_coi_mark bvCoiMarkSpec_xfree

theorem mem_bv_dec_len :
    ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_dec_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_dec_len" bvDecLenSpec :=
  Env.Sat.has h mem_bv_dec_len bvDecLenSpec_xfree

theorem mem_bv_lit_bytes :
    ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_lit_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_lit_bytes" bvLitBytesSpec :=
  Env.Sat.has h mem_bv_lit_bytes bvLitBytesSpec_xfree

theorem mem_bv_write_dec :
    ⟨"bv_write_dec", [i64, i32], [i64], bvWriteDecSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_write_dec {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_write_dec" bvWriteDecSpec :=
  Env.Sat.has h mem_bv_write_dec bvWriteDecSpec_xfree

theorem mem_bv_write_lit :
    ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_bv_write_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_write_lit" bvWriteLitSpec :=
  Env.Sat.has h mem_bv_write_lit bvWriteLitSpec_xfree

theorem mem_bv_write_dimacs_hdr :
    ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_bv_write_dimacs_hdr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec :=
  Env.Sat.has h mem_bv_write_dimacs_hdr bvWriteDimacsHdrSpec_xfree

theorem mem_bv_write_clause_end :
    ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_bv_write_clause_end {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec :=
  Env.Sat.has h mem_bv_write_clause_end bvWriteClauseEndSpec_xfree

theorem mem_bv_dimacs_write :
    ⟨"bv_dimacs_write", [i64, i32], [.bool], bvDimacsWriteSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem has_bv_dimacs_write {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_dimacs_write" bvDimacsWriteSpec :=
  Env.Sat.has h mem_bv_dimacs_write bvDimacsWriteSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
