/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Src.ConeSat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_aig_xor
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_lit_bytes
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_lit
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dimacs_hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_clause_end
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_map_local
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_clear_local
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_assign_cone_vars
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_init_kitten
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_fill_gate_lits
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_cone_refute_kitten
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_cone_dimacs_bytes
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_write_cone_dimacs
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_cone_refute_kissat
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_cone_refute
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_check_equiv_sat
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_fold_miter_xor
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.cec_check_output_sat

/-!
# Upward-Only FrameCalc `SegCert` Hub for `Cec.Proofs.ConeSat`

Exports `specs_sigs`, `deps`, and `cert : SegCert deps cec_cone_fns Spec.ConeSat.specs`
across all `13` C0 functions in `ConeSat` (`0` pub-section, `0` legacy `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- External callee contracts consumed by `Cec.Src.ConeSat.cec_cone_fns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩
  , ⟨"cec_read_cone", [i64, i32], [.bool], cecReadConeSpec, true⟩
  , ⟨"cec_aig_xor", [i64, i32, i32], [i32], cecAigXorSpec, true⟩
  , ⟨"cec_aig_or", [i64, i32, i32], [i32], cecAigOrSpec, true⟩
  , ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩
  , ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩
  , ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩
  , ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩
  , ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceSpec, true⟩
  , ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩
  , ⟨"kitten_init", [i64, i32], [], kittenInitSpec, true⟩
  , ⟨"kitten_add_clause", [i64, i64, i32], [.bool], kittenAddClauseSpec, true⟩
  , ⟨"kitten_solve", [i64, i64], [i64], kittenSolveSpec, true⟩
  , ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], solveBytesSpec, true⟩ ]

public theorem specs_sigs :
    Spec.ConeSat.specs.map SpecEntry.sig = cec_cone_fns.map Fn.sig := rfl

/-- Full segment certificate for all `13` C0 functions in `Cec.Src.ConeSat`. -/
public theorem cert :
    SegCert deps cec_cone_fns Spec.ConeSat.specs := by
  intro Γ hDeps hSat
  have hSubstLit := hDeps.has (List.mem_of_getElem? (i := 0) rfl) (by xfree)
  have hReadCone := hDeps.has (List.mem_of_getElem? (i := 1) rfl) (by xfree)
  have hClearLocal := hSat.has (List.mem_of_getElem? (i := 1) rfl) (by xfree)
  have hRefute := hSat.has (List.mem_of_getElem? (i := 9) rfl) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, cec_map_local_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_clear_local_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_assign_cone_vars_wp Γ (hSat.has (List.mem_of_getElem? (i := 0) rfl) (by xfree))
        hClearLocal⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_init_kitten_wp Γ (hDeps.has (List.mem_of_getElem? (i := 9) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 10) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_fill_gate_lits_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_cone_refute_kitten_wp Γ (hSat.has (List.mem_of_getElem? (i := 4) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 11) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 12) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 13) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_cone_dimacs_bytes_wp Γ (hDeps.has (List.mem_of_getElem? (i := 4) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 5) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_write_cone_dimacs_wp Γ (hDeps.has (List.mem_of_getElem? (i := 7) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 6) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 8) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_cone_refute_kissat_wp Γ (hSat.has (List.mem_of_getElem? (i := 6) rfl) (by xfree))
        (hSat.has (List.mem_of_getElem? (i := 7) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 14) rfl) (by xfree))
        (hSat.has (List.mem_of_getElem? (i := 3) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_cone_refute_wp Γ (hSat.has (List.mem_of_getElem? (i := 2) rfl) (by xfree))
        (hSat.has (List.mem_of_getElem? (i := 5) rfl) (by xfree))
        (hSat.has (List.mem_of_getElem? (i := 8) rfl) (by xfree)) hClearLocal⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_check_equiv_sat_wp Γ hSubstLit hReadCone hRefute⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_fold_miter_xor_wp Γ hSubstLit (hDeps.has (List.mem_of_getElem? (i := 2) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 3) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_check_output_sat_wp Γ (hSat.has (List.mem_of_getElem? (i := 11) rfl) (by xfree))
        hReadCone hRefute⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
