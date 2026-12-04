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
  have hSubstLit : Γ.Has "cec_subst_lit" cecSubstLitSpec :=
    Env.Sat.has hDeps (e := ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec :=
    Env.Sat.has hDeps (e := ⟨"cec_read_cone", [i64, i32], [.bool], cecReadConeSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hAigXor : Γ.Has "cec_aig_xor" cecAigXorSpec :=
    Env.Sat.has hDeps (e := ⟨"cec_aig_xor", [i64, i32, i32], [i32], cecAigXorSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hAigOr : Γ.Has "cec_aig_or" cecAigOrSpec :=
    Env.Sat.has hDeps (e := ⟨"cec_aig_or", [i64, i32, i32], [i32], cecAigOrSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec :=
    Env.Sat.has hDeps
      (e := ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hInitWs : Γ.Has "kissat_init_workspace" kissatInitWorkspaceSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        kissatInitWorkspaceSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hMaxVars : Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
    Env.Sat.has hDeps (e := ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hKittenInit : Γ.Has "kitten_init" kittenInitSpec :=
    Env.Sat.has hDeps (e := ⟨"kitten_init", [i64, i32], [], kittenInitSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hAddClause : Γ.Has "kitten_add_clause" kittenAddClauseSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kitten_add_clause", [i64, i64, i32], [.bool], kittenAddClauseSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hKittenSolve : Γ.Has "kitten_solve" kittenSolveSpec :=
    Env.Sat.has hDeps (e := ⟨"kitten_solve", [i64, i64], [i64], kittenSolveSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hSolveBytes : Γ.Has "kissat_solve_bytes" solveBytesSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], solveBytesSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hMapLocal : Γ.Has "cec_map_local" cecMapLocalSpec :=
    Env.Sat.has hSat (e := ⟨"cec_map_local", [i64, i32, i32], [i32, i32], cecMapLocalSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hClearLocal : Γ.Has "cec_clear_local" cecClearLocalSpec :=
    Env.Sat.has hSat (e := ⟨"cec_clear_local", [i64, i32], [], cecClearLocalSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hAssign : Γ.Has "cec_assign_cone_vars" cecAssignConeVarsSpec :=
    Env.Sat.has hSat
      (e := ⟨"cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32],
        cecAssignConeVarsSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hInitKitten : Γ.Has "cec_init_kitten" cecInitKittenSpec :=
    Env.Sat.has hSat (e := ⟨"cec_init_kitten", [i64], [.bool], cecInitKittenSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hFill : Γ.Has "cec_fill_gate_lits" cecFillGateLitsSpec :=
    Env.Sat.has hSat
      (e := ⟨"cec_fill_gate_lits", [i64, i64, i32, i64], [], cecFillGateLitsSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hKitten : Γ.Has "cec_cone_refute_kitten" cecConeRefuteKittenSpec :=
    Env.Sat.has hSat
      (e := ⟨"cec_cone_refute_kitten", [i64, i32, i32, i32, i32, i64], [.bool],
        cecConeRefuteKittenSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hDimacsBytes : Γ.Has "cec_cone_dimacs_bytes" cecConeDimacsBytesSpec :=
    Env.Sat.has hSat
      (e := ⟨"cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64],
        cecConeDimacsBytesSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hWriteDimacs : Γ.Has "cec_write_cone_dimacs" cecWriteConeDimacsSpec :=
    Env.Sat.has hSat
      (e := ⟨"cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64],
        cecWriteConeDimacsSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hKissat : Γ.Has "cec_cone_refute_kissat" cecConeRefuteKissatSpec :=
    Env.Sat.has hSat
      (e := ⟨"cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool],
        cecConeRefuteKissatSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hRefute : Γ.Has "cec_cone_refute" cecConeRefuteSpec :=
    Env.Sat.has hSat (e := ⟨"cec_cone_refute", [i64, i32, i32, i32, i64], [.bool],
        cecConeRefuteSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  have hFold : Γ.Has "cec_fold_miter_xor" cecFoldMiterXorSpec :=
    Env.Sat.has hSat (e := ⟨"cec_fold_miter_xor", [i64], [i32], cecFoldMiterXorSpec, true⟩)
      (by simp [Spec.ConeSat.specs]) (fun _ _ _ _ _ h => h)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, cec_map_local_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_clear_local_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_assign_cone_vars_wp Γ hMapLocal hClearLocal⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_init_kitten_wp Γ hInitWs hMaxVars⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_fill_gate_lits_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_cone_refute_kitten_wp Γ hFill hKittenInit hAddClause hKittenSolve⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_cone_dimacs_bytes_wp Γ hDecLen hLitBytes⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_write_cone_dimacs_wp Γ hWriteHdr hWriteLit hWriteEnd⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_cone_refute_kissat_wp Γ hDimacsBytes hWriteDimacs hSolveBytes hInitKitten⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_cone_refute_wp Γ hAssign hKitten hKissat hClearLocal⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_check_equiv_sat_wp Γ hSubstLit hReadCone hRefute⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_fold_miter_xor_wp Γ hSubstLit hAigXor hAigOr⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_check_output_sat_wp Γ hFold hReadCone hRefute⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
