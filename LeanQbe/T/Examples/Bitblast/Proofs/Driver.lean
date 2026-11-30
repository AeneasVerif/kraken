/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.Driver
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_count_atoms
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_init
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_beq
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_coi_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dimacs_write
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_extract
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_append
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_not
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_and
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_or
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_xor
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_add
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_eq
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_ult
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_get_lsb_d
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_replicate
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotl
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashrc
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_reverse
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_shl
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ushr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_mul
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_clz
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_umod
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_core
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_shift_mul
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_div_cpop
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_node
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_program
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_solve_bytes

/-!
# Segment Certificate Hub for `Bitblast.Src.Driver` (`Proofs.Driver`)

Upward-only hub establishing `specs_sigs` and `SegCert deps Src.Driver.fns Spec.Driver.specs`
from the `7` per-function leaf WP proofs under `Proofs/Driver/*.lean` (`0` `public section`, `0`
legacy `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver

/-- Extern dependency specification table (`37` rows) matching `Src.Driver` externs. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"bv_read_u32", [i64, i64], [i32], bvReadU32Spec, true⟩
  , ⟨"bv_count_atoms", [i64, i32], [i64], bvCountAtomsSpec, true⟩
  , ⟨"bv_validate", [i64, i64], [.bool], bvValidateSpec, true⟩
  , ⟨"bv_aig_init", [i64, i64, i32, i64, i32, i32], [], bvAigInitSpec, true⟩
  , ⟨"bv_mk_and", [i64, i32, i32], [i32], bvMkAndSpec, true⟩
  , ⟨"bv_aig_not", [i32], [i32], bvAigNotSpec, true⟩
  , ⟨"bv_aig_or", [i64, i32, i32], [i32], bvAigOrSpec, true⟩
  , ⟨"bv_aig_xor", [i64, i32, i32], [i32], bvAigXorSpec, true⟩
  , ⟨"bv_aig_beq", [i64, i32, i32], [i32], bvAigBeqSpec, true⟩
  , ⟨"bv_aig_ite", [i64, i32, i32, i32], [i32], bvAigIteSpec, true⟩
  , ⟨"bv_lits_alloc", [i64, i32], [i32], bvLitsAllocSpec, true⟩
  , ⟨"bv_coi_mark", [i64, i32], [], bvCoiMarkSpec, true⟩
  , ⟨"bv_dimacs_write", [i64, i32], [.bool], bvDimacsWriteSpec, true⟩
  , ⟨"bv_blast_extract", [i64, i32, i32, i32, i32], [i32],
      Spec.OpsCore.bvBlastExtractSpec, true⟩
  , ⟨"bv_blast_append", [i64, i32, i32, i32, i32], [i32],
      Spec.OpsCore.bvBlastAppendSpec, true⟩
  , ⟨"bv_blast_not", [i64, i32, i32], [i32], Spec.OpsCore.bvBlastNotSpec, true⟩
  , ⟨"bv_blast_and", [i64, i32, i32, i32], [i32], Spec.OpsCore.bvBlastAndSpec, true⟩
  , ⟨"bv_blast_or", [i64, i32, i32, i32], [i32], Spec.OpsCore.bvBlastOrSpec, true⟩
  , ⟨"bv_blast_xor", [i64, i32, i32, i32], [i32], Spec.OpsCore.bvBlastXorSpec, true⟩
  , ⟨"bv_blast_add", [i64, i32, i32, i32], [i32], Spec.OpsCore.bvBlastAddSpec, true⟩
  , ⟨"bv_blast_eq", [i64, i32, i32, i32], [i32], Spec.OpsCore.bvBlastEqSpec, true⟩
  , ⟨"bv_blast_ult", [i64, i32, i32, i32], [i32], Spec.OpsCore.bvBlastUltSpec, true⟩
  , ⟨"bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32], Spec.OpsCore.bvBlastGetLsbDSpec, true⟩
  , ⟨"bv_blast_replicate", [i64, i32, i32, i32], [i32],
      Spec.OpsShiftMul.bvBlastReplicateSpec, true⟩
  , ⟨"bv_blast_rotl", [i64, i32, i32, i32], [i32], Spec.OpsShiftMul.bvBlastRotlSpec, true⟩
  , ⟨"bv_blast_rotr", [i64, i32, i32, i32], [i32], Spec.OpsShiftMul.bvBlastRotrSpec, true⟩
  , ⟨"bv_blast_ashrc", [i64, i32, i32, i32], [i32], Spec.OpsShiftMul.bvBlastAshrcSpec, true⟩
  , ⟨"bv_blast_reverse", [i64, i32, i32], [i32], Spec.OpsShiftMul.bvBlastReverseSpec, true⟩
  , ⟨"bv_blast_shl", [i64, i32, i32, i32, i32], [i32], Spec.OpsShiftMul.bvBlastShlSpec, true⟩
  , ⟨"bv_blast_ushr", [i64, i32, i32, i32, i32], [i32], Spec.OpsShiftMul.bvBlastUshrSpec, true⟩
  , ⟨"bv_blast_ashr", [i64, i32, i32, i32, i32], [i32], Spec.OpsShiftMul.bvBlastAshrSpec, true⟩
  , ⟨"bv_blast_mul", [i64, i32, i32, i32], [i32], Spec.OpsShiftMul.bvBlastMulSpec, true⟩
  , ⟨"bv_blast_clz", [i64, i32, i32], [i32], Spec.OpsShiftMul.bvBlastClzSpec, true⟩
  , ⟨"bv_blast_udiv", [i64, i32, i32, i32], [i32], Spec.OpsDivCpop.bvBlastUdivSpec, true⟩
  , ⟨"bv_blast_umod", [i64, i32, i32, i32], [i32], Spec.OpsDivCpop.bvBlastUmodSpec, true⟩
  , ⟨"bv_blast_cpop", [i64, i32, i32], [i32], Spec.OpsDivCpop.bvBlastCpopSpec, true⟩
  , ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], kissatSolveBytesUnsatSpec, true⟩ ]

/-- Signature list of `Spec.Driver.specs` matches `Src.Driver.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Driver.specs.map SpecEntry.sig = Src.Driver.fns.map Fn.sig := rfl

private theorem dep_has (nm : Sym) {Γ : Env} (hDeps : Γ.Sat deps)
    {as bs : List Ty} {sp : Spec as bs}
    (hmem : (⟨nm, as, bs, sp, true⟩ : SpecEntry) ∈ deps) (hx : sp.XFree) :
    Γ.Has nm sp :=
  Env.Sat.has hDeps hmem hx

/-- Canonical segment certificate for `Bitblast.Src.Driver` (`7` functions, `37` externs). -/
public theorem cert :
    SegCert deps Src.Driver.fns Spec.Driver.specs := fun Γ hDeps hOwn => by
  have hRead := dep_has "bv_read_u32" hDeps (by simp [deps]) bvReadU32Spec_xfree
  have hCount := dep_has "bv_count_atoms" hDeps (by simp [deps]) bvCountAtomsSpec_xfree
  have hValidate := dep_has "bv_validate" hDeps (by simp [deps]) bvValidateSpec_xfree
  have hAigInit := dep_has "bv_aig_init" hDeps (by simp [deps]) bvAigInitSpec_xfree
  have hMkAnd := dep_has "bv_mk_and" hDeps (by simp [deps]) bvMkAndSpec_xfree
  have hAigNot := dep_has "bv_aig_not" hDeps (by simp [deps]) bvAigNotSpec_xfree
  have hAigOr := dep_has "bv_aig_or" hDeps (by simp [deps]) bvAigOrSpec_xfree
  have hAigXor := dep_has "bv_aig_xor" hDeps (by simp [deps]) bvAigXorSpec_xfree
  have hAigBeq := dep_has "bv_aig_beq" hDeps (by simp [deps]) bvAigBeqSpec_xfree
  have hAigIte := dep_has "bv_aig_ite" hDeps (by simp [deps]) bvAigIteSpec_xfree
  have hLitsAlloc := dep_has "bv_lits_alloc" hDeps (by simp [deps]) bvLitsAllocSpec_xfree
  have hCoi := dep_has "bv_coi_mark" hDeps (by simp [deps]) bvCoiMarkSpec_xfree
  have hDimacs := dep_has "bv_dimacs_write" hDeps (by simp [deps]) bvDimacsWriteSpec_xfree
  have hExtract := dep_has "bv_blast_extract" hDeps (by simp [deps])
    Spec.OpsCore.bvBlastExtractSpec_xfree
  have hAppend := dep_has "bv_blast_append" hDeps (by simp [deps])
    Spec.OpsCore.bvBlastAppendSpec_xfree
  have hNot := dep_has "bv_blast_not" hDeps (by simp [deps]) Spec.OpsCore.bvBlastNotSpec_xfree
  have hAnd := dep_has "bv_blast_and" hDeps (by simp [deps]) Spec.OpsCore.bvBlastAndSpec_xfree
  have hOr := dep_has "bv_blast_or" hDeps (by simp [deps]) Spec.OpsCore.bvBlastOrSpec_xfree
  have hXor := dep_has "bv_blast_xor" hDeps (by simp [deps]) Spec.OpsCore.bvBlastXorSpec_xfree
  have hAdd := dep_has "bv_blast_add" hDeps (by simp [deps]) Spec.OpsCore.bvBlastAddSpec_xfree
  have hEq := dep_has "bv_blast_eq" hDeps (by simp [deps]) Spec.OpsCore.bvBlastEqSpec_xfree
  have hUlt := dep_has "bv_blast_ult" hDeps (by simp [deps]) Spec.OpsCore.bvBlastUltSpec_xfree
  have hGetLsbD := dep_has "bv_blast_get_lsb_d" hDeps (by simp [deps])
    Spec.OpsCore.bvBlastGetLsbDSpec_xfree
  have hRep := dep_has "bv_blast_replicate" hDeps (by simp [deps])
    Spec.OpsShiftMul.bvBlastReplicateSpec_xfree
  have hRotl := dep_has "bv_blast_rotl" hDeps (by simp [deps])
    Spec.OpsShiftMul.bvBlastRotlSpec_xfree
  have hRotr := dep_has "bv_blast_rotr" hDeps (by simp [deps])
    Spec.OpsShiftMul.bvBlastRotrSpec_xfree
  have hAshrc := dep_has "bv_blast_ashrc" hDeps (by simp [deps])
    Spec.OpsShiftMul.bvBlastAshrcSpec_xfree
  have hRev := dep_has "bv_blast_reverse" hDeps (by simp [deps])
    Spec.OpsShiftMul.bvBlastReverseSpec_xfree
  have hShl := dep_has "bv_blast_shl" hDeps (by simp [deps]) Spec.OpsShiftMul.bvBlastShlSpec_xfree
  have hUshr := dep_has "bv_blast_ushr" hDeps (by simp [deps])
    Spec.OpsShiftMul.bvBlastUshrSpec_xfree
  have hAshr := dep_has "bv_blast_ashr" hDeps (by simp [deps])
    Spec.OpsShiftMul.bvBlastAshrSpec_xfree
  have hMul := dep_has "bv_blast_mul" hDeps (by simp [deps]) Spec.OpsShiftMul.bvBlastMulSpec_xfree
  have hClz := dep_has "bv_blast_clz" hDeps (by simp [deps]) Spec.OpsShiftMul.bvBlastClzSpec_xfree
  have hUdiv := dep_has "bv_blast_udiv" hDeps (by simp [deps]) Spec.OpsDivCpop.bvBlastUdivSpec_xfree
  have hUmod := dep_has "bv_blast_umod" hDeps (by simp [deps]) Spec.OpsDivCpop.bvBlastUmodSpec_xfree
  have hCpop := dep_has "bv_blast_cpop" hDeps (by simp [deps]) Spec.OpsDivCpop.bvBlastCpopSpec_xfree
  have hKissat := dep_has "kissat_solve_bytes" hDeps (by simp [deps])
    kissatSolveBytesUnsatSpec_xfree
  have hCore := Spec.Driver.has_bv_eval_ops_core hOwn
  have hShiftMul := Spec.Driver.has_bv_eval_ops_shift_mul hOwn
  have hDivCpop := Spec.Driver.has_bv_eval_ops_div_cpop hOwn
  have hNode := Spec.Driver.has_bv_eval_node hOwn
  have hEvalProg := Spec.Driver.has_bv_eval_program hOwn
  have hInit := Spec.Driver.has_bv_init_workspace hOwn
  simp only [Src.Driver.fns, Src.Driver.driver_fns, Spec.Driver.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_eval_ops_core_wp Γ hRead hLitsAlloc hExtract hAnd hOr hXor hAdd hNot
      hAppend hEq hUlt hGetLsbD⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_eval_ops_shift_mul_wp Γ hRead hRotl hRotr hAshrc hRev hClz hRep hShl hUshr
      hAshr hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_eval_ops_div_cpop_wp Γ hRead hUdiv hUmod hCpop⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_eval_node_wp Γ hRead hMkAnd hAigNot hAigOr hAigXor hAigBeq hAigIte hCore
      hShiftMul hDivCpop⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_eval_program_wp Γ hNode⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_init_workspace_wp Γ hRead hCount hAigInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_solve_bytes_wp Γ hValidate hInit hEvalProg hCoi hDimacs hKissat⟩,
    trivial⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
