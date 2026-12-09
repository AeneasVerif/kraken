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

private theorem dep_cons {Γ : Env} {nm : Sym} {as bs : List Ty} {sp : Spec as bs}
    {es : List SpecEntry} (h : Γ.Sat (⟨nm, as, bs, sp, true⟩ :: es)) (hx : sp.XFree) :
    Γ.Has nm sp ∧ Γ.Sat es :=
  ⟨Env.Sat.has h List.mem_cons_self hx, fun x hx' => h x (.tail _ hx')⟩

/-- Canonical segment certificate for `Bitblast.Src.Driver` (`7` functions, `37` externs). -/
public theorem cert :
    SegCert deps Src.Driver.fns Spec.Driver.specs := fun Γ hDeps hOwn => by
  dsimp only [deps] at hDeps
  obtain ⟨hRead, hDeps⟩ := dep_cons hDeps bvReadU32Spec_xfree
  obtain ⟨hCount, hDeps⟩ := dep_cons hDeps bvCountAtomsSpec_xfree
  obtain ⟨hValidate, hDeps⟩ := dep_cons hDeps bvValidateSpec_xfree
  obtain ⟨hAigInit, hDeps⟩ := dep_cons hDeps bvAigInitSpec_xfree
  obtain ⟨hMkAnd, hDeps⟩ := dep_cons hDeps bvMkAndSpec_xfree
  obtain ⟨hAigNot, hDeps⟩ := dep_cons hDeps bvAigNotSpec_xfree
  obtain ⟨hAigOr, hDeps⟩ := dep_cons hDeps bvAigOrSpec_xfree
  obtain ⟨hAigXor, hDeps⟩ := dep_cons hDeps bvAigXorSpec_xfree
  obtain ⟨hAigBeq, hDeps⟩ := dep_cons hDeps bvAigBeqSpec_xfree
  obtain ⟨hAigIte, hDeps⟩ := dep_cons hDeps bvAigIteSpec_xfree
  obtain ⟨hLitsAlloc, hDeps⟩ := dep_cons hDeps bvLitsAllocSpec_xfree
  obtain ⟨hCoi, hDeps⟩ := dep_cons hDeps bvCoiMarkSpec_xfree
  obtain ⟨hDimacs, hDeps⟩ := dep_cons hDeps bvDimacsWriteSpec_xfree
  obtain ⟨hExtract, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastExtractSpec_xfree
  obtain ⟨hAppend, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastAppendSpec_xfree
  obtain ⟨hNot, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastNotSpec_xfree
  obtain ⟨hAnd, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastAndSpec_xfree
  obtain ⟨hOr, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastOrSpec_xfree
  obtain ⟨hXor, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastXorSpec_xfree
  obtain ⟨hAdd, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastAddSpec_xfree
  obtain ⟨hEq, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastEqSpec_xfree
  obtain ⟨hUlt, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastUltSpec_xfree
  obtain ⟨hGetLsbD, hDeps⟩ := dep_cons hDeps Spec.OpsCore.bvBlastGetLsbDSpec_xfree
  obtain ⟨hRep, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastReplicateSpec_xfree
  obtain ⟨hRotl, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastRotlSpec_xfree
  obtain ⟨hRotr, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastRotrSpec_xfree
  obtain ⟨hAshrc, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastAshrcSpec_xfree
  obtain ⟨hRev, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastReverseSpec_xfree
  obtain ⟨hShl, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastShlSpec_xfree
  obtain ⟨hUshr, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastUshrSpec_xfree
  obtain ⟨hAshr, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastAshrSpec_xfree
  obtain ⟨hMul, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastMulSpec_xfree
  obtain ⟨hClz, hDeps⟩ := dep_cons hDeps Spec.OpsShiftMul.bvBlastClzSpec_xfree
  obtain ⟨hUdiv, hDeps⟩ := dep_cons hDeps Spec.OpsDivCpop.bvBlastUdivSpec_xfree
  obtain ⟨hUmod, hDeps⟩ := dep_cons hDeps Spec.OpsDivCpop.bvBlastUmodSpec_xfree
  obtain ⟨hCpop, hDeps⟩ := dep_cons hDeps Spec.OpsDivCpop.bvBlastCpopSpec_xfree
  obtain ⟨hKissat, _⟩ := dep_cons hDeps kissatSolveBytesUnsatSpec_xfree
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
