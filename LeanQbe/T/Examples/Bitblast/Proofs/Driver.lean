/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.Driver
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Spec.Validate
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_core
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_shift_mul
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_ops_div_cpop
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_node
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_eval_program
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_init_workspace
import LeanQbe.T.Examples.Bitblast.Proofs.Driver.bv_solve_bytes
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# Segment Certificate Hub for `Bitblast.Src.Driver` (`Proofs.Driver`)

Upward-only hub establishing `Spec.Driver.{specs_nodup,specs_noExit,specs_xfree}`, `specs_sigs`,
and `SegCert deps Src.Driver.fns Spec.Driver.specs` from the `7` per-function leaf WP proofs
under `Proofs/Driver/*.lean` (`0` `public section`, `0` legacy `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Driver

open LeanQbe.T

public theorem bvEvalProgramSpec_xfree : bvEvalProgramSpec.XFree := fun _ _ _ _ _ h => h

public theorem bvInitWorkspaceSpec_xfree : bvInitWorkspaceSpec.XFree := fun _ _ _ _ _ h => h

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fun _ _ _ _ _ h => h

public theorem own_has {Γ : Env} (hOwn : Γ.Sat specs) (i : Nat)
    {e : SpecEntry} (he : specs[i]? = some e) : Γ.Has e.name e.spec :=
  Env.Sat.has hOwn (List.mem_of_getElem? he) (specs_xfree e (List.mem_of_getElem? he))

public theorem has_bv_eval_program {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_eval_program" bvEvalProgramSpec :=
  own_has h 4 rfl

public theorem has_bv_init_workspace {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_init_workspace" bvInitWorkspaceSpec :=
  own_has h 5 rfl

end LeanQbe.T.Examples.Bitblast.Spec.Driver

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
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

/-- Canonical segment certificate for `Bitblast.Src.Driver` (`7` functions, `37` externs). -/
public theorem cert :
    SegCert deps Src.Driver.fns Spec.Driver.specs := fun Γ hDeps hOwn => by
  dsimp only [deps] at hDeps
  obtain ⟨hRead, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hCount, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hValidate, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAigInit, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hMkAnd, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAigNot, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAigOr, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAigXor, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAigBeq, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAigIte, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hLitsAlloc, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hCoi, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hDimacs, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hExtract, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAppend, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hNot, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAnd, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hOr, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hXor, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAdd, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hEq, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hUlt, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hGetLsbD, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hRep, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hRotl, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hRotr, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAshrc, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hRev, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hShl, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hUshr, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAshr, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hMul, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hClz, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hUdiv, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hUmod, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hCpop, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hKissat, _⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  have hCore := own_has hOwn 0 rfl
  have hShiftMul := own_has hOwn 1 rfl
  have hDivCpop := own_has hOwn 2 rfl
  have hNode := own_has hOwn 3 rfl
  have hEvalProg := own_has hOwn 4 rfl
  have hInit := own_has hOwn 5 rfl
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
