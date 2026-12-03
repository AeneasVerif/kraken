/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Src.Driver
public import LeanQbe.T.Examples.Cec.Spec.Driver
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_rd32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_next_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_strash_step
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_init_kitten
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_equiv_sat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_fold_miter_xor
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_output_sat
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_check_equiv_sim
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_compute_layout
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_init_tables
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_parse_gates
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_parse_outs
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_parse_problem
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_eval_orig_cex
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_check_cex_pi
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_exec_hint_op
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_check_empty_hints
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_init_ctx
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_run_ctx
import LeanQbe.T.Examples.Cec.Proofs.Driver.cec_check_bytes

/-!
# Segment Certificate Hub for `Cec.Src.Driver` (`Proofs.Driver`)

Upward-only hub establishing `specs_sigs` and `SegCert deps Src.Driver.cec_driver_fns
Spec.Driver.specs` from the `12` per-function leaf WP proofs under `Proofs/Driver/*.lean`
(`0` legacy `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Spec.Driver

/-- Extern dependency specification table (`10` rows) matching `Src.Driver` externs. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"cec_rd32", [i64], [i32], cecRd32Spec, true⟩
  , ⟨"cec_next_u32", [i64], [.bool, i32], cecNextU32Spec, true⟩
  , ⟨"cec_hint_u32", [i64], [.bool, i32], cecHintU32Spec, true⟩
  , ⟨"cec_strash_step", [i64, i32], [.bool], cecStrashStepSpec, true⟩
  , ⟨"cec_init_kitten", [i64], [.bool], cecInitKittenSpec, true⟩
  , ⟨"cec_cone_refute", [i64, i32, i32, i32, i64], [.bool], cecConeRefuteSpec, true⟩
  , ⟨"cec_check_equiv_sat",
      [i64, i32, i32, i32, i32], [.bool], cecCheckEquivSatSpec, true⟩
  , ⟨"cec_fold_miter_xor", [i64], [i32], cecFoldMiterXorSpec, true⟩
  , ⟨"cec_check_output_sat", [i64, i32], [.bool], cecCheckOutputSatSpec, true⟩
  , ⟨"cec_check_equiv_sim",
      [i64, i32, i32, i32, i32, i32], [.bool], cecCheckEquivSimSpec, true⟩ ]

/-- Signature list of `Spec.Driver.specs` matches `Src.Driver.cec_driver_fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Driver.specs.map SpecEntry.sig = Src.Driver.cec_driver_fns.map Fn.sig := rfl

private theorem dep_has (nm : Sym) {as bs : List Ty} (sp : Spec as bs)
    {Γ : Env} (hDeps : Γ.Sat deps)
    (hmem : (⟨nm, as, bs, sp, true⟩ : SpecEntry) ∈ deps) (hx : sp.XFree) :
    Γ.Has nm sp :=
  Env.Sat.has hDeps hmem hx

private theorem own_has (nm : Sym) {as bs : List Ty} (sp : Spec as bs)
    {Γ : Env} (hOwn : Γ.Sat Spec.Driver.specs)
    (hmem : (⟨nm, as, bs, sp, true⟩ : SpecEntry) ∈ Spec.Driver.specs) (hx : sp.XFree) :
    Γ.Has nm sp :=
  Env.Sat.has hOwn hmem hx

/-- Canonical segment certificate for `Cec.Src.Driver` (`12` functions, `9` externs). -/
public theorem cert :
    SegCert deps Src.Driver.cec_driver_fns Spec.Driver.specs := fun Γ hDeps hOwn => by
  have hRd32 := dep_has "cec_rd32" cecRd32Spec hDeps (by simp [deps]) (by xfree)
  have hNext := dep_has "cec_next_u32" cecNextU32Spec hDeps (by simp [deps]) (by xfree)
  have hHint := dep_has "cec_hint_u32" cecHintU32Spec hDeps (by simp [deps]) (by xfree)
  have hStrash := dep_has "cec_strash_step" cecStrashStepSpec hDeps (by simp [deps]) (by xfree)
  have hKitten := dep_has "cec_init_kitten" cecInitKittenSpec hDeps (by simp [deps]) (by xfree)
  have hRefute := dep_has "cec_cone_refute" cecConeRefuteSpec hDeps (by simp [deps]) (by xfree)
  have hEqSat :=
    dep_has "cec_check_equiv_sat" cecCheckEquivSatSpec hDeps (by simp [deps]) (by xfree)
  have hFold := dep_has "cec_fold_miter_xor" cecFoldMiterXorSpec hDeps (by simp [deps]) (by xfree)
  have hOutSat :=
    dep_has "cec_check_output_sat" cecCheckOutputSatSpec hDeps (by simp [deps]) (by xfree)
  have hEqSim :=
    dep_has "cec_check_equiv_sim" cecCheckEquivSimSpec hDeps (by simp [deps]) (by xfree)
  have hLay :=
    own_has "cec_compute_layout" cecComputeLayoutSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hTab :=
    own_has "cec_init_tables" cecInitTablesSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hGates :=
    own_has "cec_parse_gates" cecParseGatesSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hOuts :=
    own_has "cec_parse_outs" cecParseOutsSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hParse :=
    own_has "cec_parse_problem" cecParseProblemSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hEval :=
    own_has "cec_eval_orig_cex" cecEvalOrigCexSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hCex :=
    own_has "cec_check_cex_pi" cecCheckCexPiSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hExec :=
    own_has "cec_exec_hint_op" cecExecHintOpSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hEmpty :=
    own_has "cec_check_empty_hints" cecCheckEmptyHintsSpec hOwn
      (by simp [Spec.Driver.specs]) (by xfree)
  have hInit := own_has "cec_init_ctx" cecInitCtxSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  have hRun := own_has "cec_run_ctx" cecRunCtxSpec hOwn (by simp [Spec.Driver.specs]) (by xfree)
  simp only [Src.Driver.cec_driver_fns, Spec.Driver.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, cec_compute_layout_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_init_tables_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_parse_gates_wp Γ hNext⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_parse_outs_wp Γ hNext⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_parse_problem_wp Γ hNext hLay hTab hGates hOuts⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_eval_orig_cex_wp Γ hRd32⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_check_cex_pi_wp Γ hHint hEval⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_exec_hint_op_wp Γ hHint hStrash hEqSat hEqSim hOutSat hCex⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_check_empty_hints_wp Γ hStrash hFold hRefute⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_init_ctx_wp Γ hHint hParse hKitten⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_run_ctx_wp Γ hExec hEmpty⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_check_bytes_wp Γ hInit hRun⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.Driver
