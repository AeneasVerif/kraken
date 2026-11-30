/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.Base
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_compute_layout
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_tables
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_gates
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_outs
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_problem
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_eval_orig_cex
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_cex_pi
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_exec_hint_op
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_empty_hints
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_ctx
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_run_ctx
public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_check_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Driver` (`Spec.Driver`)

Re-exports all `12` per-function `Driver` contracts matching `Src.Driver.cec_driver_fns` 1-to-1
(`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T

/-- Canonical `12`-row `SpecEntry` table matching `Src.Driver.cec_driver_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_compute_layout", [i64], [.bool], cecComputeLayoutSpec, true⟩
  , ⟨"cec_init_tables", [i64], [], cecInitTablesSpec, true⟩
  , ⟨"cec_parse_gates", [i64], [.bool], cecParseGatesSpec, true⟩
  , ⟨"cec_parse_outs", [i64], [.bool], cecParseOutsSpec, true⟩
  , ⟨"cec_parse_problem", [i64], [.bool], cecParseProblemSpec, true⟩
  , ⟨"cec_eval_orig_cex", [i64, i32, i64], [.bool], cecEvalOrigCexSpec, true⟩
  , ⟨"cec_check_cex_pi", [i64, i32], [.bool], cecCheckCexPiSpec, true⟩
  , ⟨"cec_exec_hint_op", [i64], [.bool], cecExecHintOpSpec, true⟩
  , ⟨"cec_check_empty_hints", [i64], [.bool], cecCheckEmptyHintsSpec, true⟩
  , ⟨"cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64], cecInitCtxSpec, true⟩
  , ⟨"cec_run_ctx", [i64], [i64], cecRunCtxSpec, true⟩
  , ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], cecCheckBytesSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.Driver
