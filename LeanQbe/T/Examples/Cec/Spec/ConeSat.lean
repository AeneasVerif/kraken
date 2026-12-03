/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_map_local
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_assign_cone_vars
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_init_kitten
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_fill_gate_lits
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute_kitten
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_dimacs_bytes
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_write_cone_dimacs
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute_kissat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_equiv_sat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_fold_miter_xor
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_output_sat
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `ConeSat` (`Spec.ConeSat`)

Re-exports all `13` per-function `ConeSat` contracts matching `Src.ConeSat.cec_cone_fns` 1-to-1
(`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T

/-- Canonical `13`-row `SpecEntry` table matching `Src.ConeSat.cec_cone_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_map_local", [i64, i32, i32], [i32, i32], cecMapLocalSpec, true⟩
  , ⟨"cec_clear_local", [i64, i32], [], cecClearLocalSpec, true⟩
  , ⟨"cec_assign_cone_vars", [i64, i32, i32, i32], [.bool, i32], cecAssignConeVarsSpec, true⟩
  , ⟨"cec_init_kitten", [i64], [.bool], cecInitKittenSpec, true⟩
  , ⟨"cec_fill_gate_lits", [i64, i64, i32, i64], [], cecFillGateLitsSpec, true⟩
  , ⟨"cec_cone_refute_kitten",
      [i64, i32, i32, i32, i32, i64], [.bool], cecConeRefuteKittenSpec, true⟩
  , ⟨"cec_cone_dimacs_bytes",
      [i64, i32, i32, i32, i32], [i64], cecConeDimacsBytesSpec, true⟩
  , ⟨"cec_write_cone_dimacs",
      [i64, i32, i32, i32, i32], [i64], cecWriteConeDimacsSpec, true⟩
  , ⟨"cec_cone_refute_kissat",
      [i64, i32, i32, i32, i32], [.bool], cecConeRefuteKissatSpec, true⟩
  , ⟨"cec_cone_refute", [i64, i32, i32, i32, i64], [.bool], cecConeRefuteSpec, true⟩
  , ⟨"cec_check_equiv_sat",
      [i64, i32, i32, i32, i32], [.bool], cecCheckEquivSatSpec, true⟩
  , ⟨"cec_fold_miter_xor", [i64], [i32], cecFoldMiterXorSpec, true⟩
  , ⟨"cec_check_output_sat", [i64, i32], [.bool], cecCheckOutputSatSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.ConeSat
