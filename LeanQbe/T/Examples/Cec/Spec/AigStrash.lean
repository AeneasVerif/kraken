/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_mk_and
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_aig_xor
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_aig_or
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.cec_strash_step
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `AigStrash` (`Spec.AigStrash`)

Re-exports all `4` per-function `AigStrash` contracts matching `Src.AigStrash.cec_strash_fns`
1-to-1 (`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.AigStrash

open LeanQbe.T

/-- Canonical `4`-row `SpecEntry` table matching `Src.AigStrash.cec_strash_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_mk_and", [i64, i32, i32], [i32], cecMkAndSpec, true⟩
  , ⟨"cec_aig_xor", [i64, i32, i32], [i32], cecAigXorSpec, true⟩
  , ⟨"cec_aig_or", [i64, i32, i32], [i32], cecAigOrSpec, true⟩
  , ⟨"cec_strash_step", [i64, i32], [.bool], cecStrashStepSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.AigStrash
