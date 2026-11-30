/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Header.Base
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_rd32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_rd32_at
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_next_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Header` (`Spec.Header`)

Re-exports all `6` per-function `Header` contracts matching `Src.Header.cec_hdr_fns` 1-to-1
(`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T

/-- Canonical `6`-row `SpecEntry` table matching `Src.Header.cec_hdr_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_rd32", [i64], [i32], cecRd32Spec, true⟩
  , ⟨"cec_rd32_at", [i64, i64], [.bool, i32], cecRd32AtSpec, true⟩
  , ⟨"cec_next_u32", [i64], [.bool, i32], cecNextU32Spec, true⟩
  , ⟨"cec_hint_u32", [i64], [.bool, i32], cecHintU32Spec, true⟩
  , ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩
  , ⟨"cec_read_cone", [i64, i32], [.bool], cecReadConeSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.Header
