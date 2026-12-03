/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.Base
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_cut_word
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_map_cut_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_sim_chunk
public import LeanQbe.T.Examples.Cec.Spec.ConeSim.cec_check_equiv_sim
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `ConeSim` (`Spec.ConeSim`)

Re-exports all `4` per-function `ConeSim` contracts matching `Src.ConeSim.cec_sim_fns` 1-to-1
(`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSim

open LeanQbe.T

/-- Canonical `4`-row `SpecEntry` table matching `Src.ConeSim.cec_sim_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_sim_cut_word", [i32, i32], [i64], cecSimCutWordSpec, true⟩
  , ⟨"cec_sim_map_cut_cone", [i64, i32, i32], [.bool, i32], cecSimMapCutConeSpec, true⟩
  , ⟨"cec_sim_chunk", [i64, i32, i32, i32, i32, i32], [.bool], cecSimChunkSpec, true⟩
  , ⟨"cec_check_equiv_sim", [i64, i32, i32, i32, i32, i32], [.bool],
      cecCheckEquivSimSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.ConeSim
