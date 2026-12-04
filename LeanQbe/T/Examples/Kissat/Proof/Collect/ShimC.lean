/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_collect_lit_rank
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_collect_lit_rank

/-!
# FrameCalc Bridge Shim for `Collect` Leaf (`Proof.Collect.ShimC`)

Bridges `Proof.Spec.fullLitRankSpec` to `Spec.Collect.collectLitRankSpec` (`Proofs.Collect`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Collect.ShimC

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proof.Spec

/-- Legacy entailment for `kissat_collect_lit_rank`. -/
public theorem collectLitRank_legacy_le :
    fullLitRankSpec.Le collectLitRankSpec := by
  rintro ⟨vals_ptr, lvl_ptr, l, ⟨⟩⟩ m Q X ⟨vals, lvl, R, hl_v, hl_l, hm, hQ⟩
  exact ⟨vals, lvl, R, hl_v, hl_l, hm, hQ⟩

/-- Adapter discharging `fullLitRankSpec` via `Proofs.Collect.kissat_collect_lit_rank_wp`. -/
public theorem collectLitRank_of_proofs (Γ : Env) :
    ∀ xs m Q X, fullLitRankSpec xs m Q X →
      Func.wp Γ Src.Collect.kissat_collect_lit_rank_body xs m Q X := fun xs m Q X h =>
  Proofs.Collect.kissat_collect_lit_rank_wp Γ xs m Q X (collectLitRank_legacy_le xs m Q X h)

end LeanQbe.T.Examples.Kissat.Proof.Collect.ShimC
