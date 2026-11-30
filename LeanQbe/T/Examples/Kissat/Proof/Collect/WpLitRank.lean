/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Collect.Tactics
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# Literal Rank WP Proof (`Proof.Collect.WpLitRank`)

Canonical `Func.wp` proof for `kissat_collect_lit_rank` from `Src.Collect`.
(`kissat_mark_reason_clauses*` moved to `Proofs.Collect.*`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Collect

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
open scoped LeanQbe.T.Examples.Kissat.Proof.Collect.M6Tactics1

public theorem kissat_collect_lit_rank_wp (Γ : Env) :
    ∀ a m Q X, fullLitRankSpec a m Q X → Func.wp Γ kissat_collect_lit_rank_body a m Q X := by
  rintro ⟨vals_ptr, lvl_ptr, l, ⟨⟩⟩ m Q X ⟨vals, lvl, R, hl_v, hl_l, hm, hQ⟩
  have hsh : (l >>> 1#32).toNat = l.toNat / 2 := bv32_shr1_toNat l
  have hsh_l : (l >>> 1#32).toNat < lvl.length := by rw [hsh]; exact hl_l
  m6_steps <;> exact hQ _

end LeanQbe.T.Examples.Kissat.Proof.Collect
