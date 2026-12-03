/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_collect_lit_rank
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_collect_lit_rank`
(`Proofs.Collect.kissat_collect_lit_rank`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

public theorem kissat_collect_lit_rank_wp (Γ : Env) :
    ∀ xs m Q X, collectLitRankSpec xs m Q X →
      Func.wp Γ kissat_collect_lit_rank_body xs m Q X := by
  rintro ⟨vals_ptr, lvl_ptr, l, ⟨⟩⟩ m Q X ⟨vals, lvl, R, hl_v, hl_l, hm, hQ⟩
  change BitVec 64 at vals_ptr lvl_ptr
  sym =>
    fsteps

end LeanQbe.T.Examples.Kissat.Proofs.Collect
