/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# FrameCalc WP Proof of `kissat_dec_clause_count` (`Proofs.Limits.kissat_dec_clause_count`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits

/-- FrameCalc WP soundness proof for `kissat_dec_clause_count` against
`Spec.Limits.decClauseCountSpec`. -/
public theorem kissat_dec_clause_count_wp (_Γ : Env) :
    ∀ a m Q X, decClauseCountSpec a m Q X → Func.wp _Γ kissat_dec_clause_count_body a m Q X := by
  rintro ⟨hp, hdr, ⟨⟩⟩ m Q X ⟨h, R, hm, hQ⟩
  unfold Func.wp kissat_dec_clause_count_body
  dsimp only [FullHdr.At] at hm
  sym =>
    fsteps
    · ftactic =>
        dsimp only [decClauseCountHdr, FullHdr.At]
        have h1 : (hdr &&& 0x00080000#32) ≠ 0#32 := by bv_alg
        simp only [eq_true h1, ↓reduceIte]; exact hm
    · ftactic =>
        dsimp only [decClauseCountHdr, FullHdr.At]
        have h1 : ¬ (hdr &&& 0x00080000#32) ≠ 0#32 := by bv_alg
        have h2 : (hdr &&& 0x00400000#32) ≠ 0#32 := by bv_alg
        have h3 : 0#64 < h.num_redundant := by bv_alg
        simp only [eq_false h1, eq_true h2, eq_true h3, ↓reduceIte]
        exact ‹(Eq _ ⋆ R) _›
    · ftactic =>
        dsimp only [decClauseCountHdr, FullHdr.At]
        have h1 : ¬ (hdr &&& 0x00080000#32) ≠ 0#32 := by bv_alg
        have h2 : (hdr &&& 0x00400000#32) ≠ 0#32 := by bv_alg
        have h3 : ¬ 0#64 < h.num_redundant := by bv_alg
        simp only [eq_false h1, eq_true h2, eq_false h3, ↓reduceIte]; exact hm
    · ftactic =>
        dsimp only [decClauseCountHdr, FullHdr.At]
        have h1 : ¬ (hdr &&& 0x00080000#32) ≠ 0#32 := by bv_alg
        have h2 : ¬ (hdr &&& 0x00400000#32) ≠ 0#32 := by bv_alg
        have h3 : 0#64 < h.num_irred := by bv_alg
        simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte]
        exact ‹(Eq _ ⋆ R) _›
    · ftactic =>
        dsimp only [decClauseCountHdr, FullHdr.At]
        have h1 : ¬ (hdr &&& 0x00080000#32) ≠ 0#32 := by bv_alg
        have h2 : ¬ (hdr &&& 0x00400000#32) ≠ 0#32 := by bv_alg
        have h3 : ¬ 0#64 < h.num_irred := by bv_alg
        simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte]; exact hm

end LeanQbe.T.Examples.Kissat.Proofs.Limits
