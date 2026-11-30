/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.Base

/-!
# Specification of `kissat_analyze_reason_side_literals`
(`Spec.Analyze.kissat_analyze_reason_side_literals`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Analyze

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`6`-array + `M6HdrExt`) specification of
`kissat_analyze_reason_side_literals(h)`: optional reason-side variable collection with delay and
decision-rate gating, modifying only `min_clr_len` and `search_ticks` in `FullHdr` and only `mark`
and `work_stk1` among Kissat arrays. -/
@[expose] def analyzeReasonsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (mrk : List (BitVec 8))
      (lvl rsns tmp ar ws1 : List (BitVec 32)) (R : Mem 64 → Prop),
      AnalyzeReasonsPre hp h ext mrk lvl rsns tmp ar ws1 ∧
      (AnalyzeReasonsMem hp h ext mrk lvl rsns tmp ar ws1 ⋆ R) m ∧
      ∀ mcl' ticks' ext' mrk' ws1' m',
        let h' := analyzeReasonsHdr h mcl' ticks'
        AnalyzeReasonsPost hp h ext ext' mrk mrk' ws1 ws1' mcl' →
        (AnalyzeReasonsMem hp h' ext' mrk' lvl rsns tmp ar ws1' ⋆ R) m' →
        Q () m'

theorem analyzeReasonsSpec_xfree : Spec.XFree analyzeReasonsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Analyze
