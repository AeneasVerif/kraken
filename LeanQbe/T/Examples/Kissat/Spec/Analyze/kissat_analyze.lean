/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.Base

/-!
# Specification of `kissat_analyze` (`Spec.Analyze.kissat_analyze`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Analyze

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed, `35` arrays + `M6HdrExt`) specification of
`kissat_analyze(h)`: top-level conflict analysis entry point handling level-`0` UNSAT,
decision-rate updates outside probing, and `kissat_analyze_core` (`0`: OTFS/OOM, `1`: learned &
backtracked to lower level, `20`: `F0.Unsat`). -/
@[expose] def analyzeSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzePre F0 F_cur hp h ext vs ∧
      (AnalyzeMem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        AnalyzePost F0 F_cur hp h h' ext' vs vs' r →
        (AnalyzeMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem analyzeSpec_xfree : Spec.XFree analyzeSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Analyze
