/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.Base

/-!
# Specification of `kissat_analyze_core` (`Spec.Analyze.kissat_analyze_core`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Analyze

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed, `35` arrays + `M6HdrExt`) specification of
`kissat_analyze_core(h)`: iterative 1-UIP conflict analysis with OTFS, tier-limit updates,
minimization/shrinking, and clause learning (`0`: OTFS/OOM, `1`: learned & backtracked to lower
level, `20`: `F0.Unsat`). -/
@[expose] def analyzeCoreSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      AnalyzePre F0 F_cur hp h ext vs ∧
      0 < h.cur_level.toNat ∧
      (AnalyzeMem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        AnalyzePost F0 F_cur hp h h' ext' vs vs' r →
        (AnalyzeMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem analyzeCoreSpec_xfree : Spec.XFree analyzeCoreSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Analyze
