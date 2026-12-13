/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.Base

/-!
# Specification of `kissat_analyze_failed_literal`
(`Spec.Analyze.kissat_analyze_failed_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Analyze

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed, `24` arrays + `M6HdrExt`) specification of
`kissat_analyze_failed_literal(h)`: chronological failed-literal conflict analysis at decision
level `1` over a cut trail, preserving W2b `M6HdrExt` words. -/
@[expose] def anaFailedLitSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr)
      (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      FailedLitPre F0 F_cur cut hp h ext vs ∧
      (FailedLitMem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        FailedLitPost F0 F_cur hp h h' ext ext' vs vs' r →
        (FailedLitMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem anaFailedLitSpec_xfree : Spec.XFree anaFailedLitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Analyze
