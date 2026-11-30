/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.Base

/-!
# Specification of `kissat_restore_bump_analyzed_mode`
(`Spec.Analyze.kissat_restore_bump_analyzed_mode`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Analyze

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed, `17` arrays + `M6HdrExt`) specification of
`kissat_restore_bump_analyzed_mode(h, allow_reasons)`: restores and bumps analyzed variables and
clears `min_clr_len` outside probing, preserving W2b `M6HdrExt` words and all core fields except
`mark`, `min_clr_len`, and `repr`. -/
@[expose] def restoreBumpAnaModeSpec : Spec [i64, .bool] [] :=
  fun (hp, _allow_reasons, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      RestoreBumpPre hp h ext vs ∧
      (RestoreBumpMem hp h ext vs ⋆ R) m ∧
      ∀ h' ext' vs' m',
        RestoreBumpPost hp h h' ext ext' vs vs' →
        (RestoreBumpMem hp h' ext' vs' ⋆ R) m' →
        Q () m'

theorem restoreBumpAnaModeSpec_xfree : Spec.XFree restoreBumpAnaModeSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Analyze
