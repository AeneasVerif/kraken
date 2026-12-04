/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sift
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sort
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_bsearch_u64
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Legacy Spec Bridges for `Congruence` (`Proof.Congruence.Shim`)

Refinement bridges from `Proof.Congruence.Spec.*` (`array64`) to canonical FrameCalc specs in
`Spec.Congruence.*` for the `3` `WpIte0a` functions (`u64_sift`, `u64_sort`, `bsearch_u64`),
plus the reverse `.Le` adapter `congU64Sift_new_to_legacy` used by `kissat_congruence_u64_sort_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Congruence.Shim

open LeanQbe.T

/-- `24`: `kissat_congruence_u64_sift`. -/
public theorem congU64Sift_legacy_le :
    Proof.Congruence.Spec.fullCongU64SiftM7Spec.Le Spec.Congruence.congU64SiftSpec := by
  rintro ⟨a, st, n, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, h3, hh, hm, hQ⟩
  exact ⟨xs, R, h1, h2, h3, hh, hm, hQ⟩

/-- Reverse `.Le` adapter: `congU64SiftSpec` refines `fullCongU64SiftM7Spec`. -/
public theorem congU64Sift_new_to_legacy :
    Spec.Congruence.congU64SiftSpec.Le Proof.Congruence.Spec.fullCongU64SiftM7Spec := by
  rintro ⟨a, st, n, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, h3, hh, hm, hQ⟩
  exact ⟨xs, R, h1, h2, h3, hh, hm, hQ⟩

/-- `25`: `kissat_congruence_u64_sort`. -/
public theorem congU64Sort_legacy_le :
    Proof.Congruence.Spec.fullCongU64SortM7Spec.Le Spec.Congruence.congU64SortSpec := by
  rintro ⟨a, n, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, hm, hQ⟩
  exact ⟨xs, R, h1, h2, hm, hQ⟩

/-- `26`: `kissat_congruence_bsearch_u64`. -/
public theorem congBsearchU64_legacy_le :
    Proof.Congruence.Spec.fullCongBsearchU64M7Spec.Le Spec.Congruence.congBsearchU64Spec := by
  rintro ⟨a, lo, hi, key, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, h3, hs, hm, hQ⟩
  exact ⟨xs, R, h1, h2, h3, hs, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proof.Congruence.Shim
