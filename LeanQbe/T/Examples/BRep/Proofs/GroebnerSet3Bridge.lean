/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerBRepBridge
public import LeanQbe.T.Examples.BRep.Ref.Set3
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Subset B Algebraic-Geometry Bridge: `GroebnerBRepBridge` → `BRep.Ref.Set3`
  (`BRep/Proofs/GroebnerSet3Bridge.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) bridge connecting the verified `94`-function FLINT
Gröbner/Buchberger/Nullstellensatz kernel (`Flint.Proofs.GroebnerBRepBridge`) directly to
`BRep.Ref.Set3` (`Pt3`, `Set3`, `SetDisjoint3`, `SetEq3`) for L3 general algebraic/NURBS
surface-pair disjointness and exact surface coincidence!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-- **L3 Ideal Disjointness (`SetDisjoint3`):** `1 ∈ ⟨F1, F2⟩` certifies that the implicit
algebraic surfaces `ZeroLocusR3 F1` and `ZeroLocusR3 F2` are globally disjoint in `ℝ³`. -/
public theorem groebner_l3_pair_disjoint_set3_of_inIdealQ_one (F1 F2 : FmpzMpoly)
    (hF1 : F1.nvars = 3 ∧ mpolyIsCanonical F1)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hOne : InIdealQ [F1, F2] (mpolyOne 3)) :
    SetDisjoint3 (ZeroLocusR3 F1) (ZeroLocusR3 F2) := by
  intro p h1 h2
  have hGs : ∀ g ∈ ([F1, F2] : List FmpzMpoly), g.nvars = 3 ∧ mpolyIsCanonical g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hF1
    · exact hF2
  apply disjoint_R3_of_inIdealQ_one [F1, F2] hGs hOne
  refine ⟨p, fun g hg => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact h1
  · exact h2

/-- **L3 Nullstellensatz Disjointness (`SetDisjoint3`):** a valid `NullstellensatzCert`
for `1 ∈ √⟨F1, F2⟩` certifies `SetDisjoint3 (ZeroLocusR3 F1) (ZeroLocusR3 F2)`. -/
public theorem groebner_l3_pair_disjoint_set3_of_nullstellensatz (F1 F2 : FmpzMpoly)
    (c : NullstellensatzCert)
    (hF1 : F1.nvars = 3 ∧ mpolyIsCanonical F1)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hCert : NullstellensatzCert.Valid [F1, F2] (mpolyOne 3) c) :
    SetDisjoint3 (ZeroLocusR3 F1) (ZeroLocusR3 F2) := by
  intro p h1 h2
  have hGs : ∀ g ∈ ([F1, F2] : List FmpzMpoly), g.nvars = 3 ∧ mpolyIsCanonical g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hF1
    · exact hF2
  apply disjoint_R3_of_nullstellensatz_one [F1, F2] c hGs hCert
  refine ⟨p, fun g hg => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact h1
  · exact h2

/-- **L3 Face-Patch Disjointness (`SetDisjoint3`):** lifts a Nullstellensatz certificate on
two implicit surfaces directly to any two B-Rep face patches `S1 ⊆ V_ℝ(F1)` and
`S2 ⊆ V_ℝ(F2)`, feeding straight into `CertCheckV2`'s BVH cover-tree lift! -/
public theorem groebner_l3_faces_disjoint_set3_of_nullstellensatz
    (F1 F2 : FmpzMpoly) (c : NullstellensatzCert) (S1 S2 : Set3)
    (hF1 : F1.nvars = 3 ∧ mpolyIsCanonical F1)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hCert : NullstellensatzCert.Valid [F1, F2] (mpolyOne 3) c)
    (hSub1 : ∀ p, S1 p → ZeroLocusR3 F1 p)
    (hSub2 : ∀ p, S2 p → ZeroLocusR3 F2 p) :
    SetDisjoint3 S1 S2 := by
  have hSurf := groebner_l3_pair_disjoint_set3_of_nullstellensatz F1 F2 c hF1 hF2 hCert
  exact fun p h1 h2 => hSurf p (hSub1 p h1) (hSub2 p h2)

/-- **L3 Exact Surface Coincidence (`SetEq3`) via Nullstellensatz:** mutual radical membership
`F1 ∈ √⟨F2⟩` and `F2 ∈ √⟨F1⟩` yields `SetEq3 (ZeroLocusR3 F1) (ZeroLocusR3 F2)`. -/
public theorem groebner_l3_coincident_setEq3_of_nullstellensatz (F1 F2 : FmpzMpoly)
    (c1 c2 : NullstellensatzCert)
    (hF1 : F1.nvars = 3 ∧ mpolyIsCanonical F1)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hc1 : NullstellensatzCert.Valid [F2] F1 c1)
    (hc2 : NullstellensatzCert.Valid [F1] F2 c2) :
    SetEq3 (ZeroLocusR3 F1) (ZeroLocusR3 F2) :=
  surface_coincidence_R3_of_nullstellensatz F1 F2 c1 c2 hF1 hF2 hc1 hc2

/-- **L3 Exact Surface Coincidence (`SetEq3`) via Ideal Membership:** mutual ideal membership
`F1 ∈ ⟨F2⟩` and `F2 ∈ ⟨F1⟩` yields `SetEq3 (ZeroLocusR3 F1) (ZeroLocusR3 F2)`. -/
public theorem groebner_l3_coincident_setEq3_of_idealMem (F1 F2 : FmpzMpoly)
    (c1 c2 : IdealMemCert)
    (hF1 : F1.nvars = 3 ∧ mpolyIsCanonical F1)
    (hF2 : F2.nvars = 3 ∧ mpolyIsCanonical F2)
    (hc1 : IdealMemCert.Valid [F2] F1 c1)
    (hc2 : IdealMemCert.Valid [F1] F2 c2) :
    SetEq3 (ZeroLocusR3 F1) (ZeroLocusR3 F2) :=
  surface_coincidence_R3_of_idealMem F1 F2 c1 c2 hF1 hF2 hc1 hc2

#assert_std3 groebner_l3_pair_disjoint_set3_of_inIdealQ_one
#assert_std3 groebner_l3_pair_disjoint_set3_of_nullstellensatz
#assert_std3 groebner_l3_faces_disjoint_set3_of_nullstellensatz
#assert_std3 groebner_l3_coincident_setEq3_of_nullstellensatz
#assert_std3 groebner_l3_coincident_setEq3_of_idealMem

end LeanQbe.T.Examples.BRep.Proofs
