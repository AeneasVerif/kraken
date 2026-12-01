/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_certify_unit
import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_certify_unit
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFb
import LeanQbe.T.Examples.Kissat.Proof.Definition.Cert

/-!
# Soundness & Axiom Audit Test for Definition DFb (`kissat_def_certify_unit`)
(`KissatDefFbSpecTest`)

Verifies:
1. Canonical FrameCalc WP proof `Proofs.Definition.kissat_def_certify_unit_wp` against
   `Spec.Definition.defCertifyUnitSpec`.
2. Legacy compatibility shim `Proof.Definition.ShimFb.kissat_def_certify_unit_impl` and
   `Proof.Definition.cert`.
3. `XFree` for all `FbCallees` contracts (`kittenInitUnitSpecWith`, `kittenAddClauseUnitSpecWith`,
   `kittenSolveUnitSpecWith`, `fbAssignUnitSpecWith`).
4. `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatDefFbSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem def_certify_unit_seg_cert :
    SegCert Proof.Definition.Spec.deps Src.Definition.fns Proof.Definition.Spec.specs :=
  Proof.Definition.cert

#print axioms Proofs.Definition.kissat_def_certify_unit_wp
#print axioms Proofs.Definition.kissat_def_certify_unit_wp_framed
#print axioms Proof.Definition.ShimFb.kissat_def_certify_unit_impl
#print axioms def_certify_unit_seg_cert
#print axioms Proofs.Definition.kittenInitUnitSpecWith_xfree
#print axioms Proofs.Definition.kittenAddClauseUnitSpecWith_xfree
#print axioms Proofs.Definition.kittenSolveUnitSpecWith_xfree
#print axioms Proofs.Definition.fbAssignUnitSpecWith_xfree

end LeanQbeTest.T.KissatDefFbSpecTest
