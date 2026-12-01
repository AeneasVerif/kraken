/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Src.Bump
import LeanQbe.T.Examples.Kissat.Spec.Bump
import LeanQbe.T.Examples.Kissat.Proofs.Bump
import LeanQbe.T.Examples.Kissat.Proof.Bump.Spec
import LeanQbe.T.Examples.Kissat.Proof.Bump.Shim
import LeanQbe.T.Examples.Kissat.Proof.Bump.Cert

/-!
# Parity, Legacy Entailment & Certificate Tests for `Bump` (`KissatBumpSpecTest`)

Verifies:
1. `Spec.Bump.specs` and `Proof.Bump.Spec.specs` match `Src.Bump.fns` in length (`9`) and
   signatures, with `Nodup` names and `noExit = true`.
2. Legacy-to-canonical spec entailment (`oldSpec.Le newSpec`) across the 8 standalone/
   false-mode contracts exported by `Proof.Bump.Shim`.
3. Both canonical (`Proofs.Bump.cert`) and legacy (`Proof.Bump.cert`) `SegCert` certificates.
4. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatBumpSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

/-! ## 1. Table Length, Signature Parity, Uniqueness & `noExit` (`9` Functions) -/

theorem bump_specs_length :
    Spec.Bump.specs.length = Src.Bump.fns.length := rfl

theorem bump_specs_sigs :
    Spec.Bump.specs.map SpecEntry.sig = Src.Bump.fns.map Fn.sig := rfl

theorem bump_specs_nodup :
    (Spec.Bump.specs.map SpecEntry.name).Nodup := Proofs.Bump.specs_nodup

theorem bump_specs_noExit :
    Spec.Bump.specs.all SpecEntry.noExit = true := rfl

theorem legacy_bump_specs_length :
    Proof.Bump.Spec.specs.length = Src.Bump.fns.length := rfl

theorem legacy_bump_specs_sigs :
    Proof.Bump.Spec.specs.map SpecEntry.sig = Src.Bump.fns.map Fn.sig := rfl

/-! ## 2. Legacy-to-Canonical Spec Bridges (`Proof.Bump.Shim`) -/

theorem rescale_le :
    Proof.Bump.Spec.rescaleSpec.Le Spec.Bump.rescaleScoresSpec :=
  Proof.Bump.Shim.rescaleSpec_le

theorem bumpScoreIncrement_le :
    Proof.Bump.Spec.rescaleSpec.Le Spec.Bump.bumpScoreIncrementSpec :=
  Proof.Bump.Shim.bumpScoreIncrement_legacy_le

theorem bumpVar_le :
    Proof.Bump.Spec.bumpVarSpec.Le Spec.Bump.bumpVariableSpec :=
  Proof.Bump.Shim.bumpVarSpec_le

theorem queueRenumber_le :
    Proof.Bump.Spec.queueRenumberSpec.Le Spec.Bump.reassignQueueStampsSpec :=
  Proof.Bump.Shim.queueRenumberSpec_le

theorem queueMtf_le :
    Proof.Bump.Spec.queueMtfSpec.Le Spec.Bump.moveToFrontSpec :=
  Proof.Bump.Shim.queueMtfSpec_le

theorem anaSift_le :
    Proof.Bump.Spec.anaSiftSpec.Le Spec.Bump.bumpQueueSiftSpec :=
  Proof.Bump.Shim.anaSiftSpec_le

theorem sortAnaQs_le :
    Proof.Bump.Spec.sortAnaQsSpec.Le Spec.Bump.sortBumpQueueSpec :=
  Proof.Bump.Shim.sortAnaQsSpec_le

theorem bumpAnalyzed_false_le {xs : Tup Val [i64, .bool]} {m : Mem 64}
    {Q : Post []} {X : XPost} (hx : xs.2.1 = false) :
    Proof.Bump.Spec.bumpAnalyzedModeSpec xs m Q X → Spec.Bump.bumpAnalyzedSpec xs m Q X :=
  Proof.Bump.Shim.bumpAnalyzed_false_legacy_le rfl hx

/-! ## 3. Canonical & Legacy `SegCert` Certificates -/

theorem canon_bump_cert :
    SegCert Proofs.Bump.deps Src.Bump.fns Spec.Bump.specs :=
  Proofs.Bump.cert

theorem legacy_bump_cert :
    SegCert Proof.Bump.deps Src.Bump.fns Proof.Bump.Spec.specs :=
  Proof.Bump.cert

/-! ## 4. Single-Line `#print axioms` (`<= std3`) -/

#print axioms bump_specs_length
#print axioms bump_specs_sigs
#print axioms bump_specs_nodup
#print axioms bump_specs_noExit
#print axioms legacy_bump_specs_length
#print axioms legacy_bump_specs_sigs
#print axioms rescale_le
#print axioms bumpScoreIncrement_le
#print axioms bumpVar_le
#print axioms queueRenumber_le
#print axioms queueMtf_le
#print axioms anaSift_le
#print axioms sortAnaQs_le
#print axioms bumpAnalyzed_false_le
#print axioms canon_bump_cert
#print axioms legacy_bump_cert

end LeanQbeTest.T.KissatBumpSpecTest
