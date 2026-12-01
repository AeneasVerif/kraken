/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Backbone
import LeanQbe.T.Examples.Kissat.Src.Backbone
import LeanQbe.T.Examples.Kissat.Proofs.Backbone
import LeanQbe.T.Examples.Kissat.Proof.Backbone.Spec
import LeanQbe.T.Examples.Kissat.Proof.Backbone.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Backbone.Shim
import LeanQbe.T.Examples.Kissat.Proof.Backbone.Cert

/-!
# Parity, FrameCalc Cert & Legacy Shim Verification for `Backbone` (`KissatBackboneSpecTest`)

Verifies:
1. `Spec.Backbone.specs.length = 7 = Src.Backbone.fns.length`, signature parity (`specs_sigs`),
   uniqueness (`specs_nodup`), and non-exiting contracts (`specs_noExit`).
2. Canonical FrameCalc proofs (`Proofs.Backbone.cert` and all `7` per-function `*_wp` theorems).
3. Legacy shims (`sched_legacy_le` .. `analyze_legacy_le`, `Shim.backbone_cert`,
   `Proof.Backbone.cert`) and `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatBackboneSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem backbone_specs_length_7 :
    Spec.Backbone.specs.length = 7 := rfl

theorem backbone_specs_length :
    Spec.Backbone.specs.length = Src.Backbone.fns.length := rfl

theorem backbone_specs_sigs :
    Spec.Backbone.specs.map SpecEntry.sig = Src.Backbone.fns.map Fn.sig :=
  Proofs.Backbone.specs_sigs

theorem backbone_specs_nodup :
    (Spec.Backbone.specs.map SpecEntry.name).Nodup :=
  Proofs.Backbone.specs_nodup

theorem backbone_specs_noExit :
    Spec.Backbone.specs.all SpecEntry.noExit = true :=
  Proofs.Backbone.specs_noExit

theorem backbone_legacy_specs_sigs :
    Proof.Backbone.Spec.specs.map SpecEntry.sig = Src.Backbone.fns.map Fn.sig :=
  Proof.Backbone.Spec.specs_sigs

theorem backbone_proofs_cert :
    SegCert Proofs.Backbone.deps Src.Backbone.fns Spec.Backbone.specs :=
  Proofs.Backbone.cert

theorem backbone_legacy_cert :
    SegCert Proof.Backbone.Spec.deps Src.Backbone.fns Proof.Backbone.Spec.specs :=
  Proof.Backbone.cert

#print axioms backbone_specs_length_7
#print axioms backbone_specs_sigs
#print axioms backbone_specs_nodup
#print axioms backbone_specs_noExit
#print axioms Proofs.Backbone.kissat_schedule_backbone_candidates_wp
#print axioms Proofs.Backbone.kissat_keep_backbone_candidates_wp
#print axioms Proofs.Backbone.kissat_backbone_backtrack_wp
#print axioms Proofs.Backbone.kissat_backbone_propagate_wp
#print axioms Proofs.Backbone.kissat_backbone_analyze_wp
#print axioms Proofs.Backbone.kissat_backbone_round_wp
#print axioms Proofs.Backbone.kissat_binary_clauses_backbone_wp
#print axioms Proof.Backbone.Shim.sched_legacy_le
#print axioms Proof.Backbone.Shim.keep_legacy_le
#print axioms Proof.Backbone.Shim.unwind_legacy_le
#print axioms Proof.Backbone.Shim.prop_legacy_le
#print axioms Proof.Backbone.Shim.analyze_legacy_le
#print axioms Proof.Backbone.Shim.backbone_cert
#print axioms backbone_proofs_cert
#print axioms backbone_legacy_cert

end LeanQbeTest.T.KissatBackboneSpecTest
