/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Deduce
import LeanQbe.T.Examples.Kissat.Src.Deduce
import LeanQbe.T.Examples.Kissat.Proofs.Deduce
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity & FrameCalc Certificate Verification for `Deduce` (`KissatDeduceSpecTest`)

Verifies:
1. `Spec.Deduce.specs.length = 7 = Src.Deduce.fns.length`, signature parity (`specs_sigs`),
   uniqueness (`specs_nodup`), and non-exiting contracts (`specs_noExit`).
2. Canonical FrameCalc proofs (`Proofs.Deduce.cert` and all `7` per-function `*_wp` theorems)
   with `#assert_std3` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatDeduceSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem deduce_specs_length_7 :
    Spec.Deduce.specs.length = 7 := rfl

theorem deduce_specs_length :
    Spec.Deduce.specs.length = Src.Deduce.fns.length := rfl

theorem deduce_specs_sigs :
    Spec.Deduce.specs.map SpecEntry.sig = Src.Deduce.fns.map Fn.sig :=
  Proofs.Deduce.specs_sigs

theorem deduce_specs_nodup :
    (Spec.Deduce.specs.map SpecEntry.name).Nodup :=
  Spec.Deduce.specs_nodup

theorem deduce_specs_noExit :
    Spec.Deduce.specs.all SpecEntry.noExit = true :=
  Spec.Deduce.specs_noExit

theorem deduce_proofs_cert :
    SegCert Proofs.Deduce.deps Src.Deduce.fns Spec.Deduce.specs :=
  Proofs.Deduce.cert

#assert_std3 deduce_specs_length_7
#assert_std3 deduce_specs_sigs
#assert_std3 deduce_specs_nodup
#assert_std3 deduce_specs_noExit
#assert_std3 Proofs.Deduce.kissat_analyze_literal_wp
#assert_std3 Proofs.Deduce.kissat_analyze_reason_wp
#assert_std3 Proofs.Deduce.kissat_reset_analyzed_wp
#assert_std3 Proofs.Deduce.kissat_large_on_the_fly_strengthen_wp
#assert_std3 Proofs.Deduce.kissat_binary_on_the_fly_strengthen_wp
#assert_std3 Proofs.Deduce.kissat_on_the_fly_subsume_wp
#assert_std3 Proofs.Deduce.kissat_deduce_first_uip_clause_wp
#assert_std3 Proofs.Deduce.cert
#assert_std3 deduce_proofs_cert

#print axioms deduce_specs_length_7
#print axioms deduce_specs_sigs
#print axioms deduce_specs_nodup
#print axioms deduce_specs_noExit
#print axioms Proofs.Deduce.kissat_analyze_literal_wp
#print axioms Proofs.Deduce.kissat_analyze_reason_wp
#print axioms Proofs.Deduce.kissat_reset_analyzed_wp
#print axioms Proofs.Deduce.kissat_large_on_the_fly_strengthen_wp
#print axioms Proofs.Deduce.kissat_binary_on_the_fly_strengthen_wp
#print axioms Proofs.Deduce.kissat_on_the_fly_subsume_wp
#print axioms Proofs.Deduce.kissat_deduce_first_uip_clause_wp
#print axioms Proofs.Deduce.cert
#print axioms deduce_proofs_cert

end LeanQbeTest.T.KissatDeduceSpecTest
