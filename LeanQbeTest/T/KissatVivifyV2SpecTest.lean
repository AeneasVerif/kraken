/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Vivify
import LeanQbe.T.Examples.Kissat.Src.Vivify
import LeanQbe.T.Examples.Kissat.Proofs.Vivify
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_simplify
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_commit
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_deduce
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_instantiate
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_finish
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_has_root_lit
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_root_simplify
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_reuse_prefix
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_clause
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_tier
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity & FrameCalc Certificate Verification for `Vivify` V2 (`KissatVivifyV2SpecTest`)

Verifies:
1. Full `Spec.Vivify.specs` (`28` fns) table length, signature parity (`specs_sigs`),
   uniqueness (`specs_nodup`), and non-exiting contracts (`specs_noExit`).
2. `11` V2 slice (`v2Fns` / `v2Specs`) length and signature parity, plus full `28`-function
   `Proofs.Vivify.cert : SegCert Proofs.Vivify.deps Src.Vivify.fns Spec.Vivify.specs`.
3. Single-line `#print axioms` and `#assert_std3` (`<= std3`) on the `11` V2 `*_wp` proofs and
   `Proofs.Vivify` hub theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatVivifyV2SpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

/-! ## 1. Table Length, Signature Parity, Uniqueness & `noExit` (`28` Functions) -/

theorem vivify_specs_length_28 :
    Spec.Vivify.specs.length = 28 := rfl

theorem vivify_specs_length :
    Spec.Vivify.specs.length = Src.Vivify.fns.length := rfl

theorem vivify_specs_sigs :
    Spec.Vivify.specs.map SpecEntry.sig = Src.Vivify.fns.map Fn.sig :=
  Proofs.Vivify.specs_sigs

theorem vivify_specs_nodup :
    (Spec.Vivify.specs.map SpecEntry.name).Nodup :=
  Proofs.Vivify.specs_nodup

theorem vivify_specs_noExit :
    Spec.Vivify.specs.all SpecEntry.noExit = true :=
  Proofs.Vivify.specs_noExit

/-- The `11` V2 leaf C0 functions in `Src.Vivify.fns`. -/
def v2Fns : List Fn :=
  [ Src.Vivify.fns[3], Src.Vivify.fns[4], Src.Vivify.fns[9],
    Src.Vivify.fns[13], Src.Vivify.fns[14], Src.Vivify.fns[17],
    Src.Vivify.fns[18], Src.Vivify.fns[19], Src.Vivify.fns[20],
    Src.Vivify.fns[26], Src.Vivify.fns[27] ]

/-- The `11` V2 leaf `SpecEntry` rows from `Spec.Vivify.specs`, aligned 1:1 with `v2Fns`. -/
def v2Specs : List SpecEntry :=
  [ Spec.Vivify.specs[3], Spec.Vivify.specs[4], Spec.Vivify.specs[9],
    Spec.Vivify.specs[13], Spec.Vivify.specs[14], Spec.Vivify.specs[17],
    Spec.Vivify.specs[18], Spec.Vivify.specs[19], Spec.Vivify.specs[20],
    Spec.Vivify.specs[26], Spec.Vivify.specs[27] ]

theorem vivifyV2_specs_length_11 :
    v2Specs.length = 11 := rfl

theorem vivifyV2_specs_sigs :
    v2Specs.map SpecEntry.sig = v2Fns.map Fn.sig := rfl

/-! ## 2. Full `28`-Function Canonical `SegCert` -/

theorem vivify_proofs_cert :
    SegCert Proofs.Vivify.deps Proofs.Vivify.fns Proofs.Vivify.specs :=
  Proofs.Vivify.cert

/-! ## 3. Single-Line `#print axioms` (`<= std3`) -/

#print axioms vivify_specs_length_28
#print axioms vivify_specs_length
#print axioms vivify_specs_sigs
#print axioms vivify_specs_nodup
#print axioms vivify_specs_noExit
#print axioms vivifyV2_specs_length_11
#print axioms vivifyV2_specs_sigs
#print axioms Proofs.Vivify.kissat_vivify_simplify_wp
#print axioms Proofs.Vivify.kissat_vivify_commit_wp
#print axioms Proofs.Vivify.kissat_vivify_deduce_wp
#print axioms Proofs.Vivify.kissat_vivify_instantiate_wp
#print axioms Proofs.Vivify.kissat_vivify_finish_wp
#print axioms Proofs.Vivify.kissat_vivify_has_root_lit_wp
#print axioms Proofs.Vivify.kissat_vivify_root_simplify_wp
#print axioms Proofs.Vivify.kissat_vivify_reuse_prefix_wp
#print axioms Proofs.Vivify.kissat_vivify_clause_wp
#print axioms Proofs.Vivify.kissat_vivify_tier_wp
#print axioms Proofs.Vivify.kissat_vivify_wp
#print axioms Proofs.Vivify.cert
#print axioms vivify_proofs_cert

/-! ## 4. `#assert_std3` on V2 Leaves & Hub Theorems -/

#assert_std3 vivify_specs_length_28
#assert_std3 vivify_specs_length
#assert_std3 vivify_specs_sigs
#assert_std3 vivify_specs_nodup
#assert_std3 vivify_specs_noExit
#assert_std3 vivifyV2_specs_length_11
#assert_std3 vivifyV2_specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_simplify_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_commit_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_deduce_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_instantiate_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_finish_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_has_root_lit_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_root_simplify_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_reuse_prefix_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_clause_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_tier_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.cert
#assert_std3 vivify_proofs_cert

end LeanQbeTest.T.KissatVivifyV2SpecTest
