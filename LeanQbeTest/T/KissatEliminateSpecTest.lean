/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Eliminate
import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_collect_occurrences
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_generate_resolvent_pair
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_weaken_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_commit_resolvents
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_extend_need
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_weaken_unit
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variable
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variable_score
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_up
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_down
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_push
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_pop
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_collect_neighbors
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variables
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_has_elim_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity & Std3 Verification for `Spec.Eliminate` / `Proofs.Eliminate`
(`KissatEliminateSpecTest`)

Verifies:
1. `Spec.Eliminate.specs.length = 16 = Src.Eliminate.fns.length`, signature parity (`specs_sigs`),
   uniqueness (`specs_nodup`), and non-exiting contracts (`specs_noExit`).
2. `#assert_std3` on all `16` per-function `Proofs.Eliminate.<fn>_wp` leaves,
   `Proofs.Eliminate.specs_sigs`, and `Proofs.Eliminate.cert`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatEliminateSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem eliminate_specs_length_16 :
    Spec.Eliminate.specs.length = 16 := rfl

theorem eliminate_specs_length :
    Spec.Eliminate.specs.length = Src.Eliminate.fns.length := rfl

theorem eliminate_specs_sigs :
    Spec.Eliminate.specs.map SpecEntry.sig = Src.Eliminate.fns.map Fn.sig :=
  Proofs.Eliminate.specs_sigs

theorem eliminate_specs_nodup :
    (Spec.Eliminate.specs.map SpecEntry.name).Nodup :=
  Spec.Eliminate.specs_nodup

theorem eliminate_specs_noExit :
    Spec.Eliminate.specs.all SpecEntry.noExit = true :=
  Spec.Eliminate.specs_noExit

theorem eliminate_proofs_cert :
    SegCert Proofs.Eliminate.deps Src.Eliminate.fns Spec.Eliminate.specs :=
  Proofs.Eliminate.cert

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_collect_occurrences_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_generate_resolvent_pair_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_weaken_clauses_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_commit_resolvents_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_extend_need_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_weaken_unit_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variable_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variable_score_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_up_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_down_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_push_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_pop_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_collect_neighbors_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variables_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_has_elim_candidates_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Eliminate.cert

end LeanQbeTest.T.KissatEliminateSpecTest
