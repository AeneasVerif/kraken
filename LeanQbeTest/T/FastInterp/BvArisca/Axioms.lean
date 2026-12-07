/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.BvAriscaFiLemmas

/-!
# FastInterp Bitblast+Arisca Axiom Audit (`BvArisca.Axioms`)

Sharded from `FastInterpBvAriscaTest` (Section 5): single-line `#print axioms` audit
(`<= std3`, zero `meta import`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.BvArisca.Axioms

#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_sig
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_wf
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_callsOk
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiWrapMod_checkAcyclic
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_entry_mem
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_wp
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.bvAriscaFiEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.baClosedFiMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.baClosedEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.baClosedFiEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_wp_of
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_detOutcome_of
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_detOutcome

end LeanQbeTest.T.FastInterp.BvArisca.Axioms
