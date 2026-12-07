/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.BvAriscaFiLemmas
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# FastInterp Bitblast+Arisca Axiom Audit (`BvArisca.Axioms`)

Sharded from `FastInterpBvAriscaTest` (Section 5): single-line `#print axioms` audit
(`<= std3`, zero `meta import`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.BvArisca.Axioms

#assert_std3 LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_sig
#assert_std3 LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_wf
#assert_std3 LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_callsOk
#assert_std3 LeanQbe.T.Examples.FastInterp.bvAriscaFiWrapMod_checkAcyclic
#assert_std3 LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_externs
#assert_std3 LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_exits
#assert_std3 LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_entry_mem

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_wp,
  ``LeanQbe.T.Examples.FastInterp.bvAriscaFiModOf_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.bvAriscaFiEnvOf_noExit,
  ``LeanQbe.T.Examples.FastInterp.baClosedFiMod_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.baClosedEnv_noExit,
  ``LeanQbe.T.Examples.FastInterp.baClosedFiEnv_noExit,
  ``LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_wp_of,
  ``LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_detOutcome_of,
  ``LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_wp,
  ``LeanQbe.T.Examples.FastInterp.bv_arisca_solve_fi_base0_detOutcome]
end LeanQbeTest.T.FastInterp.BvArisca.Axioms
