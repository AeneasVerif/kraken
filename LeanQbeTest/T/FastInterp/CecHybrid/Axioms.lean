/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.CecHybridFiLemmas
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# FastInterp CEC v2 Hybrid Axiom Audit (`CecHybrid.Axioms`)

Sharded from `FastInterpCecHybridTest` (Section 5): single-line `#print axioms` audit
(`<= std3`, `27/27` exported public theorems in `CecHybridFiLemmas`, zero `meta import`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.CecHybrid.Axioms

#assert_std3 LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_sig
#assert_std3 LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_wf
#assert_std3 LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_callsOk
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybFiWrapMod_checkAcyclic
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_externs
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_exits
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybFiModOf_externs
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybFiModOf_exits
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybFiModOf_entry_mem
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_externs
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_exits
#assert_std3 LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_entry_mem

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_wp,
  ``LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.cecHybClosedMod_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.cecHybClosedUninlMod_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.cecHybFiModOf_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.cecHybFiEnvOf_noExit,
  ``LeanQbe.T.Examples.FastInterp.cecHybClosedEnvOf_noExit,
  ``LeanQbe.T.Examples.FastInterp.cecHybFiClosedEnvOf_noExit,
  ``LeanQbe.T.Examples.FastInterp.cecHybFiMod_moduleOk_of,
  ``LeanQbe.T.Examples.FastInterp.cecHybFiMod_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.cecHybFiUninlMod_moduleOk,
  ``LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_wp_of,
  ``LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_detOutcome_of,
  ``LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_wp,
  ``LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_detOutcome]
end LeanQbeTest.T.FastInterp.CecHybrid.Axioms
