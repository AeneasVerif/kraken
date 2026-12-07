/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.CecHybridFiLemmas

/-!
# FastInterp CEC v2 Hybrid Axiom Audit (`CecHybrid.Axioms`)

Sharded from `FastInterpCecHybridTest` (Section 5): single-line `#print axioms` audit
(`<= std3`, `27/27` exported public theorems in `CecHybridFiLemmas`, zero `meta import`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.CecHybrid.Axioms

#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_sig
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_wf
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_callsOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiWrapMod_checkAcyclic
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiModOf_entry_mem
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiClosedModOf_entry_mem
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_wp
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedUninlMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cecHybClosedEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiClosedEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiMod_moduleOk_of
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecHybFiUninlMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_wp_of
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_detOutcome_of
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.cec_hyb_check_fi_base0_detOutcome

end LeanQbeTest.T.FastInterp.CecHybrid.Axioms
