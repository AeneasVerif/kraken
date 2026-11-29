/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.BitblastPlanFidelity

/-!
# Axiom Audits for SysV x64 `BitblastPlanFidelity`
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BitblastPlanFidelityAuditX64

open LeanQbe.T.Amd64.BitblastPlanFidelity

#print axioms kb_x64_legalSigAll
#print axioms kb_x64_bound_le
#print axioms kb_x64_emit_eq
#print axioms kb_x64_fnSpec
#print axioms kb_x64_unsat_of_host
#print axioms kb_x64_nv_unsat_run

end LeanQbeTest.T.BitblastPlanFidelityAuditX64
