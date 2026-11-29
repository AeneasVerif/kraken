/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.BitblastPlanFidelity

/-!
# Axiom Audits for AAPCS64 Arm64 `BitblastPlanFidelity`
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BitblastPlanFidelityAuditArm64

open LeanQbe.T.Arm64.BitblastPlanFidelity

#print axioms kb_arm64_legalSigAll
#print axioms kb_arm64_bound_le
#print axioms kb_arm64_emit_eq
#print axioms kb_arm64_fnSpec
#print axioms kb_arm64_unsat_of_host
#print axioms kb_arm64_nv_unsat_run

end LeanQbeTest.T.BitblastPlanFidelityAuditArm64
