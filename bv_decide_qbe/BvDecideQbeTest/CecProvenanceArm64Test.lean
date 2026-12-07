module

public import LeanQbe.T.Arm64.AsmV2.ElfLower
public import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
public import LeanQbe.T.Examples.Cec.KissatLink
meta import LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
meta import LeanQbe.T.Examples.Cec.KissatLink

/-!
# Arm64 CEC `.so` Provenance & `EmitData` Parity Test (`BvDecideQbeTest.CecProvenanceArm64Test`)

Verifies that `Cec.Build.Arm64.EmitData.{fns, hints}` (used by `c/emit_cec_obj_arm64.lean`)
matches `Cec.KissatLink.cecPlanLinkedMod.fns` (`Linked.cecCert`'s `556`-fn module) via `rfl`,
with zero custom axioms and all `5` exported C ABI symbols present.
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.CecProvenanceArm64Test

open LeanQbe.T
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Build.Arm64

/-- Arm64 `EmitData.fns` equals `cecPlanLinkedMod.fns` (`Linked.cecCert`'s module). -/
theorem cec_arm64_emitData_fns_eq : EmitData.fns = cecPlanLinkedMod.fns := rfl

#guard EmitData.fns.length == 556
#guard EmitData.hints.length == 556
#guard EmitData.fns.map (·.name) == cecPlanLinkedMod.fns.map (·.name)
#guard ["cec_init_ctx", "cec_run_ctx", "cec_check_bytes", "cec_eval_orig_cex",
    "cec_compute_layout"].all fun nm => EmitData.fns.any (·.name == nm)

/--
info: 'BvDecideQbeTest.CecProvenanceArm64Test.cec_arm64_emitData_fns_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cec_arm64_emitData_fns_eq

end BvDecideQbeTest.CecProvenanceArm64Test
