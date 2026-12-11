module

public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Examples.Native.CecProc
meta import LeanQbe.T.Examples.Native.CecProc

/-!
# x64 CEC `cecUnit` / `cecProc` Provenance Parity Test (`BvDecideQbeTest.CecProvenanceX64Test`)

Verifies that `CecProc.cecUnit.mod` (`520`-fn closed plan-inlined CEC v2 unit executed by
`BvDecideQbe.CecFFI` via `LeanQbe.Attest.runExec`) matches `Cec.KissatLink.cecPlanLinkedMod`
via `rfl`, with zero externs, zero exits, zero custom axioms, and all `5` exported CEC C ABI
symbols present.
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.CecProvenanceX64Test

open LeanQbe.T
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Native.CecProc

/-- `cecUnit.mod` equals `cecPlanLinkedMod` (`0` externs, `0` exits). -/
theorem cec_x64_unit_mod_eq : cecUnit.mod = cecPlanLinkedMod := rfl

theorem cec_x64_proc_unit_eq : (cecProc cecWorkCapDefault).unit = cecUnit := rfl

#guard cecUnit.mod.fns.length == 520
#guard cecUnit.mod.externs.isEmpty
#guard cecUnit.mod.exits.isEmpty
#guard ["cec_init_ctx", "cec_run_ctx", "cec_check_bytes", "cec_eval_orig_cex",
    "cec_compute_layout"].all fun nm => cecUnit.mod.fns.any (·.name == nm)

/--
info: 'BvDecideQbeTest.CecProvenanceX64Test.cec_x64_unit_mod_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cec_x64_unit_mod_eq

end BvDecideQbeTest.CecProvenanceX64Test
