/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# FastInterp IR Pre-Pass Axiom Audit (`IrPrepass.Axioms`)

Sharded from `FastInterpIrPrepassTest` (Section 4): single-line `#print axioms` audit (`<= std3`,
zero `meta import`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.IrPrepass.Axioms


#assert_std3 LeanQbe.T.Module.mapFns_externs
#assert_std3 LeanQbe.T.Module.mapFns_exits
#assert_std3 LeanQbe.T.Func.opt_callsOk

#assert_std3 LeanQbe.T.FastInterp.TFlatPass.fn_callsOk


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.fiZerosBA_eq_zeroBytes, ``LeanQbe.T.FastInterp.initMemRawFast_eq,
  ``LeanQbe.T.FastInterp.initMemRawFast_size, ``LeanQbe.T.FastInterp.initMemRawFast_refines,
  ``LeanQbe.T.FastInterp.runFastInterpWith_sound, ``LeanQbe.T.FastInterp.fiOptFlat_eq,
  ``LeanQbe.T.FastInterp.fiPrepassFlat_eq, ``LeanQbe.T.Module.mapFns_names,
  ``LeanQbe.T.Module.mapFns_sigs, ``LeanQbe.T.Env.ofModule_mapFns, ``LeanQbe.T.Module.mapFns_ok,
  ``LeanQbe.T.FastInterp.compileFlat_eq, ``LeanQbe.T.FastInterp.TFlatPass.id,
  ``LeanQbe.T.FastInterp.TFlatPass.comp, ``LeanQbe.T.FastInterp.TFlatPass.ofEq,
  ``LeanQbe.T.FastInterp.TFlatPass.ofPhoas, ``LeanQbe.T.FastInterp.TFlatPass.foldl,
  ``LeanQbe.T.FastInterp.TFlatPass.fn_spec, ``LeanQbe.T.FastInterp.stripPrefetchFlat_wfCheck,
  ``LeanQbe.T.FastInterp.stripPrefetchBFlat_wfCheck,
  ``LeanQbe.T.FastInterp.stripPrefetchFlat_tflatPass,
  ``LeanQbe.T.FastInterp.FiPassKind.apply_tflatPass,
  ``LeanQbe.T.FastInterp.runFiPasses_tflatPass, ``LeanQbe.T.FastInterp.fiOptFlat_tflatPass,
  ``LeanQbe.T.FastInterp.fiPrepassFlat_tflatPass, ``LeanQbe.T.FastInterp.fiOptFlat_wfCheck,
  ``LeanQbe.T.FastInterp.fiPrepassFlat_wfCheck, ``LeanQbe.T.FastInterp.fiPrepassFnTFlat_wfCheck,
  ``LeanQbe.T.FastInterp.fiPrepassFn_wf, ``LeanQbe.T.FastInterp.fiPrepassFn_callsOk,
  ``LeanQbe.T.FastInterp.fiPrepassFn_spec, ``LeanQbe.T.FastInterp.fiPrepassNoInlTFlat_wfCheck,
  ``LeanQbe.T.FastInterp.fiPrepassTFlat_wfCheck,
  ``LeanQbe.T.FastInterp.compileFlat_fiPrepassNoInlTFlat,
  ``LeanQbe.T.FastInterp.compileFlat_fiPrepassTFlat,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlFlatEq,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlFlat,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassFlatEq,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassFlat, ``LeanQbe.T.FastInterp.fiPrepassNoInl_ok,
  ``LeanQbe.T.FastInterp.fiPrepass_ok, ``LeanQbe.T.FastInterp.findFnOr_eq_of_mem_nodup,
  ``LeanQbe.T.FastInterp.Spec6At.mapFns, ``LeanQbe.T.FastInterp.inlinePlan_entry_mem,
  ``LeanQbe.T.FastInterp.Spec6At.inlinePlan, ``LeanQbe.T.FastInterp.fiPrepassNoInl_entry_eq,
  ``LeanQbe.T.FastInterp.fiPrepassNoInl_entry_mem, ``LeanQbe.T.FastInterp.Spec6At.fiPrepassNoInl,
  ``LeanQbe.T.FastInterp.Spec6At.fiPrepassNoInl_findFnOr,
  ``LeanQbe.T.FastInterp.inlinePlan_entry_name, ``LeanQbe.T.FastInterp.fiPrepass_entry_eq,
  ``LeanQbe.T.FastInterp.fiPrepass_entry_mem, ``LeanQbe.T.FastInterp.fiPrepass_entry_name,
  ``LeanQbe.T.FastInterp.Spec6At.fiPrepass, ``LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlEq,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassNoInl, ``LeanQbe.T.FastInterp.Verified6.ofPrepassEq,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepass,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDual_pkg_verified6,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDual_pkg_runFastInterpRc_sound,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6_of_plan,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6_of,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDual_runFastInterpRc_sound,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDual_runFastInterpWith_sound,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDualNoInl_verified6,
  ``LeanQbe.T.Examples.FastInterp.kissatFiOptDualNoInl_runFastInterpRc_sound,
  ``LeanQbe.T.Examples.FastInterp.bignumFiMod_ok,
  ``LeanQbe.T.Examples.FastInterp.bignumFi_spec6At,
  ``LeanQbe.T.Examples.FastInterp.bignumFi_verified6,
  ``LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6_of_plan,
  ``LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6_of,
  ``LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6,
  ``LeanQbe.T.Examples.FastInterp.bignumFiOpt_runFastInterpRc_sound,
  ``LeanQbe.T.Examples.FastInterp.bignumFiOpt_runFastInterpWith_sound,
  ``LeanQbe.T.Examples.FastInterp.bignumFiOptNoInl_verified6]
end LeanQbeTest.T.FastInterp.IrPrepass.Axioms
