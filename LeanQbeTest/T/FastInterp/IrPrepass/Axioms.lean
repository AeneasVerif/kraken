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

/-!
# FastInterp IR Pre-Pass Axiom Audit (`IrPrepass.Axioms`)

Sharded from `FastInterpIrPrepassTest` (Section 4): single-line `#print axioms` audit (`<= std3`,
zero `meta import`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.IrPrepass.Axioms

#print axioms LeanQbe.T.FastInterp.fiZerosBA_eq_zeroBytes
#print axioms LeanQbe.T.FastInterp.initMemRawFast_eq
#print axioms LeanQbe.T.FastInterp.initMemRawFast_size
#print axioms LeanQbe.T.FastInterp.initMemRawFast_refines
#print axioms LeanQbe.T.FastInterp.runFastInterpWith_sound
#print axioms LeanQbe.T.FastInterp.fiOptFlat_eq
#print axioms LeanQbe.T.FastInterp.fiPrepassFlat_eq

#print axioms LeanQbe.T.Module.mapFns_names
#print axioms LeanQbe.T.Module.mapFns_sigs
#print axioms LeanQbe.T.Module.mapFns_externs
#print axioms LeanQbe.T.Module.mapFns_exits
#print axioms LeanQbe.T.Env.ofModule_mapFns
#print axioms LeanQbe.T.Module.mapFns_ok
#print axioms LeanQbe.T.Func.opt_callsOk

#print axioms LeanQbe.T.FastInterp.compileFlat_eq
#print axioms LeanQbe.T.FastInterp.TFlatPass.id
#print axioms LeanQbe.T.FastInterp.TFlatPass.comp
#print axioms LeanQbe.T.FastInterp.TFlatPass.ofEq
#print axioms LeanQbe.T.FastInterp.TFlatPass.ofPhoas
#print axioms LeanQbe.T.FastInterp.TFlatPass.foldl
#print axioms LeanQbe.T.FastInterp.TFlatPass.fn_callsOk
#print axioms LeanQbe.T.FastInterp.TFlatPass.fn_spec
#print axioms LeanQbe.T.FastInterp.stripPrefetchFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.stripPrefetchBFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.stripPrefetchFlat_tflatPass
#print axioms LeanQbe.T.FastInterp.FiPassKind.apply_tflatPass
#print axioms LeanQbe.T.FastInterp.runFiPasses_tflatPass
#print axioms LeanQbe.T.FastInterp.fiOptFlat_tflatPass
#print axioms LeanQbe.T.FastInterp.fiPrepassFlat_tflatPass
#print axioms LeanQbe.T.FastInterp.fiOptFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.fiPrepassFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.fiPrepassFnTFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_wf
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_callsOk
#print axioms LeanQbe.T.FastInterp.fiPrepassFn_spec
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInlTFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.fiPrepassTFlat_wfCheck
#print axioms LeanQbe.T.FastInterp.compileFlat_fiPrepassNoInlTFlat
#print axioms LeanQbe.T.FastInterp.compileFlat_fiPrepassTFlat
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlFlatEq
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlFlat
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassFlatEq
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassFlat
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInl_ok
#print axioms LeanQbe.T.FastInterp.fiPrepass_ok
#print axioms LeanQbe.T.FastInterp.findFnOr_eq_of_mem_nodup
#print axioms LeanQbe.T.FastInterp.Spec6At.mapFns
#print axioms LeanQbe.T.FastInterp.inlinePlan_entry_mem
#print axioms LeanQbe.T.FastInterp.Spec6At.inlinePlan
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInl_entry_eq
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInl_entry_mem
#print axioms LeanQbe.T.FastInterp.Spec6At.fiPrepassNoInl
#print axioms LeanQbe.T.FastInterp.Spec6At.fiPrepassNoInl_findFnOr
#print axioms LeanQbe.T.FastInterp.inlinePlan_entry_name
#print axioms LeanQbe.T.FastInterp.fiPrepass_entry_eq
#print axioms LeanQbe.T.FastInterp.fiPrepass_entry_mem
#print axioms LeanQbe.T.FastInterp.fiPrepass_entry_name
#print axioms LeanQbe.T.FastInterp.Spec6At.fiPrepass
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlEq
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassNoInl
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepassEq
#print axioms LeanQbe.T.FastInterp.Verified6.ofPrepass

#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_pkg_verified6
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_pkg_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6_of_plan
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6_of
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_verified6
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDual_runFastInterpWith_sound
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDualNoInl_verified6
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiOptDualNoInl_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiMod_ok
#print axioms LeanQbe.T.Examples.FastInterp.bignumFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.bignumFi_verified6
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6_of_plan
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6_of
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOpt_runFastInterpWith_sound
#print axioms LeanQbe.T.Examples.FastInterp.bignumFiOptNoInl_verified6

end LeanQbeTest.T.FastInterp.IrPrepass.Axioms
