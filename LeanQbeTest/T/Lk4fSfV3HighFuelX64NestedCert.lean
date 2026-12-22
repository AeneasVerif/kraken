/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS0
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS1
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS2
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS0
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS1
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS2
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V3-Nested Inductive `8 MiB` Assembled Cert (`Lk4fSfV3HighFuelX64NestedCert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
assembles the `19` newly authored `SimpleInductV3Nested` functions (`lkSfV3NestedX64Cert`,
`maxBound = 8_257_536`) from shards `Lk4fSfV3HighFuelX64NestedS0..S2`, proving
`lkSfV3Nested_addInd_bound_le`, `abiClean`, and `noBareRelLabelProg`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS0
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS1
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS2

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3HighFuelX64NestedCert"

public section

run_cmd do
  let shardOf (i : Nat) : Lean.Name :=
    if i < 8 then `LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS0
    else if i < 14 then `LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS1
    else `LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedS2
  emitDirectAssemble `LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan "lkSfV3NestedX64" shardOf
    ``lkSfRtX64Targ ``lkSfRtX64Ctx ``lkSfRtX64Isa ``lkSfV3NestedX64Ext0
    ``lkSfV3NestedMod ``lkSfV3NestedMod_fns_wf 8 8257536
    [(0, 5), (5, 10), (10, 15), (15, 19)]

/-- Exact bound lookup equation for `lkSfV3NestedX64Cert`. -/
theorem lkSfV3NestedX64Cert_bound_eq (nm : Sym) :
    lkSfV3NestedX64Cert.bound nm = (lookupFnBound lkSfV3NestedX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV3NestedX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- `lk_sf_v3n_add_inductive_budget` fits inside the `8_257_536 B` indirect-call ceiling. -/
theorem lkSfV3Nested_addInd_bound_le :
    lkSfV3NestedX64Cert.bound "lk_sf_v3n_add_inductive_budget" ≤ 8257536 :=
  lkSfV3NestedX64Cert.bound_le_max "lk_sf_v3n_add_inductive_budget"

/-- All `19` `SimpleInductV3Nested` x86-64 directives satisfy `abiClean`. -/
theorem lkSfV3NestedX64Code_abiClean : abiClean lkSfV3NestedX64AllCode = true := by
  have h0 : abiClean lkSfV3NestedX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV3NestedX64_g1_code = true := by t_kernel_rfl
  have h2 : abiClean lkSfV3NestedX64_g2_code = true := by t_kernel_rfl
  have h3 : abiClean lkSfV3NestedX64_g3_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0
    (lkSfV2AdX64_abiClean_append _ _ h1
      (lkSfV2AdX64_abiClean_append _ _ h2 h3))

/-- All `19` `SimpleInductV3Nested` x86-64 directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV3NestedX64Code_noBareRel :
    noBareRelLabelProg lkSfV3NestedX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV3NestedX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV3NestedX64_g1_code = true := by t_kernel_rfl
  have h2 : noBareRelLabelProg lkSfV3NestedX64_g2_code = true := by t_kernel_rfl
  have h3 : noBareRelLabelProg lkSfV3NestedX64_g3_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0
    (lkSfV2AdX64_noBareRel_append _ _ h1
      (lkSfV2AdX64_noBareRel_append _ _ h2 h3))

end

#assert_std3 lkSfV3NestedX64Cert
#assert_std3 lkSfV3NestedX64Cert_code_eq
#assert_std3 lkSfV3NestedX64Cert_bound_eq
#assert_std3 lkSfV3Nested_addInd_bound_le
#assert_std3 lkSfV3NestedX64Code_abiClean
#assert_std3 lkSfV3NestedX64Code_noBareRel

end LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
