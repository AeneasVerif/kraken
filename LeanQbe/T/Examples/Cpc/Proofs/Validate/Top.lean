/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Top
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Cert

/-!
# Headline Compatibility Shim (`Cpc.Proofs.Validate.Top`)

Preserves all 19 registered `cpc_validate.txt` top-level WP and certificate headlines by delegating
directly to `Cpc.CheckCore.Proofs.Validate.{Top,Cert}` definitions and theorems (`<= std3`, zero
proof duplication).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Proofs.Validate

@[expose] public section

abbrev cpc_validate_prob_wp :=
  @CheckCore.Proofs.Validate.cpc_validate_prob_wp

abbrev cpc_validate_cert_core_wp :=
  @CheckCore.Proofs.Validate.cpc_validate_cert_core_wp

abbrev cpc_validate_cert_wp :=
  @CheckCore.Proofs.Validate.cpc_validate_cert_wp

abbrev cpc_validate_dag_wp :=
  @CheckCore.Proofs.Validate.cpc_validate_dag_wp

abbrev cpcValidateEnv := CheckCore.Proofs.Validate.cpcValidateEnv
abbrev cpcValidateUnit := CheckCore.Proofs.Validate.cpcValidateUnit
abbrev cpcValidateInterpReal := CheckCore.Proofs.Validate.cpcValidateInterpReal
abbrev cpcValidateProbProc := CheckCore.Proofs.Validate.cpcValidateProbProc
abbrev cpcValidateCertProc := CheckCore.Proofs.Validate.cpcValidateCertProc
abbrev cpcValidateDagProc := CheckCore.Proofs.Validate.cpcValidateDagProc
abbrev cpcValidateFlatMod := CheckCore.Proofs.Validate.cpcValidateFlatMod
abbrev cpcValidateProbInterpBA := CheckCore.Proofs.Validate.cpcValidateProbInterpBA
abbrev cpcValidateCertInterpBA := CheckCore.Proofs.Validate.cpcValidateCertInterpBA
abbrev cpcValidateDagInterpBA := CheckCore.Proofs.Validate.cpcValidateDagInterpBA
abbrev cpcValidateVerified6 := @CheckCore.Proofs.Validate.cpcValidateVerified6
abbrev cpcValidate_tableImpl := @CheckCore.Proofs.Validate.cpcValidate_tableImpl
abbrev cpcValidateModule_ok := @CheckCore.Proofs.Validate.cpcValidateModule_ok
abbrev cpc_validate_prob_mem := @CheckCore.Proofs.Validate.cpc_validate_prob_mem
abbrev cpc_validate_cert_mem := @CheckCore.Proofs.Validate.cpc_validate_cert_mem
abbrev cpc_validate_dag_mem := @CheckCore.Proofs.Validate.cpc_validate_dag_mem
abbrev cpcValidateProb_callSpec := @CheckCore.Proofs.Validate.cpcValidateProb_callSpec
abbrev cpcValidateCert_callSpec := @CheckCore.Proofs.Validate.cpcValidateCert_callSpec
abbrev cpcValidateDag_callSpec := @CheckCore.Proofs.Validate.cpcValidateDag_callSpec
abbrev cpcValidateDagDom_of_len_le := @CheckCore.Proofs.Validate.cpcValidateDagDom_of_len_le
abbrev cpcValidateDagDom_empty := @CheckCore.Proofs.Validate.cpcValidateDagDom_empty
abbrev cpcValidateDagProc_consistent := @CheckCore.Proofs.Validate.cpcValidateDagProc_consistent
abbrev cpcValidate_spec6At := @CheckCore.Proofs.Validate.cpcValidate_spec6At
abbrev cpcValidate_fastinterp_sound := @CheckCore.Proofs.Validate.cpcValidate_fastinterp_sound
abbrev cpcValidateDag_post_evalSound := @CheckCore.Proofs.Validate.cpcValidateDag_post_evalSound

end

end LeanQbe.T.Examples.Cpc.Proofs.Validate
