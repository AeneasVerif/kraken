/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof3a
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_array_mk
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_array_to_list
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_array_replicate

/-!
# Legacy Compatibility Shell for `LcnfC0StringsProof3b`

Specializes the `Γ`-parametric `lcnf_array_mk_wp`, `lcnf_array_to_list_wp`, and
`lcnf_array_replicate_wp` proofs from `Runtime.Proofs.Strings.*` to closed `rtR2bEnv` via
`Runtime.Spec.Strings.has_* rtR2bEnv_sat_extern`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
  (has_r2_alloc_array has_r2_inc_obj has_r2_dec_obj has_lcnf_alloc has_lcnf_mark_persistent)

theorem lcnf_array_mk_wp (xs : Tup Val [i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    lcnfArrayMkSpec xs m Q X → Func.wp rtR2bEnv lcnf_array_mk_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_array_mk_wp rtR2bEnv (has_r2_alloc_array rtR2bEnv_sat_extern)
    (has_r2_inc_obj rtR2bEnv_sat_extern) (has_r2_dec_obj rtR2bEnv_sat_extern) xs m Q X

theorem lcnf_array_to_list_wp (xs : Tup Val [i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    lcnfArrayToListSpec xs m Q X → Func.wp rtR2bEnv lcnf_array_to_list_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_array_to_list_wp rtR2bEnv (has_r2_inc_obj rtR2bEnv_sat_extern)
    (has_lcnf_alloc rtR2bEnv_sat_extern) (has_r2_dec_obj rtR2bEnv_sat_extern) xs m Q X

theorem lcnf_array_replicate_wp (xs : Tup Val [i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    lcnfArrayReplicateSpec xs m Q X → Func.wp rtR2bEnv lcnf_array_replicate_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_array_replicate_wp rtR2bEnv
    (has_r2_alloc_array rtR2bEnv_sat_extern) (has_r2_dec_obj rtR2bEnv_sat_extern)
    (has_lcnf_mark_persistent rtR2bEnv_sat_extern) xs m Q X

end LeanQbe.T.LeanLCNF
