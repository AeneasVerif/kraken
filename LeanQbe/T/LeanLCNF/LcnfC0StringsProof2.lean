/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.LcnfC0StringsSpec
public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof1
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof1
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof2
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof3
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_push
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_append
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_cmp_op

/-!
Thin R11 compatibility shell re-exporting legacy `L4aHelpers` string lemmas and specializing
the `L4b` `Runtime.Proofs.Strings` leaf WPs to `rtR2bEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings (
  str_payload_lt_max
  str_sz_sub1_eq
  strRest
  strObj_eq_bytes_rest
  str_load_sz
)

public theorem lcnf_string_push_wp :
    ∀ xs m Q X, lcnfStringPushSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_push_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_string_push_wp rtR2bEnv (has_r2b_utf8_len rtR2bEnv_sat)
    (has_r2b_utf8_write rtR2bEnv_sat) (has_r2b_str_alloc_cap rtR2bEnv_sat)
    (has_r2_mem_copy_bytes rtR2bEnv_sat_extern) (has_r2_dec_obj rtR2bEnv_sat_extern)

public theorem lcnf_string_append_wp :
    ∀ xs m Q X, lcnfStringAppendSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_append_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_string_append_wp rtR2bEnv (has_r2b_str_alloc_cap rtR2bEnv_sat)
    (has_r2_mem_copy_bytes rtR2bEnv_sat_extern) (has_r2_dec_obj rtR2bEnv_sat_extern)

public theorem lcnf_string_cmp_op_wp :
    ∀ xs m Q X, lcnfStringCmpOpSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_cmp_op_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_string_cmp_op_wp rtR2bEnv
    (has_r2_cmp_byte_slices rtR2bEnv_sat_extern)

end LeanQbe.T.LeanLCNF
