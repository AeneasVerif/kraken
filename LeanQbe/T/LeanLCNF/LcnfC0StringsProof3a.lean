/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.LcnfC0StringsSpec
public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof1
public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof2
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof1
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof2
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof3
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_to_list
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_mk
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_ba_data

/-!
# Legacy Compatibility Shell for `LcnfC0StringsProof3a`

Specializes the `Γ`-parametric `lcnf_string_to_list_wp`, `lcnf_string_mk_wp`, and
`lcnf_ba_data_wp` proofs from `Runtime.Proofs.Strings.*` to closed `rtR2bEnv` via
`Runtime.Spec.Strings.has_* rtR2bEnv_sat{,_extern}`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
  (has_r2b_utf8_decode_cp has_r2b_utf8_decode_step has_lcnf_alloc has_r2_dec_obj
   has_r2b_utf8_len has_r2b_str_alloc_cap has_r2b_utf8_write has_r2_alloc_array)

theorem lcnf_string_to_list_wp :
    ∀ xs m Q X, lcnfStringToListSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_to_list_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_string_to_list_wp rtR2bEnv (has_r2b_utf8_decode_cp rtR2bEnv_sat)
    (has_r2b_utf8_decode_step rtR2bEnv_sat) (has_lcnf_alloc rtR2bEnv_sat_extern)
    (has_r2_dec_obj rtR2bEnv_sat_extern)

theorem lcnf_string_mk_wp :
    ∀ xs m Q X, lcnfStringMkSpec xs m Q X → Func.wp rtR2bEnv lcnf_string_mk_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_string_mk_wp rtR2bEnv (has_r2b_utf8_len rtR2bEnv_sat)
    (has_r2b_str_alloc_cap rtR2bEnv_sat) (has_r2b_utf8_write rtR2bEnv_sat)
    (has_r2_dec_obj rtR2bEnv_sat_extern)

theorem lcnf_ba_data_wp :
    ∀ xs m Q X, lcnfBaDataSpec xs m Q X → Func.wp rtR2bEnv lcnf_ba_data_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_ba_data_wp rtR2bEnv (has_r2_alloc_array rtR2bEnv_sat_extern)
    (has_r2_dec_obj rtR2bEnv_sat_extern)

end LeanQbe.T.LeanLCNF
