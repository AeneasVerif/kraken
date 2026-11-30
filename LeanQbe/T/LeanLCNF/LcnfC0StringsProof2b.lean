module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.LcnfC0StringsSpec
public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof1
public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof2
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof1
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof2
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof3
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.lcnf_string_pos_op

/-!
Thin R11 compatibility shell specializing `Runtime.Proofs.Strings.lcnf_string_pos_op_wp`
to `rtR2bEnv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

public theorem lcnf_string_pos_op_wp :
    ∀ xs m Q X, lcnfStringPosOpSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_pos_op_body xs m Q X :=
  Runtime.Proofs.Strings.lcnf_string_pos_op_wp rtR2bEnv (has_r2b_str_alloc_cap rtR2bEnv_sat)
    (has_r2b_utf8_decode_step rtR2bEnv_sat) (has_r2b_utf8_decode_cp rtR2bEnv_sat)
    (has_r2_inc_obj rtR2bEnv_sat_extern) (has_r2_mem_copy_bytes rtR2bEnv_sat_extern)

end LeanQbe.T.LeanLCNF
