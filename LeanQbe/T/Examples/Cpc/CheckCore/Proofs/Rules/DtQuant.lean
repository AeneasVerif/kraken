/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.Helpers1a
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.Helpers1b
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.Helpers2
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.Helpers3
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared C0 Rules Segment Implementation (`Cpc.CheckCore.Proofs.Rules.DtQuant`)

Assembles all 19 verified C0 rule functions (`21/22` Tseitin CNF rules `0x0040..0x0054`, `8` DT
rules `0x00D0..0x00D8`, and iterative worklist quantifier/Skolem substitution `0x00C0..0x00C2`)
into the unified segment certificate `cpcRules_tableImpl` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

public section

/-- All 19 functions of `cpc_rules_fns` satisfy `rulesSpecs` under any `Γ` satisfying `extSpecs`
and `rulesSpecs` (`<= std3`). -/
theorem cpcRules_tableImpl (Γ : Env) (hExt : Γ.Sat extSpecs) (hR : Γ.Sat rulesSpecs) :
    TableImpl Γ cpc_rules_fns rulesSpecs :=
  let hV := sat_validate_of_ext hExt
  ⟨SpecEntry.Impl.of (cpc_node_is_var_sym_wp Γ (has_cpc_node_addr hV)),
   SpecEntry.Impl.of (cpc_node_pool_base_wp Γ (has_cpc_local_pool_base hV)),
   SpecEntry.Impl.of (cpc_unwrap_not_wp Γ (has_cpc_node_addr hV)),
   SpecEntry.Impl.of (cpc_match_not_wp Γ (has_cpc_unwrap_not hR)),
   SpecEntry.Impl.of (cpc_child_in_op_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_bin_children_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_check_tseitin_2lit_wp Γ (has_cpc_node_addr hV)
     (has_cpc_unwrap_not hR) (has_cpc_match_not hR) (has_cpc_child_in_op hR)),
   SpecEntry.Impl.of (cpc_check_tseitin_3lit_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)
     (has_cpc_unwrap_not hR) (has_cpc_match_not hR) (has_cpc_bin_children hR)),
   SpecEntry.Impl.of (cpc_check_tseitin_nary_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)
     (has_cpc_unwrap_not hR) (has_cpc_match_not hR)),
   SpecEntry.Impl.of (cpc_check_tseitin_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_check_tseitin_2lit hR)
     (has_cpc_check_tseitin_3lit hR) (has_cpc_check_tseitin_nary hR)),
   SpecEntry.Impl.of (cpc_dt_find_ctor_wp Γ (has_cpc_prob_dt_off hExt) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_dt_find_pair_wp Γ (has_cpc_prob_dt_off hExt) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_dt_term_ctor_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_check_dt_split_wp Γ (has_cpc_prob_dt_off hExt)
     (has_cpc_node_addr hV) (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_check_dt_core_wp Γ (has_cpc_prob_dt_off hExt)
     (has_cpc_node_addr hV) (has_cpc_node_spack hV) (has_cpc_rd_u32 hV)
     (has_cpc_node_pool_base hR) (has_cpc_unwrap_not hR) (has_cpc_bin_children hR)
     (has_cpc_dt_find_ctor hR) (has_cpc_dt_find_pair hR) (has_cpc_dt_term_ctor hR)),
   SpecEntry.Impl.of (cpc_check_dt_cycle_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_rd_u32 hV) (has_cpc_node_pool_base hR)
     (has_cpc_unwrap_not hR) (has_cpc_dt_find_ctor hR)),
   SpecEntry.Impl.of (cpc_term_is_closed_wp Γ (has_cpc_node_is_var_sym hR)
     (has_cpc_node_addr hV) (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_check_subst_iter_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV) (has_cpc_node_spack hV)
     (has_cpc_term_is_closed hR) (has_cpc_node_is_var_sym hR)),
   SpecEntry.Impl.of (cpc_check_dt_quant_wp Γ (has_cpc_check_dt_split hR)
     (has_cpc_check_dt_core hR) (has_cpc_check_dt_cycle hR) (has_cpc_rd_u32 hV)
     (has_cpc_node_addr hV) (has_cpc_check_subst_iter hR) (has_cpc_bin_children hR)
     (has_cpc_unwrap_not hR)),
   trivial⟩

#assert_std3 cpcRules_tableImpl
#assert_std3 cpc_check_tseitin_wp
#assert_std3 cpc_check_dt_quant_wp

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
