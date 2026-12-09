/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Bvp1
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Bvp2
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lrat
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared `BVP1` & `LRAT` Segment Implementation (`Cpc.CheckCore.Proofs.Sub.BvpLrat`)

Assembles all 18 verified C0 sub-checker functions in `cpc_sub_bvp_lrat_fns` (`cpc_check_sub_bvp`
`0x0085` and `cpc_check_sub_lrat` `0x0083`) into the unified segment certificate
`cpcSubBvpLrat_tableImpl` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

public section

/-- All 18 functions of `cpc_sub_bvp_lrat_fns` satisfy `subBvpLratSpecs` (`<= std3`). -/
theorem cpcSubBvpLrat_tableImpl (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hV : Γ.Sat specs) (hR : Γ.Sat rulesSpecs) (hC : Γ.Sat subCcLfkSpecs)
    (hB : Γ.Sat subBvpLratSpecs) :
    TableImpl Γ cpc_sub_bvp_lrat_fns subBvpLratSpecs :=
  ⟨SpecEntry.Impl.of (cpc_bv_read_monom_wp Γ (has_cpc_rd_u64 hV) (has_cpc_node_addr hV)
     (has_cpc_aux_rd32 hC) (has_cpc_node_lit_base hC) (has_cpc_node_lit_bound hC)),
   SpecEntry.Impl.of (cpc_bv_accum_expr_wp Γ (has_cpc_node_addr hV) (has_cpc_aux_rd32 hC)
     (has_cpc_bv_read_monom hB)),
   SpecEntry.Impl.of (cpc_bv_neg_poly_acc_wp Γ (has_cpc_aux_rd64 hC)),
   SpecEntry.Impl.of (cpc_bv_check_poly_match_wp Γ (has_bvpoly_width_mask hAgree)
     (has_bvpoly_sort hAgree) (has_bvpoly_check_zero hAgree) (has_cpc_bv_accum_expr hB)
     (has_cpc_bv_neg_poly_acc hB)),
   SpecEntry.Impl.of (cpc_bv_check_diff_eq_wp Γ (has_bvpoly_width_mask hAgree)
     (has_bvpoly_sort hAgree) (has_bvpoly_check_zero hAgree) (has_cpc_bv_accum_expr hB)
     (has_cpc_bv_neg_poly_acc hB)),
   SpecEntry.Impl.of (cpc_bv_lit_matches_hyp_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_unwrap_not hR) (has_cpc_bv_check_diff_eq hB)),
   SpecEntry.Impl.of (cpc_bv_justify_hyp_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_bv_lit_matches_hyp hB)),
   SpecEntry.Impl.of (cpc_bv_check_sop_wp Γ (has_cpc_node_addr hV) (has_cpc_aux_rd64 hC)
     (has_bvpoly_width_mask hAgree) (has_bvpoly_mul_acc hAgree) (has_bvpoly_sort hAgree)
     (has_bvpoly_check_zero hAgree) (has_cpc_bv_accum_expr hB)
     (has_cpc_bv_check_poly_match hB)),
   SpecEntry.Impl.of (cpc_bv_match_goal_lit_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_unwrap_not hR) (has_cpc_aux_rd64 hC)
     (has_cpc_bv_check_sop hB)),
   SpecEntry.Impl.of (cpc_bv_justify_goal_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_bv_match_goal_lit hB)),
   SpecEntry.Impl.of (cpc_check_sub_bvp_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_spack hV)
     (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)
     (has_bvpoly_width_mask hAgree) (has_bvpoly_poly_end hAgree)
     (has_bvpoly_check_bytes hAgree) (has_cpc_bv_justify_hyp hB)
     (has_cpc_bv_justify_goal hB)),
   SpecEntry.Impl.of (cpc_lrat_is_ws_wp Γ),
   SpecEntry.Impl.of (cpc_lrat_skip_ws_comments_wp Γ (has_cpc_rd_u8 hV)
     (has_cpc_lrat_is_ws hB)),
   SpecEntry.Impl.of (cpc_lrat_parse_nat_wp Γ (has_cpc_rd_u8 hV) (has_cpc_lrat_is_ws hB)),
   SpecEntry.Impl.of (cpc_lrat_parse_clause_wp Γ (has_cpc_rd_u8 hV)
     (has_cpc_lrat_skip_ws_comments hB) (has_cpc_lrat_parse_nat hB)),
   SpecEntry.Impl.of (cpc_lrat_lit_in_clause_wp Γ (has_cpc_unwrap_not hR)
     (has_cpc_aux_rd32 hC)),
   SpecEntry.Impl.of (cpc_lrat_formula_entails_cl_wp Γ (has_cpc_rd_u32 hV)
     (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)
     (has_cpc_lrat_lit_in_clause hB)),
   SpecEntry.Impl.of (cpc_check_sub_lrat_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_spack hV)
     (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC) (has_lb_parse_dimacs_header hAgree)
     (has_lrat_check_bytes hAgree) (has_cpc_lrat_skip_ws_comments hB)
     (has_cpc_lrat_parse_clause hB) (has_cpc_lrat_formula_entails_cl hB)),
   trivial⟩

#assert_std3 cpcSubBvpLrat_tableImpl
#assert_std3 cpc_check_sub_bvp_wp
#assert_std3 cpc_check_sub_lrat_wp

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
