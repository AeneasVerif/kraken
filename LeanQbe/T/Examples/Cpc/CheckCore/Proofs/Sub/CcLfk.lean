/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Cc
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk1
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LfkScale
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk2
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk3
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk4
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LiaBb
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared `CC01`, `LFK1`/`ORD1`, & `LIA B&B` Segment Implementation (`Sub.CcLfk`)

Assembles all 21 verified C0 sub-checker functions in `cpc_sub_cc_lfk_fns` (`cpc_check_sub_cc`
`0x0082`, `cpc_check_sub_lfk` `0x0084` `flags = 0/1`, and `cpc_check_sub_lia_bb` `0x0087`
`flags = 0`) into the unified segment certificate `cpcSubCcLfk_tableImpl` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

public section

/-- All 24 functions of `cpc_sub_cc_lfk_fns` satisfy `subCcLfkSpecs` (`<= std3`). -/
theorem cpcSubCcLfk_tableImpl (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hExt : Γ.Sat extSpecs) (hV : Γ.Sat specs) (hR : Γ.Sat rulesSpecs) (hC : Γ.Sat subCcLfkSpecs) :
    TableImpl Γ cpc_sub_cc_lfk_fns subCcLfkSpecs :=
  ⟨SpecEntry.Impl.of (cpc_aux_rd32_wp Γ (has_cpc_rd_u8 hV)),
   SpecEntry.Impl.of (cpc_aux_rd64_wp Γ (has_cpc_aux_rd32 hC)),
   SpecEntry.Impl.of (cpc_cert_aux_off_wp Γ),
   SpecEntry.Impl.of (cpc_node_lit_base_wp Γ),
   SpecEntry.Impl.of (cpc_node_lit_bound_wp Γ),
   SpecEntry.Impl.of (cpc_sym_addr_wp Γ),
   SpecEntry.Impl.of (cpc_eq_matches_wp Γ (has_cpc_node_addr hV)),
   SpecEntry.Impl.of (cpc_lit_justifies_eq_wp Γ (has_cpc_unwrap_not hR) (has_cpc_eq_matches hC)),
   SpecEntry.Impl.of (cpc_justify_eq_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_lit_justifies_eq hC)),
   SpecEntry.Impl.of (cpc_check_sub_cc_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (has_cpc_node_pool_base hR) (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC)
     (has_cpc_sym_addr hC) (has_cpc_justify_eq hC) (has_cc_solve_bytes hAgree)),
   SpecEntry.Impl.of (cpc_lin_mul_i64_wp Γ),
   SpecEntry.Impl.of (cpc_lin_read_const_wp Γ (has_cpc_node_addr hV) (has_cpc_node_lit_base hC)
     (has_cpc_node_lit_bound hC) (has_cpc_rd_u64 hV)),
   SpecEntry.Impl.of (cpc_lin_scale_const_wp Γ (has_cpc_lin_read_const hC)
     (has_cpc_lin_mul_i64 hC) (has_cpc_node_addr hV) (has_cpc_node_lit_base hC)
     (has_cpc_node_lit_bound hC) (has_cpc_rd_u64 hV)),
   SpecEntry.Impl.of (cpc_lin_const_den_wp Γ (has_cpc_lin_read_const hC) (has_cpc_node_addr hV)
     (has_cpc_node_lit_base hC) (has_cpc_node_lit_bound hC) (has_cpc_rd_u64 hV)),
   SpecEntry.Impl.of (cpc_lin_expr_lcm_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_gcd64 hExt)
     (has_cpc_lin_const_den hC) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)
     (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_lin_accum_expr_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_node_pool_base hR) (has_cpc_rd_u32 hV)
     (has_cpc_lin_scale_const hC)),
   SpecEntry.Impl.of (cpc_match_lfk_atom_wp Γ (has_cpc_unwrap_not hR) (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_aux_rd64 hC) (has_cpc_lin_expr_lcm hC)
     (has_cpc_gcd64 hExt) (has_cpc_lin_accum_expr hC)),
   SpecEntry.Impl.of (cpc_justify_lfk_hyp_wp Γ (has_cpc_aux_rd64 hC) (has_cpc_rd_u32 hV)
     (has_cpc_match_lfk_atom hC) (has_cpc_node_addr hV) (has_cpc_node_pool_base hR)),
   SpecEntry.Impl.of (cpc_validate_vmap_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_node_spack hV)),
   SpecEntry.Impl.of (cpc_check_ord_edges_wp Γ (has_cpc_aux_rd64 hC) (has_cpc_justify_lfk_hyp hC)),
   SpecEntry.Impl.of (cpc_check_sub_lfk_wp Γ hAgree (has_cpc_cert_aux_off hC) (has_cpc_rd_u32 hV)
     (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC) (has_cpc_validate_vmap hC)
     (has_cpc_justify_lfk_hyp hC) (has_cpc_check_ord_edges hC)),
   SpecEntry.Impl.of (cpc_match_bb_path_bound_wp Γ (has_cpc_aux_rd32 hC) (has_cpc_aux_rd64 hC)),
   SpecEntry.Impl.of (cpc_check_bb_leaf_wp Γ (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC)
     (has_cpc_aux_rd64 hC) (has_cpc_validate_vmap hC) (has_cpc_justify_lfk_hyp hC)
     (has_cpc_match_bb_path_bound hC) (has_lfk_check_bytes hAgree)),
   SpecEntry.Impl.of (cpc_check_sub_lia_bb_wp Γ (has_cpc_rd_u32 hV) (has_cpc_rd_u64 hV)
     (has_cpc_node_spack hV) (has_cpc_cert_aux_off hC) (has_cpc_aux_rd32 hC)
     (has_cpc_check_bb_leaf hC)),
   trivial⟩

#assert_std3 cpcSubCcLfk_tableImpl
#assert_std3 cpc_check_sub_cc_wp
#assert_std3 cpc_check_sub_lfk_wp
#assert_std3 cpc_check_sub_lia_bb_wp

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
