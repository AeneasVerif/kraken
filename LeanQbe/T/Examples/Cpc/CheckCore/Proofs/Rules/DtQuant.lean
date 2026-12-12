/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.Helpers1a
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.Helpers1b
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.Helpers2
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.Helpers3
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta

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

private theorem has_at {Γ : Env} {specs : List SpecEntry} (h : Γ.Sat specs)
    (k : Nat) {nm : String} {as bs : List Ty} {sp : Spec as bs}
    (hget : specs[k]? = some ⟨nm, as, bs, sp, true⟩)
    (hxf : sp.XFree) : Γ.Has nm sp :=
  h.has (List.mem_of_getElem? hget) hxf

private theorem xf_var : cpcNodeIsVarSymSpec.XFree := by xfree
private theorem xf_pool : cpcNodePoolBaseSpec.XFree := by xfree
private theorem xf_unw : cpcUnwrapNotSpec.XFree := by xfree
private theorem xf_mat : cpcMatchNotSpec.XFree := by xfree
private theorem xf_child : cpcChildInOpSpec.XFree := by xfree
private theorem xf_bin : cpcBinChildrenSpec.XFree := by xfree
private theorem xf_2lit : cpcCheckTseitin2LitSpec.XFree := by xfree
private theorem xf_3lit : cpcCheckTseitin3LitSpec.XFree := by xfree
private theorem xf_nary : cpcCheckTseitinNarySpec.XFree := by xfree
private theorem xf_fctor : cpcDtFindCtorSpec.XFree := by xfree
private theorem xf_fpair : cpcDtFindPairSpec.XFree := by xfree
private theorem xf_tctor : cpcDtTermCtorSpec.XFree := by xfree
private theorem xf_split : cpcCheckDtSplitSpec.XFree := by xfree
private theorem xf_core : cpcCheckDtCoreSpec.XFree := by xfree
private theorem xf_cycle : cpcCheckDtCycleSpec.XFree := by xfree
private theorem xf_closed : cpcTermIsClosedSpec.XFree := by xfree
private theorem xf_subst : cpcCheckSubstIterSpec.XFree := by xfree

private theorem hr_var {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_node_is_var_sym" cpcNodeIsVarSymSpec := has_at h 0 rfl xf_var
private theorem hr_pool {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec := has_at h 1 rfl xf_pool
private theorem hr_unw {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec := has_at h 2 rfl xf_unw
private theorem hr_mat {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_match_not" cpcMatchNotSpec := has_at h 3 rfl xf_mat
private theorem hr_child {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_child_in_op" cpcChildInOpSpec := has_at h 4 rfl xf_child
private theorem hr_bin {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_bin_children" cpcBinChildrenSpec := has_at h 5 rfl xf_bin
private theorem hr_2lit {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_tseitin_2lit" cpcCheckTseitin2LitSpec := has_at h 6 rfl xf_2lit
private theorem hr_3lit {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec := has_at h 7 rfl xf_3lit
private theorem hr_nary {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_tseitin_nary" cpcCheckTseitinNarySpec := has_at h 8 rfl xf_nary
private theorem hr_fctor {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec := has_at h 10 rfl xf_fctor
private theorem hr_fpair {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec := has_at h 11 rfl xf_fpair
private theorem hr_tctor {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec := has_at h 12 rfl xf_tctor
private theorem hr_split {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_dt_split" cpcCheckDtSplitSpec := has_at h 13 rfl xf_split
private theorem hr_core {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_dt_core" cpcCheckDtCoreSpec := has_at h 14 rfl xf_core
private theorem hr_cycle {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_dt_cycle" cpcCheckDtCycleSpec := has_at h 15 rfl xf_cycle
private theorem hr_closed {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_term_is_closed" cpcTermIsClosedSpec := has_at h 16 rfl xf_closed
private theorem hr_subst {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_subst_iter" cpcCheckSubstIterSpec := has_at h 17 rfl xf_subst

public section

/-- All 19 functions of `cpc_rules_fns` satisfy `rulesSpecs` under any `Γ` satisfying `extSpecs`
and `rulesSpecs` (`<= std3`). -/
theorem cpcRules_tableImpl (Γ : Env) (hExt : Γ.Sat extSpecs) (hR : Γ.Sat rulesSpecs) :
    TableImpl Γ cpc_rules_fns rulesSpecs :=
  let hV := sat_validate_of_ext hExt
  ⟨SpecEntry.Impl.of (cpc_node_is_var_sym_wp Γ (has_cpc_node_addr hV)),
   SpecEntry.Impl.of (cpc_node_pool_base_wp Γ (has_cpc_local_pool_base hV)),
   SpecEntry.Impl.of (cpc_unwrap_not_wp Γ (has_cpc_node_addr hV)),
   SpecEntry.Impl.of (cpc_match_not_wp Γ (hr_unw hR)),
   SpecEntry.Impl.of (cpc_child_in_op_wp Γ (has_cpc_node_addr hV) (hr_pool hR) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_bin_children_wp Γ (has_cpc_node_addr hV) (hr_pool hR)
     (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_check_tseitin_2lit_wp Γ (has_cpc_node_addr hV)
     (hr_unw hR) (hr_mat hR) (hr_child hR)),
   SpecEntry.Impl.of (cpc_check_tseitin_3lit_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (hr_pool hR) (has_cpc_rd_u32 hV)
     (hr_unw hR) (hr_mat hR) (hr_bin hR)),
   SpecEntry.Impl.of (cpc_check_tseitin_nary_wp Γ (has_cpc_node_addr hV)
     (hr_pool hR) (has_cpc_rd_u32 hV) (hr_unw hR) (hr_mat hR)),
   SpecEntry.Impl.of (cpc_check_tseitin_wp Γ (has_cpc_rd_u32 hV) (has_cpc_node_addr hV)
     (hr_pool hR) (hr_2lit hR) (hr_3lit hR) (hr_nary hR)),
   SpecEntry.Impl.of (cpc_dt_find_ctor_wp Γ (has_cpc_prob_dt_off hExt) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_dt_find_pair_wp Γ (has_cpc_prob_dt_off hExt) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_dt_term_ctor_wp Γ (has_cpc_node_addr hV) (hr_pool hR)
     (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_check_dt_split_wp Γ (has_cpc_prob_dt_off hExt)
     (has_cpc_node_addr hV) (hr_pool hR) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_check_dt_core_wp Γ (has_cpc_prob_dt_off hExt)
     (has_cpc_node_addr hV) (has_cpc_node_spack hV) (has_cpc_rd_u32 hV)
     (hr_pool hR) (hr_unw hR) (hr_bin hR) (hr_fctor hR) (hr_fpair hR) (hr_tctor hR)),
   SpecEntry.Impl.of (cpc_check_dt_cycle_wp Γ (has_cpc_node_addr hV)
     (has_cpc_node_spack hV) (has_cpc_rd_u32 hV) (hr_pool hR) (hr_unw hR) (hr_fctor hR)),
   SpecEntry.Impl.of (cpc_term_is_closed_wp Γ (hr_var hR)
     (has_cpc_node_addr hV) (hr_pool hR) (has_cpc_rd_u32 hV)),
   SpecEntry.Impl.of (cpc_check_subst_iter_wp Γ (has_cpc_node_addr hV)
     (hr_pool hR) (has_cpc_rd_u32 hV) (has_cpc_node_spack hV) (hr_closed hR) (hr_var hR)),
   SpecEntry.Impl.of (cpc_check_dt_quant_wp Γ (hr_split hR) (hr_core hR) (hr_cycle hR)
     (has_cpc_rd_u32 hV) (has_cpc_node_addr hV) (hr_subst hR) (hr_bin hR) (hr_unw hR)),
   trivial⟩

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
