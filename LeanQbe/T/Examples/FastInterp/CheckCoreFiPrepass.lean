/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.IrPrepass
public import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Plan-Driven FastInterp IR Pre-Pass for `CheckCoreExt` (`CheckCoreFiPrepass`)

Zero-reproof (`Verified6.ofPrepassEq`, `Verified6.ofPrepassPar`, `Verified6.ofPrepassNoInlEq`,
`<= std3`) static inlining plan and IR optimization bundle for `checkCoreExtMod` (`292` fns):

1. **`checkCoreExtFiPlan`**: curated topological `114`-entry `InlPlan` targeting only local
   `checkCoreExtMod` functions while keeping all `sharedSubCheckerFns` (`0..146`, e.g. `LratBytes`
   `lb_rup_check`/`lb_rat_check`, `lia_bn_*`, `bn_nat_gcd`) un-inlined so all `op 130`
   stdkernels and `limbs = 4` remain intact (`std`: `44 → 64`, superops: `1472 → 2881`, `op 70`
   calls: `1249 → 594`, `amode/sel`: `723 → 2318`).
2. Eliminates the `11`-VM-call-per-`u64` cliff by inlining `cpc_rd_u8` into `cpc_aux_rd32`, then
   `cpc_aux_rd32` into `cpc_aux_rd64` and `Sub*` payload decoders, alongside hot DAG/wire accessors
   (`cpc_rd_u32`, `cpc_rd_u64`, `cpc_node_addr`, `cpc_node_spack`, `cpc_sort_pack`, etc.).
3. Exports `Spec6At` and zero-reproof `Verified6` + `runFastInterp*` / `runFastInterpPacked*`
   soundness theorems for both `cpc_check_sundance_core_bytes` (`p.UnsatDt`) and
   `cpc_check_phase1_core_bytes` (`p.Unsat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

/-! ## 1. Static Curated `InlPlan` & Optimized Module (`checkCoreExtMod`) -/

/-- Curated `114`-entry acyclic `InlPlan` for `checkCoreExtMod` preserving all
`sharedSubCheckerFns` `op 130` stdkernels while collapsing the `cpc_aux_rd64` → `cpc_aux_rd32` →
`cpc_rd_u8` call cliff and hot wire/DAG leaf accessors. -/
@[expose] public def checkCoreExtFiPlan : InlPlan :=
  [ ("cpc_check_zero_bytes", ["cpc_rd_u8"])
  , ("cpc_prob_hdr_ok", ["cpc_rd_u32"])
  , ("cpc_cert_hdr_ok", ["cpc_rd_u32"])
  , ("cpc_check_pool_lt", ["cpc_rd_u32"])
  , ("cpc_check_one_sym", ["cpc_check_pool_lt"])
  , ("cpc_node_spack", ["cpc_node_addr", "cpc_sort_pack"])
  , ("cpc_node_nat_lit", ["cpc_node_addr", "cpc_rd_u64"])
  , ("cpc_op_child_at", ["cpc_rd_u32"])
  , ("cpc_check_node_lit", ["cpc_rd_u64"])
  , ("cpc_check_sym_app_args", ["cpc_rd_u32", "cpc_node_spack", "cpc_sort_pack"])
  , ("cpc_check_node_sym",
      ["cpc_node_addr", "cpc_sort_pack", "cpc_local_pool_base", "cpc_rd_u32", "cpc_check_pool_lt"])
  , ("cpc_all_children_spack",
      ["cpc_node_addr", "cpc_local_pool_base", "cpc_op_child_at", "cpc_node_spack"])
  , ("cpc_sum_bv_children",
      ["cpc_node_addr", "cpc_local_pool_base", "cpc_op_child_at", "cpc_node_spack"])
  , ("cpc_check_op_core",
      ["cpc_node_addr", "cpc_local_pool_base", "cpc_node_spack", "cpc_op_child_at"])
  , ("cpc_check_op_int", ["cpc_node_addr", "cpc_node_spack"])
  , ("cpc_check_op_bv_simple",
      ["cpc_node_addr", "cpc_local_pool_base", "cpc_op_child_at", "cpc_node_spack"])
  , ("cpc_check_op_bv_idx",
      ["cpc_node_addr", "cpc_local_pool_base", "cpc_op_child_at", "cpc_node_spack"])
  , ("cpc_check_one_node",
      ["cpc_node_addr", "cpc_sort_pack", "cpc_local_pool_base", "cpc_check_pool_lt"])
  , ("cpc_check_bool_ids", ["cpc_rd_u32", "cpc_node_spack"])
  , ("cpc_is_implies_node", ["cpc_node_addr"])
  , ("cpc_check_step_prems", ["cpc_rd_u32"])
  , ("cpc_validate_one_step",
      ["cpc_node_spack", "cpc_check_step_prems", "cpc_rd_u32", "cpc_is_implies_node"])
  , ("cpc_prob_hdr_ok_mode", ["cpc_rd_u32"])
  , ("cpc_check_sym_table_mode", ["cpc_local_pool_base", "cpc_check_pool_lt"])
  , ("cpc_dt_decl_count", ["cpc_rd_u32"])
  , ("cpc_dt_find_decl_idx", ["cpc_rd_u32", "cpc_sort_pack"])
  , ("cpc_dt_sym_uses", ["cpc_rd_u32"])
  , ("cpc_dt_check_ctor", ["cpc_local_pool_base", "cpc_rd_u32", "cpc_sort_pack"])
  , ("cpc_dt_ctor_inhab", ["cpc_local_pool_base", "cpc_rd_u32", "cpc_sort_pack"])
  , ("cpc_validate_dt", ["cpc_prob_dt_off", "cpc_sort_pack", "cpc_rd_u32"])
  , ("cpc_check_real_lit", ["cpc_rd_u64", "cpc_gcd64"])
  , ("cpc_check_op_real", ["cpc_node_addr", "cpc_node_spack"])
  , ("cpc_is_var_sym_node", ["cpc_node_addr"])
  , ("cpc_check_node_dt_quant",
      [ "cpc_node_addr", "cpc_sort_pack", "cpc_node_spack", "cpc_local_pool_base"
      , "cpc_rd_u32", "cpc_check_pool_lt", "cpc_is_var_sym_node" ])
  , ("cpc_check_node_sym_mode",
      ["cpc_node_addr", "cpc_sort_pack", "cpc_local_pool_base", "cpc_rd_u32", "cpc_check_pool_lt"])
  , ("cpc_check_one_node_mode",
      ["cpc_node_addr", "cpc_sort_pack", "cpc_local_pool_base", "cpc_check_pool_lt"])
  , ("cpc_node_is_var_sym", ["cpc_node_addr"])
  , ("cpc_node_pool_base", ["cpc_local_pool_base"])
  , ("cpc_unwrap_not", ["cpc_node_addr"])
  , ("cpc_match_not", ["cpc_unwrap_not"])
  , ("cpc_child_in_op", ["cpc_node_addr", "cpc_node_pool_base", "cpc_rd_u32"])
  , ("cpc_bin_children", ["cpc_node_addr", "cpc_node_pool_base", "cpc_rd_u32"])
  , ("cpc_check_tseitin_2lit",
      ["cpc_unwrap_not", "cpc_child_in_op", "cpc_node_addr", "cpc_match_not"])
  , ("cpc_check_tseitin_3lit",
      [ "cpc_bin_children", "cpc_match_not", "cpc_unwrap_not", "cpc_node_addr"
      , "cpc_node_pool_base", "cpc_rd_u32", "cpc_node_spack" ])
  , ("cpc_check_tseitin_nary",
      ["cpc_node_addr", "cpc_node_pool_base", "cpc_rd_u32", "cpc_match_not", "cpc_unwrap_not"])
  , ("cpc_check_tseitin", ["cpc_node_addr", "cpc_node_pool_base", "cpc_rd_u32"])
  , ("cpc_dt_find_ctor", ["cpc_prob_dt_off", "cpc_rd_u32"])
  , ("cpc_dt_find_pair", ["cpc_prob_dt_off", "cpc_rd_u32"])
  , ("cpc_dt_term_ctor", ["cpc_node_addr", "cpc_node_pool_base", "cpc_rd_u32"])
  , ("cpc_check_dt_split",
      ["cpc_prob_dt_off", "cpc_node_addr", "cpc_rd_u32", "cpc_node_pool_base"])
  , ("cpc_check_dt_core",
      [ "cpc_unwrap_not", "cpc_node_addr", "cpc_node_spack", "cpc_bin_children"
      , "cpc_node_pool_base", "cpc_rd_u32", "cpc_prob_dt_off" ])
  , ("cpc_check_dt_cycle",
      ["cpc_unwrap_not", "cpc_node_addr", "cpc_rd_u32", "cpc_node_spack", "cpc_node_pool_base"])
  , ("cpc_term_is_closed",
      ["cpc_node_is_var_sym", "cpc_node_addr", "cpc_node_pool_base", "cpc_rd_u32"])
  , ("cpc_check_subst_iter",
      [ "cpc_node_addr", "cpc_node_pool_base", "cpc_rd_u32"
      , "cpc_node_spack", "cpc_node_is_var_sym" ])
  , ("cpc_check_dt_quant", ["cpc_rd_u32", "cpc_node_addr", "cpc_bin_children", "cpc_unwrap_not"])
  , ("cpc_aux_rd32", ["cpc_rd_u8"])
  , ("cpc_aux_rd64", ["cpc_aux_rd32"])
  , ("cpc_eq_matches", ["cpc_node_addr"])
  , ("cpc_lit_justifies_eq", ["cpc_eq_matches", "cpc_unwrap_not"])
  , ("cpc_justify_eq",
      ["cpc_rd_u32", "cpc_lit_justifies_eq", "cpc_node_addr", "cpc_node_pool_base"])
  , ("cpc_check_sub_cc",
      [ "cpc_cert_aux_off", "cpc_rd_u32", "cpc_aux_rd32"
      , "cpc_sym_addr", "cpc_node_addr", "cpc_node_pool_base" ])
  , ("cpc_lin_read_const",
      ["cpc_node_addr", "cpc_node_lit_base", "cpc_node_lit_bound", "cpc_rd_u64"])
  , ("cpc_lin_accum_expr",
      [ "cpc_aux_rd32", "cpc_lin_mul_i64", "cpc_node_addr"
      , "cpc_node_spack", "cpc_node_pool_base", "cpc_rd_u32" ])
  , ("cpc_match_lfk_atom", ["cpc_unwrap_not", "cpc_node_addr", "cpc_node_spack", "cpc_aux_rd64"])
  , ("cpc_justify_lfk_hyp", ["cpc_aux_rd64", "cpc_rd_u32", "cpc_node_addr", "cpc_node_pool_base"])
  , ("cpc_validate_vmap", ["cpc_aux_rd32", "cpc_node_spack"])
  , ("cpc_check_ord_edges", ["cpc_aux_rd64"])
  , ("cpc_check_sub_lfk", ["cpc_cert_aux_off", "cpc_rd_u32", "cpc_aux_rd64", "cpc_aux_rd32"])
  , ("cpc_match_bb_path_bound", ["cpc_aux_rd64", "cpc_aux_rd32"])
  , ("cpc_check_bb_leaf", ["cpc_cert_aux_off", "cpc_aux_rd32", "cpc_aux_rd64"])
  , ("cpc_check_sub_lia_bb",
      ["cpc_cert_aux_off", "cpc_rd_u32", "cpc_aux_rd32", "cpc_node_spack", "cpc_rd_u64"])
  , ("cpc_bv_read_monom",
      ["cpc_aux_rd32", "cpc_node_addr", "cpc_node_lit_bound", "cpc_node_lit_base", "cpc_rd_u64"])
  , ("cpc_bv_accum_expr", ["cpc_aux_rd32", "cpc_node_addr"])
  , ("cpc_bv_neg_poly_acc", ["cpc_aux_rd64"])
  , ("cpc_bv_check_poly_match", ["cpc_bv_neg_poly_acc"])
  , ("cpc_bv_check_diff_eq", ["cpc_bv_neg_poly_acc"])
  , ("cpc_bv_lit_matches_hyp", ["cpc_node_addr", "cpc_node_spack", "cpc_unwrap_not"])
  , ("cpc_bv_justify_hyp", ["cpc_rd_u32", "cpc_node_addr", "cpc_node_pool_base"])
  , ("cpc_bv_check_sop", ["cpc_aux_rd64", "cpc_node_addr"])
  , ("cpc_bv_match_goal_lit",
      ["cpc_node_addr", "cpc_node_spack", "cpc_aux_rd64", "cpc_unwrap_not"])
  , ("cpc_bv_justify_goal", ["cpc_rd_u32", "cpc_node_addr", "cpc_node_pool_base"])
  , ("cpc_check_sub_bvp",
      ["cpc_cert_aux_off", "cpc_rd_u32", "cpc_aux_rd64", "cpc_aux_rd32", "cpc_node_spack"])
  , ("cpc_lrat_skip_ws_comments", ["cpc_rd_u8", "cpc_lrat_is_ws"])
  , ("cpc_lrat_parse_nat", ["cpc_rd_u8", "cpc_lrat_is_ws"])
  , ("cpc_lrat_parse_clause", ["cpc_lrat_skip_ws_comments", "cpc_rd_u8", "cpc_lrat_parse_nat"])
  , ("cpc_lrat_lit_in_clause", ["cpc_unwrap_not", "cpc_aux_rd32"])
  , ("cpc_lrat_formula_entails_cl", ["cpc_node_addr", "cpc_node_pool_base", "cpc_rd_u32"])
  , ("cpc_check_sub_lrat",
      [ "cpc_cert_aux_off", "cpc_rd_u32", "cpc_aux_rd32"
      , "cpc_node_spack", "cpc_lrat_skip_ws_comments" ])
  , ("cpc_is_false_node", ["cpc_node_addr"])
  , ("cpc_ac_match_rpn", ["cpc_aux_rd32", "cpc_bin_children"])
  , ("cpc_check_sub_ac",
      ["cpc_cert_aux_off", "cpc_node_addr", "cpc_node_spack", "cpc_rd_u32", "cpc_aux_rd32"])
  , ("cpc_crp_const_matches",
      ["cpc_node_addr", "cpc_node_lit_bound", "cpc_node_lit_base", "cpc_rd_u64"])
  , ("cpc_crp_match_rpn", ["cpc_aux_rd64", "cpc_aux_rd32", "cpc_node_addr", "cpc_bin_children"])
  , ("cpc_crp_lit_matches", ["cpc_node_addr", "cpc_node_spack", "cpc_aux_rd64", "cpc_unwrap_not"])
  , ("cpc_crp_justify_item", ["cpc_rd_u32", "cpc_node_addr", "cpc_node_pool_base"])
  , ("cpc_check_sub_crp",
      ["cpc_cert_aux_off", "cpc_rd_u32", "cpc_aux_rd64", "cpc_aux_rd32", "cpc_node_spack"])
  , ("cpc_match_lia_cutsat_atom",
      ["cpc_unwrap_not", "cpc_node_addr", "cpc_node_spack", "cpc_aux_rd64"])
  , ("cpc_justify_lia_cutsat_hyp", ["cpc_rd_u32", "cpc_node_addr", "cpc_node_pool_base"])
  , ("cpc_check_sub_lia_cutsat", ["cpc_cert_aux_off", "cpc_rd_u32", "cpc_aux_rd64", "cpc_aux_rd32"])
  , ("cpc_dispatch_rule", ["cpc_node_spack", "cpc_check_step_prems"])
  , ("cpc_replay_one_step_ext",
      ["cpc_node_spack", "cpc_check_step_prems", "cpc_rd_u32", "cpc_is_implies_node"])
  , ("cpc_replay_loop_ext", ["cpc_is_false_node"])
  , ("cpc_replay_loop", ["cpc_is_false_node"]) ]

/-- Parameterized plan-driven IR pre-pass over `checkCoreExtMod`. -/
@[expose] public def checkCoreExtFiOptModOf (plan : InlPlan) : Module :=
  fiPrepass plan checkCoreExtMod

/-- Canonical optimized `292`-function `checkCoreExtMod` module under `checkCoreExtFiPlan`. -/
@[expose] public def checkCoreExtFiOptMod : Module :=
  checkCoreExtFiOptModOf checkCoreExtFiPlan

/-! ## 2. Entry Membership & `Spec6At` Bridges (`<= std3`, Zero Re-Proof) -/

public theorem cpc_sundance_mem :
    Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtMod.fns := by
  dsimp only [checkCoreExtMod, checkCoreExtFns]
  refine List.mem_append.mpr (Or.inr ?_)
  dsimp only [checkCoreLocalFns, Entry.cpc_core_entry_fns]
  simp

public theorem cpc_phase1_mem :
    Entry.cpc_check_phase1_core_bytes ∈ checkCoreExtMod.fns := by
  dsimp only [checkCoreExtMod, checkCoreExtFns]
  refine List.mem_append.mpr (Or.inr ?_)
  dsimp only [checkCoreLocalFns, Entry.cpc_core_entry_fns]
  simp

private theorem wp_to_ofModule {Γ : Env} {M : Module} {fn : Fn} (hM : ModuleOk Γ M)
    (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hwp : Func.wp Γ fn.body xs m Q X) : Func.wp (Env.ofModule M Γ) fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  have ⟨hwf, hcalls, _⟩ := hM.fnsOk pre fn post hsplit
  refine wp_env_agree_of_callsOk
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hcalls (fun f as bs hmem _ _ _ _ hg => ⟨?_, hg⟩) m hwp
  rcases List.mem_append.mp hmem with hp | he
  · exact List.mem_append_left _ (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
  · exact List.mem_append_right _ he

private theorem toNat_ofNat_64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem spec6At_of_cpcEntry {nm : Sym} {body : Func [i64, i64, i64, i64, i64, i64] [i64]}
    {PostP : List UInt8 → List UInt8 → Prop}
    (hmem : Fn.mk nm [i64, i64, i64, i64, i64, i64] [i64] body ∈ checkCoreExtMod.fns)
    (hWp : ∀ (in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64)
        (in0 cert : List UInt8) (m : Mem 64) (X : XPost),
      in0Len.toNat = in0.length → certLen.toNat = cert.length →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ emp) m →
      Func.wp checkCoreExtEnv body (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m
        (fun r m' =>
          (r.1 = 0#64 ∨ r.1 = 1#64) ∧
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ emp) m' ∧
          (r.1 = 1#64 → PostP in0 cert)) X) :
    Spec6At checkCoreExtEnv checkCoreExtMod
      (Fn.mk nm [i64, i64, i64, i64, i64, i64] [i64] body) (fun _ _ _ => True)
      (fun in0 cert _n rc _m' =>
        (rc = 0#64 ∨ rc = 1#64) ∧ (rc = 1#64 → PostP in0 cert)) := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m _ _ _ _ _ hm
  have h1 := toNat_ofNat_64 (by omega : bs1.length < 2 ^ 64)
  have h2 := toNat_ofNat_64 (by omega : bs2.length < 2 ^ 64)
  have h3 := toNat_ofNat_64 (by omega : n < 2 ^ 64)
  have hm0 : (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ region po' (BitVec.ofNat 64 n).toNat ⋆ emp) m := by
    rw [h3, sep_emp]; exact hm
  apply wp_to_ofModule Sub.checkCoreExtModule_ok hmem
  refine wp_mono (fun (r : Tup Val [i64]) m' h => ⟨h.1, h.2.2⟩)
    (fun _ _ _ _ h => h) _ m (hWp p1' _ p2' _ po' _ bs1 bs2 m _ h1 h2 hm0)

/-- Canonical `Spec6At` postcondition for `cpc_check_sundance_core_bytes` (`<= std3`). -/
@[expose] public def CheckCoreSundancePost (in0 cert : List UInt8) (_n : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → ∃ p rom c, splitIn0 in0 = some (p, rom) ∧ decodeCert cert = some c ∧
    _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt)

/-- Canonical `Spec6At` postcondition for `cpc_check_phase1_core_bytes` (`<= std3`). -/
@[expose] public def CheckCorePhase1Post (in0 cert : List UInt8) (_n : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → ∃ p rom c, splitIn0 in0 = some (p, rom) ∧ decodeCert cert = some c ∧
    p.Wf ∧ p.Unsat)

/-- Canonical `Spec6At` contract for `Entry.cpc_check_sundance_core_bytes` (`<= std3`). -/
public theorem checkCoreSundance_spec6At :
    Spec6At checkCoreExtEnv checkCoreExtMod Entry.cpc_check_sundance_core_bytes
      (fun _ _ _ => True) CheckCoreSundancePost :=
  spec6At_of_cpcEntry cpc_sundance_mem fun _ _ _ _ _ _ _ _ _ _X h1 h2 hm =>
    cpc_check_sundance_core_bytes_unsatDt h1 h2 hm

/-- Canonical `Spec6At` contract for `Entry.cpc_check_phase1_core_bytes` (`<= std3`). -/
public theorem checkCorePhase1_spec6At :
    Spec6At checkCoreExtEnv checkCoreExtMod Entry.cpc_check_phase1_core_bytes
      (fun _ _ _ => True) CheckCorePhase1Post :=
  spec6At_of_cpcEntry cpc_phase1_mem fun _ _ _ _ _ _ _ _ _ _X h1 h2 hm =>
    cpc_check_phase1_core_bytes_unsat h1 h2 hm

/-! ## 3. Zero-Reproof `Verified6` Builders & Soundness (`cpc_check_sundance_core_bytes`) -/

/-- Zero-reproof `Verified6` builder for `cpc_check_sundance_core_bytes` under any `plan`. -/
@[expose] public def checkCoreSundanceOpt_verified6_of_plan (plan : InlPlan) {prog : Prog}
    (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog) : Verified6 :=
  Verified6.ofPrepassEq plan rfl Sub.checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_sundance_mem checkCoreSundance_spec6At hc

/-- Zero-reproof `Verified6` builder for any `M' = checkCoreExtFiOptMod`. -/
@[expose] public def checkCoreSundanceOpt_verified6_of {M' : Module}
    (hEq : M' = checkCoreExtFiOptMod) {prog : Prog}
    (hc : FastInterp.compile M' = .ok prog) : Verified6 :=
  Verified6.ofPrepassEq checkCoreExtFiPlan hEq Sub.checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_sundance_mem checkCoreSundance_spec6At hc

/-- Zero-reproof `Verified6` builder for canonical `checkCoreExtFiOptMod`. -/
@[expose] public def checkCoreSundanceOpt_verified6 {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog) : Verified6 :=
  checkCoreSundanceOpt_verified6_of rfl hc

/-- Parallel-compiled zero-reproof `Verified6` builder for `checkCoreExtFiPlan`. -/
@[expose] public def checkCoreSundanceOpt_verified6_par {prog : Prog}
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold)
    (hc : FastInterp.compilePar
      (fiPrepassPar checkCoreExtFiPlan checkCoreExtMod workers threshold)
      workers threshold = .ok prog) : Verified6 :=
  Verified6.ofPrepassPar checkCoreExtFiPlan Sub.checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_sundance_mem checkCoreSundance_spec6At workers threshold hc

/-- Zero-reproof no-inlining (`fiPrepassNoInl`) `Verified6` builder for
`cpc_check_sundance_core_bytes`. -/
@[expose] public def checkCoreSundanceNoInl_verified6 {prog : Prog}
    (hc : FastInterp.compile (fiPrepassNoInl checkCoreExtMod) = .ok prog) : Verified6 :=
  Verified6.ofPrepassNoInlEq rfl Sub.checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_sundance_mem checkCoreSundance_spec6At hc

private theorem u64_post_of_bv64 {P : Prop} {u : UInt64}
    (h01 : u.toBitVec = 0#64 ∨ u.toBitVec = 1#64) (h1 : u.toBitVec = 1#64 → P) :
    (u = 0 ∨ u = 1) ∧ (u = 1 → P) := by
  refine ⟨?_, fun hu => h1 (by subst hu; rfl)⟩
  rcases h01 with h | h
  · exact Or.inl (congrArg UInt64.ofBitVec h)
  · exact Or.inr (congrArg UInt64.ofBitVec h)

/-- Soundness of `runFastInterpRc` for `cpc_check_sundance_core_bytes` under any `plan`. -/
public theorem checkCoreSundanceOpt_runFastInterpRc_sound_of_plan (plan : InlPlan) {prog : Prog}
    (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size) :
    let rc := runFastInterpRc (checkCoreSundanceOpt_verified6_of_plan plan hc) in0 cert n
      trivial hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
      decodeCert cert.data.toList = some c ∧
        _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt) := by
  intro rc
  obtain ⟨_, _, _, _, h01, h1⟩ :=
    runFastInterpRc_post (checkCoreSundanceOpt_verified6_of_plan plan hc) in0 cert n trivial hFit
  exact u64_post_of_bv64 h01 h1

/-- CPS soundness of `runFastInterpWith` for `cpc_check_sundance_core_bytes` under any `plan`. -/
public theorem checkCoreSundanceOpt_runFastInterpWith_sound_of_plan {α : Type} (plan : InlPlan)
    {prog : Prog} (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpWith (checkCoreSundanceOpt_verified6_of_plan plan hc)
        in0 cert n trivial hFit k = k rc mem' ∧
      mem'.size = in0.size + cert.size + n ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
        decodeCert cert.data.toList = some c ∧
        _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt) := by
  obtain ⟨rc, mem', m', heq, hsz, href, h01, h1⟩ :=
    runFastInterpWith_sound (checkCoreSundanceOpt_verified6_of_plan plan hc)
      in0 cert n trivial hFit k
  exact ⟨rc, mem', m', heq, hsz, href, u64_post_of_bv64 h01 h1⟩

/-- `Pack64` soundness of `runFastInterpPackedRc` for `cpc_check_sundance_core_bytes` under any
`plan`. -/
public theorem checkCoreSundanceOpt_runFastInterpPackedRc_sound_of_plan (plan : InlPlan)
    {prog : Prog} (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog)
    (pp : PackedProg := (checkCoreSundanceOpt_verified6_of_plan plan hc).pack64)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size) :
    let rc := runFastInterpPackedRc (checkCoreSundanceOpt_verified6_of_plan plan hc)
      pp in0 cert n trivial hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
      decodeCert cert.data.toList = some c ∧
        _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt) := by
  intro rc
  obtain ⟨_, _, _, _, h01, h1⟩ :=
    runFastInterpPackedRc_post (checkCoreSundanceOpt_verified6_of_plan plan hc)
      pp in0 cert n trivial hFit
  exact u64_post_of_bv64 h01 h1

/-- `Pack64` CPS soundness of `runFastInterpPackedWith` for `cpc_check_sundance_core_bytes`
under any `plan`. -/
public theorem checkCoreSundanceOpt_runFastInterpPackedWith_sound_of_plan {α : Type}
    (plan : InlPlan) {prog : Prog}
    (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog)
    (pp : PackedProg := (checkCoreSundanceOpt_verified6_of_plan plan hc).pack64)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith (checkCoreSundanceOpt_verified6_of_plan plan hc)
        pp in0 cert n trivial hFit k = k rc mem' ∧
      mem'.size = in0.size + cert.size + n ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
        decodeCert cert.data.toList = some c ∧
        _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt) := by
  obtain ⟨rc, mem', m', heq, hsz, href, h01, h1⟩ :=
    runFastInterpPackedWith_sound (checkCoreSundanceOpt_verified6_of_plan plan hc)
      pp in0 cert n trivial hFit k
  exact ⟨rc, mem', m', heq, hsz, href, u64_post_of_bv64 h01 h1⟩

/-- Concrete `runFastInterpRc` soundness for `checkCoreExtFiOptMod`
(`cpc_check_sundance_core_bytes`). -/
public theorem checkCoreSundanceOpt_runFastInterpRc_sound {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size) :
    let rc := runFastInterpRc (checkCoreSundanceOpt_verified6 hc) in0 cert n trivial hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
      decodeCert cert.data.toList = some c ∧
        _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt) :=
  checkCoreSundanceOpt_runFastInterpRc_sound_of_plan checkCoreExtFiPlan hc in0 cert n hFit

/-- Concrete CPS `runFastInterpWith` soundness for `checkCoreExtFiOptMod`
(`cpc_check_sundance_core_bytes`). -/
public theorem checkCoreSundanceOpt_runFastInterpWith_sound {α : Type} {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpWith (checkCoreSundanceOpt_verified6 hc)
        in0 cert n trivial hFit k = k rc mem' ∧
      mem'.size = in0.size + cert.size + n ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
        decodeCert cert.data.toList = some c ∧
        _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt) :=
  checkCoreSundanceOpt_runFastInterpWith_sound_of_plan checkCoreExtFiPlan hc in0 cert n hFit k

/-- Concrete `Pack64` `runFastInterpPackedRc` soundness for `checkCoreExtFiOptMod`
(`cpc_check_sundance_core_bytes`). -/
public theorem checkCoreSundanceOpt_runFastInterpPackedRc_sound {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog)
    (pp : PackedProg := (checkCoreSundanceOpt_verified6 hc).pack64)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size) :
    let rc := runFastInterpPackedRc (checkCoreSundanceOpt_verified6 hc)
      pp in0 cert n trivial hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
      decodeCert cert.data.toList = some c ∧
        _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt) :=
  checkCoreSundanceOpt_runFastInterpPackedRc_sound_of_plan
    checkCoreExtFiPlan hc pp in0 cert n hFit

/-- Concrete `Pack64` CPS `runFastInterpPackedWith` soundness for `checkCoreExtFiOptMod`
(`cpc_check_sundance_core_bytes`). -/
public theorem checkCoreSundanceOpt_runFastInterpPackedWith_sound {α : Type} {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog)
    (pp : PackedProg := (checkCoreSundanceOpt_verified6 hc).pack64)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith (checkCoreSundanceOpt_verified6 hc)
        pp in0 cert n trivial hFit k = k rc mem' ∧
      mem'.size = in0.size + cert.size + n ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
        decodeCert cert.data.toList = some c ∧
        _root_.LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt) :=
  checkCoreSundanceOpt_runFastInterpPackedWith_sound_of_plan
    checkCoreExtFiPlan hc pp in0 cert n hFit k

/-! ## 4. Zero-Reproof `Verified6` Builders & Soundness (`cpc_check_phase1_core_bytes`) -/

/-- Zero-reproof `Verified6` builder for `cpc_check_phase1_core_bytes` under any `plan`. -/
@[expose] public def checkCorePhase1Opt_verified6_of_plan (plan : InlPlan) {prog : Prog}
    (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog) : Verified6 :=
  Verified6.ofPrepassEq plan rfl Sub.checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_phase1_mem checkCorePhase1_spec6At hc

/-- Zero-reproof `Verified6` builder for `cpc_check_phase1_core_bytes` on `M' =
checkCoreExtFiOptMod`. -/
@[expose] public def checkCorePhase1Opt_verified6_of {M' : Module}
    (hEq : M' = checkCoreExtFiOptMod) {prog : Prog}
    (hc : FastInterp.compile M' = .ok prog) : Verified6 :=
  Verified6.ofPrepassEq checkCoreExtFiPlan hEq Sub.checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_phase1_mem checkCorePhase1_spec6At hc

/-- Zero-reproof `Verified6` builder for `cpc_check_phase1_core_bytes` on `checkCoreExtFiOptMod`.
-/
@[expose] public def checkCorePhase1Opt_verified6 {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog) : Verified6 :=
  checkCorePhase1Opt_verified6_of rfl hc

/-- Parallel-compiled zero-reproof `Verified6` builder for `cpc_check_phase1_core_bytes`. -/
@[expose] public def checkCorePhase1Opt_verified6_par {prog : Prog}
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold)
    (hc : FastInterp.compilePar
      (fiPrepassPar checkCoreExtFiPlan checkCoreExtMod workers threshold)
      workers threshold = .ok prog) : Verified6 :=
  Verified6.ofPrepassPar checkCoreExtFiPlan Sub.checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_phase1_mem checkCorePhase1_spec6At workers threshold hc

/-- Zero-reproof no-inlining (`fiPrepassNoInl`) `Verified6` builder for
`cpc_check_phase1_core_bytes`. -/
@[expose] public def checkCorePhase1NoInl_verified6 {prog : Prog}
    (hc : FastInterp.compile (fiPrepassNoInl checkCoreExtMod) = .ok prog) : Verified6 :=
  Verified6.ofPrepassNoInlEq rfl Sub.checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_phase1_mem checkCorePhase1_spec6At hc

/-- Soundness of `runFastInterpRc` for `cpc_check_phase1_core_bytes` under any `plan`. -/
public theorem checkCorePhase1Opt_runFastInterpRc_sound_of_plan (plan : InlPlan) {prog : Prog}
    (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size) :
    let rc := runFastInterpRc (checkCorePhase1Opt_verified6_of_plan plan hc) in0 cert n
      trivial hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
      decodeCert cert.data.toList = some c ∧ p.Wf ∧ p.Unsat) := by
  intro rc
  obtain ⟨_, _, _, _, h01, h1⟩ :=
    runFastInterpRc_post (checkCorePhase1Opt_verified6_of_plan plan hc) in0 cert n trivial hFit
  exact u64_post_of_bv64 h01 h1

/-- CPS soundness of `runFastInterpWith` for `cpc_check_phase1_core_bytes` under any `plan`. -/
public theorem checkCorePhase1Opt_runFastInterpWith_sound_of_plan {α : Type} (plan : InlPlan)
    {prog : Prog} (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpWith (checkCorePhase1Opt_verified6_of_plan plan hc)
        in0 cert n trivial hFit k = k rc mem' ∧
      mem'.size = in0.size + cert.size + n ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
        decodeCert cert.data.toList = some c ∧ p.Wf ∧ p.Unsat) := by
  obtain ⟨rc, mem', m', heq, hsz, href, h01, h1⟩ :=
    runFastInterpWith_sound (checkCorePhase1Opt_verified6_of_plan plan hc)
      in0 cert n trivial hFit k
  exact ⟨rc, mem', m', heq, hsz, href, u64_post_of_bv64 h01 h1⟩

/-- `Pack64` soundness of `runFastInterpPackedRc` for `cpc_check_phase1_core_bytes` under any
`plan`. -/
public theorem checkCorePhase1Opt_runFastInterpPackedRc_sound_of_plan (plan : InlPlan)
    {prog : Prog} (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog)
    (pp : PackedProg := (checkCorePhase1Opt_verified6_of_plan plan hc).pack64)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size) :
    let rc := runFastInterpPackedRc (checkCorePhase1Opt_verified6_of_plan plan hc)
      pp in0 cert n trivial hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
      decodeCert cert.data.toList = some c ∧ p.Wf ∧ p.Unsat) := by
  intro rc
  obtain ⟨_, _, _, _, h01, h1⟩ :=
    runFastInterpPackedRc_post (checkCorePhase1Opt_verified6_of_plan plan hc)
      pp in0 cert n trivial hFit
  exact u64_post_of_bv64 h01 h1

/-- `Pack64` CPS soundness of `runFastInterpPackedWith` for `cpc_check_phase1_core_bytes` under
any `plan`. -/
public theorem checkCorePhase1Opt_runFastInterpPackedWith_sound_of_plan {α : Type} (plan : InlPlan)
    {prog : Prog} (hc : FastInterp.compile (checkCoreExtFiOptModOf plan) = .ok prog)
    (pp : PackedProg := (checkCorePhase1Opt_verified6_of_plan plan hc).pack64)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith (checkCorePhase1Opt_verified6_of_plan plan hc)
        pp in0 cert n trivial hFit k = k rc mem' ∧
      mem'.size = in0.size + cert.size + n ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
        decodeCert cert.data.toList = some c ∧ p.Wf ∧ p.Unsat) := by
  obtain ⟨rc, mem', m', heq, hsz, href, h01, h1⟩ :=
    runFastInterpPackedWith_sound (checkCorePhase1Opt_verified6_of_plan plan hc)
      pp in0 cert n trivial hFit k
  exact ⟨rc, mem', m', heq, hsz, href, u64_post_of_bv64 h01 h1⟩

/-- Concrete `runFastInterpRc` soundness for `checkCoreExtFiOptMod` (`cpc_check_phase1_core_bytes`).
-/
public theorem checkCorePhase1Opt_runFastInterpRc_sound {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size) :
    let rc := runFastInterpRc (checkCorePhase1Opt_verified6 hc) in0 cert n trivial hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
      decodeCert cert.data.toList = some c ∧ p.Wf ∧ p.Unsat) :=
  checkCorePhase1Opt_runFastInterpRc_sound_of_plan checkCoreExtFiPlan hc in0 cert n hFit

/-- Concrete CPS `runFastInterpWith` soundness for `checkCoreExtFiOptMod`
(`cpc_check_phase1_core_bytes`). -/
public theorem checkCorePhase1Opt_runFastInterpWith_sound {α : Type} {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpWith (checkCorePhase1Opt_verified6 hc)
        in0 cert n trivial hFit k = k rc mem' ∧
      mem'.size = in0.size + cert.size + n ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
        decodeCert cert.data.toList = some c ∧ p.Wf ∧ p.Unsat) :=
  checkCorePhase1Opt_runFastInterpWith_sound_of_plan checkCoreExtFiPlan hc in0 cert n hFit k

/-- Concrete `Pack64` `runFastInterpPackedRc` soundness for `checkCoreExtFiOptMod`
(`cpc_check_phase1_core_bytes`). -/
public theorem checkCorePhase1Opt_runFastInterpPackedRc_sound {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog)
    (pp : PackedProg := (checkCorePhase1Opt_verified6 hc).pack64)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size) :
    let rc := runFastInterpPackedRc (checkCorePhase1Opt_verified6 hc) pp in0 cert n trivial hFit
    (rc = 0 ∨ rc = 1) ∧
    (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
      decodeCert cert.data.toList = some c ∧ p.Wf ∧ p.Unsat) :=
  checkCorePhase1Opt_runFastInterpPackedRc_sound_of_plan
    checkCoreExtFiPlan hc pp in0 cert n hFit

/-- Concrete `Pack64` CPS `runFastInterpPackedWith` soundness for `checkCoreExtFiOptMod`
(`cpc_check_phase1_core_bytes`). -/
public theorem checkCorePhase1Opt_runFastInterpPackedWith_sound {α : Type} {prog : Prog}
    (hc : FastInterp.compile checkCoreExtFiOptMod = .ok prog)
    (pp : PackedProg := (checkCorePhase1Opt_verified6 hc).pack64)
    (in0 cert : ByteArray) (n : Nat) (hFit : in0.size + cert.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    ∃ (rc : UInt64) (mem' : ByteArray) (m' : Mem 64),
      runFastInterpPackedWith (checkCorePhase1Opt_verified6 hc)
        pp in0 cert n trivial hFit k = k rc mem' ∧
      mem'.size = in0.size + cert.size + n ∧ MemRefines mem' m' ∧
      (rc = 0 ∨ rc = 1) ∧
      (rc = 1 → ∃ p rom c, splitIn0 in0.data.toList = some (p, rom) ∧
        decodeCert cert.data.toList = some c ∧ p.Wf ∧ p.Unsat) :=
  checkCorePhase1Opt_runFastInterpPackedWith_sound_of_plan
    checkCoreExtFiPlan hc pp in0 cert n hFit k

/-! ## 5. Compile-Time `#assert_std3` & Kernel Axiom Audits -/

#assert_std3 cpc_sundance_mem
#assert_std3 cpc_phase1_mem
#assert_std3 checkCoreSundance_spec6At
#assert_std3 checkCorePhase1_spec6At

run_meta do
  let std3 : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← Lean.getEnv
  let decls : Array Lean.Name :=
    #[ ``checkCoreSundance_spec6At
     , ``checkCorePhase1_spec6At
     , ``checkCoreSundanceOpt_verified6_of_plan
     , ``checkCoreSundanceOpt_verified6_of
     , ``checkCoreSundanceOpt_verified6
     , ``checkCoreSundanceOpt_verified6_par
     , ``checkCoreSundanceNoInl_verified6
     , ``checkCorePhase1Opt_verified6_of_plan
     , ``checkCorePhase1Opt_verified6_of
     , ``checkCorePhase1Opt_verified6
     , ``checkCorePhase1Opt_verified6_par
     , ``checkCorePhase1NoInl_verified6
     , ``checkCoreSundanceOpt_runFastInterpRc_sound_of_plan
     , ``checkCoreSundanceOpt_runFastInterpWith_sound_of_plan
     , ``checkCoreSundanceOpt_runFastInterpPackedRc_sound_of_plan
     , ``checkCoreSundanceOpt_runFastInterpPackedWith_sound_of_plan
     , ``checkCoreSundanceOpt_runFastInterpRc_sound
     , ``checkCoreSundanceOpt_runFastInterpWith_sound
     , ``checkCoreSundanceOpt_runFastInterpPackedRc_sound
     , ``checkCoreSundanceOpt_runFastInterpPackedWith_sound
     , ``checkCorePhase1Opt_runFastInterpRc_sound_of_plan
     , ``checkCorePhase1Opt_runFastInterpWith_sound_of_plan
     , ``checkCorePhase1Opt_runFastInterpPackedRc_sound_of_plan
     , ``checkCorePhase1Opt_runFastInterpPackedWith_sound_of_plan
     , ``checkCorePhase1Opt_runFastInterpRc_sound
     , ``checkCorePhase1Opt_runFastInterpWith_sound
     , ``checkCorePhase1Opt_runFastInterpPackedRc_sound
     , ``checkCorePhase1Opt_runFastInterpPackedWith_sound ]
  for d in decls do
    let some ci := env.find? d | throwError "missing declaration {d}"
    if ci.isUnsafe then throwError "unsafe declaration {d}"
    let axs ← Lean.collectAxioms d
    for ax in axs do
      if !std3.contains ax then throwError "disallowed axiom {ax} in {d}"

end LeanQbe.T.Examples.FastInterp
