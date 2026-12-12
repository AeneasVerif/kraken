/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Src.DriverModelEval
public import LeanQbe.T.Examples.Sundance.Src.DriverRouter
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Sundance.Src.Cnf
public import LeanQbe.T.Examples.Sundance.Src.KissatBridge
public import LeanQbe.T.Examples.Sundance.Src.CdclT
public import LeanQbe.T.Examples.Sundance.Src.BvTheoryElim
public import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
public import LeanQbe.T.Examples.Sundance.Src.NopCombine
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.Sundance.Src.DriverModelEval
meta import LeanQbe.T.Examples.Sundance.Src.DriverRouter
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Examples.Bitblast.Src.Split
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
meta import LeanQbe.T.Examples.Sundance.Src.Cnf
meta import LeanQbe.T.Examples.Sundance.Src.KissatBridge
meta import LeanQbe.T.Examples.Sundance.Src.CdclT
meta import LeanQbe.T.Examples.Sundance.Src.BvTheoryElim
meta import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
meta import LeanQbe.T.Examples.Sundance.Src.NopCombine

/-!
# Unified Self-Certifying Sundance SMT-LIB2 / `CPC1` Driver (`Sundance/Src/Driver.lean`)

Assembles the closed, acyclic, `0`-extern, `0`-exit unified Sundance solver + verified proof
checker module `sundanceSolverMod` (`<= std3`), exposing:
- `sundance_solve_smt2_bytes(in_ptr, in_len, out_ptr, out_cap, work_ptr, work_cap)`
- `sundance_solve_and_check(in_ptr, in_len_and_query, out_ptr, out_cap_and_fuel, work_ptr,
   work_cap)`
- `sundance_certify_scpr_bytes(scpr_ptr, scpr_len, out_ptr, out_cap, work_ptr, work_cap)`
- `sundance_validate_model_bytes(prob_ptr, prob_len, mdl_ptr, mdl_len, work_ptr, work_cap)`

Architecture:
1. Parses SMT-LIB2 (including incremental `push`/`pop`/`reset`/`reset-assertions`/multi-`check-sat`
   queries and `:pattern` annotations) or binary `CPC1` `PROB` via `sundance_frontend_query_bytes`.
2. Routes fail-closed by `theory_mask` and `unsup_flags`:
   - `ARRAY` / non-linear / `SEQ`/`STR` / `LAMBDA` -> fail-closed `UNKNOWN (0)`
   - `Prop` (`theory_mask == 0`) -> `KissatBridge` (`Tseitin + Kissat + LRAT -> subLrat` / `SATM`)
   - `QF_BV` (`sundance_bv_can_route_prob != 0`) -> `KissatBridge` (`BvPoly` `subBvp` / `BVMD`)
   - `QF_UF` / `QF_DT` / `Quant` -> `CdclT` (`Egraph + DtQuant + Ematch -> subLrat` / `UFMD`/`DTMD`)
   - `QF_LRA` / `QF_RDL` / `QF_IDL` / `QF_LIA` / `QF_LIRA` -> `LiraSmt2` (`subLfk`/`subLia ->
     subLrat` / `LRMD`)
3. **Fail-Closed Verified `UNSAT` Gate**: invokes verified `cpc_check_sundance_core_bytes == 1` on
   every candidate `(prob, cert)` pair before emitting `UNSAT (20)`; degrades to `UNKNOWN (0)` with
   `SUND_FLAG_CERT_FAILCLOSE` if verification fails!
4. **Fail-Closed `SAT` Model Validator**: evaluates every `PROB` assertion bottom-up against the
   emitted `SATM` / `BVMD` / `LRMD` / `UFMD` / `DTMD` model before emitting `SAT (10)`; degrades
   to `UNKNOWN (0)` with `SUND_FLAG_MODEL_FAILCLOSE` if any assertion is not satisfied!
5. Emits the uniform 64-byte `"SUND"` (`0x444E5553`) output bundle header.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.Driver

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Src LeanQbe.T.Std.BigNum.Src
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers.CC LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.BvPoly LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.GrindCheckers.Cutsat LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Sundance.Src LeanQbe.T.Examples.Sundance.Src.BvLower
open LeanQbe.T.Examples.Sundance.Src.BvPolyEmit LeanQbe.T.Examples.Sundance.Src.KissatBridge
open LeanQbe.T.Examples.Sundance.Src.LiraTableau LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb LeanQbe.T.Examples.Sundance.Src.FarkasEmit
open LeanQbe.T.Examples.Sundance.Src.LiraSmt2 LeanQbe.T.Examples.Sundance.Src.NopCombine

@[expose] public section

/-! ## 7. Unified Closed Acyclic Module (`sundanceSolverMod`) Assembly -/

/-- Functions elaborated in `Sundance.Src.Driver`. -/
def sundanceDriverFns : List Fn :=
  drv_prob_loader_fns ++ drv_ufdt_loader_fns ++ drv_bv_ops_fns ++ drv_bv_preds_fns ++
  drv_arith_eval_fns ++ drv_arr_eval_fns ++ drv_dag_eval_fns ++ drv_router_gate_fns

/-- Deduplicated callee-first topological function list uniting `C0Alloc` (`27`), unified verified
`CheckCoreExt` (`checkCoreExtMod` `398` fns, supplying `liaBnPrims` `10`, all 10 verified
sub-checkers including `bbCoreFns` `63`, `Rules`/`RulesArray`/`SubArt`, and
`cpc_check_sundance_core_bytes`), `Std.BigNum` (`biCore` + `brCore` `30`),
`Sundance.Src` frontend (`Header` + `Arena` + `Parser` + `Cnf`), `Kissat` (`418`) +
`bv_solve_bytes` (`1`) + `BvLower` + `BvPolyEmit` + `KissatBridge`, `CdclT` + `BvTheoryElim`,
`LiraSmt2` + `NopCombine`, and `sundanceDriverFns`. -/
def sundanceSolverFns : List Fn :=
  Slab.c0AllocMod.fns ++ checkCoreExtMod.fns ++ BigInt.biCore_fns ++
  BigRat.brCore_fns ++ Header.sd_header_fns ++ Arena.sd_arena_fns ++ Parser.sd_parser_fns ++
  Cnf.sd_cnf_fns ++ kissatFns ++ [bvSolveBytesFn] ++ bvLowerFns ++ bvPolyEmitFns ++
  kissatBridgeFns ++ kissat_prop_driver_fns ++ cdclTFullFns ++ bvTheoryElimFns ++
  liraTableauFns ++ lraSimplexFns ++ liraBbFns ++ farkasEmitFns ++ liraSmt2Fns ++
  nopCombineFns ++ sundanceDriverFns

/-- Closed, acyclic, `0`-extern, `0`-exit unified self-certifying Sundance SMT-LIB2 / `CPC1`
solver + verified proof checker module. -/
def sundanceSolverMod : LeanQbe.T.Module :=
  { fns := sundanceSolverFns, externs := [], exits := [] }

end -- @[expose] public section

#guard sundanceDriverFns.all (fun f => f.as.length <= 6)
#guard sundanceSolverMod.checkAcyclic == true
#guard sundanceSolverMod.externs.isEmpty
#guard sundanceSolverMod.exits.isEmpty
#guard sundanceSolverMod.checkNamesNodup == true

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

private theorem wn : ∀ f ∈ ([] : List Fn), f.Wf := fun _ h => absurd h List.not_mem_nil

private theorem wc {g : Fn} {gs : List Fn} (hg : g.Wf) (hgs : ∀ f ∈ gs, f.Wf) :
    ∀ f ∈ g :: gs, f.Wf :=
  fun _ hf => (List.mem_cons.mp hf).elim (fun h => h ▸ hg) (hgs _)

private theorem lratBytesFns_wf_local : ∀ f ∈ lratBytesFns, f.Wf :=
  wc (c0_wf_of_reify (f := lbParseDimacsHeader) rfl) <|
  wc (c0_wf_of_reify (f := lbParseDimacsBody) rfl) <|
  wc (c0_wf_of_reify (f := lbReadAddLits) rfl) <|
  wc (c0_wf_of_reify (f := lbRatExhaustive) rfl) <|
  wc (c0_wf_of_reify (f := lbRatCheck) rfl) <|
  wc (c0_wf_of_reify (f := lbRupCheck) rfl) <|
  wc (c0_wf_of_reify (f := lbCheckPrf) rfl) <|
  wc (c0_wf_of_reify (f := lratCheckBytes) rfl) wn

private theorem ccFns_wf_local : ∀ f ∈ cc_fns, f.Wf :=
  wc cc_init_arrays_wf <| wc cc_push_use_wf <| wc cc_build_uses_wf <| wc cc_find_wf <|
  wc cc_merge_wf <| wc cc_sig_unlink_wf <| wc cc_sig_probe_wf <| wc cc_drain_wl_wf <|
  wc cc_check_nodes_wf <| wc cc_check_pairs_wf <| wc cc_run_closure_wf <|
  wc cc_check_queries_wf <| wc cc_solve_words_wf <| wc cc_solve_bytes_wf wn

private theorem lfkCoreFns_wf_local : ∀ f ∈ lfkCore_fns, f.Wf :=
  wc lfk_add128_pair_wf <| wc lfk_accum_hyp_i128_wf <| wc lfk_check_eq_i128_wf <|
  wc lfk_accum_i128_wf <| wc lfk_bn_add_acc_wf <| wc lfk_accum_hyp_bn_wf <|
  wc lfk_check_eq_bn_wf <| wc lfk_accum_bn_wf <| wc lfk_check_words_wf <|
  wc lfk_check_bytes_wf wn

private theorem ordFns_wf_local : ∀ f ∈ ordC0_fns, f.Wf :=
  wc order_zero_wf <| wc order_relax_pass_wf <| wc order_check_words_wf <|
  wc order_check_unsat_bytes_wf wn

private theorem bvpolyFns_wf_local : ∀ f ∈ bvpoly_fns, f.Wf :=
  wc bvpoly_copy_range_wf <| wc bvpoly_monom_le_wf <| wc bvpoly_merge_run_wf <|
  wc bvpoly_merge_pass_wf <| wc bvpoly_sort_wf <| wc bvpoly_check_zero_wf <|
  wc bvpoly_poly_end_wf <| wc bvpoly_mul_row_wf <| wc bvpoly_mul_acc_wf <|
  wc bvpoly_width_mask_wf <| wc bvpoly_mode_ok_wf <| wc bvpoly_init_acc_wf <|
  wc bvpoly_acc_pairs_wf <| wc bvpoly_acc_hyps_wf <| wc bvpoly_check_words_wf <|
  wc bvpoly_check_bytes_wf wn

private theorem acFns_wf_local : ∀ f ∈ ac_fns, f.Wf :=
  wc ac_copy_u32_wf <| wc ac_flatten_rpn_wf <| wc ac_erase0_wf <| wc ac_merge_run_wf <|
  wc ac_merge_pass_wf <| wc ac_sort_u32_wf <| wc ac_erase_dup_wf <| wc ac_norm_seq_wf <|
  wc ac_seq_eq_wf <| wc ac_scan_hyps_wf <| wc ac_build_framed_wf <| wc ac_check_mode0_wf <|
  wc ac_step_mode1_wf <| wc ac_check_mode1_wf <| wc ac_check_bytes_wf wn

private theorem crpMonFns_wf_local : ∀ f ∈ crpMon_fns, f.Wf :=
  wc crp_min_wf <| wc crp_mon_cmp_wf <| wc crp_mon_mul_wf <| wc crp_merge_pass_wf <|
  wc crp_sort_ix_wf wn

private theorem crpBv64CoreFns_wf_local : ∀ f ∈ crpBv64Core_fns, f.Wf :=
  wc crp_bv64_copy_terms_wf <| wc crp_bv64_scan_group_wf <| wc crp_bv64_combine_wf <|
  wc crp_bv64_op_neg_wf <| wc crp_bv64_op_addsub_wf <| wc crp_bv64_mul_row_wf <|
  wc crp_bv64_mul_slices_wf <| wc crp_bv64_pow_step_wf <| wc crp_bv64_op_pow_wf <|
  wc crp_bv64_eval_step_wf <| wc crp_bv64_eval_rpn_wf <| wc crp_bv64_load_hyps_wf <|
  wc crp_bv64_eval_diff_wf <| wc crp_bv64_check_cert_eq_wf <|
  wc crp_bv64_check_cert_unsat_wf <| wc crp_bv64_check_words_wf <| wc crp_bv64_check_wf wn

private theorem crpIntCoreFns_wf_local : ∀ f ∈ crpIntCore_fns, f.Wf :=
  wc crp_bn_pack_wf <| wc crp_bn_unpack_wf <| wc crp_int_neg_wf <| wc crp_int_add_wf <|
  wc crp_int_mul_wf <| wc crp_int_copy_terms_wf <| wc crp_int_scan_group_wf <|
  wc crp_int_combine_wf <| wc crp_int_op_neg_wf <| wc crp_int_op_addsub_wf <|
  wc crp_int_mul_row_wf <| wc crp_int_mul_slices_wf <| wc crp_int_pow_step_wf <|
  wc crp_int_op_pow_wf <| wc crp_int_eval_step_wf <| wc crp_int_eval_rpn_wf <|
  wc crp_int_load_hyps_wf <| wc crp_int_eval_diff_wf <| wc crp_int_check_cert_eq_wf <|
  wc crp_int_check_cert_unsat_wf <| wc crp_int_check_words_wf <| wc crp_int_check_wf wn

private theorem bigNumMod_wf_local : ∀ f ∈ BigRat.bigNumMod.fns, f.Wf := fun f hf =>
  sundanceLiraCoreMod_wf f
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hf)))))

private theorem sharedSubCheckerFns_wf_local : ∀ f ∈ sharedSubCheckerFns, f.Wf :=
  let h : ∀ f ∈ liaBnPrims, f.Wf :=
    fun f hf => liaModule_wf f (List.mem_append_left _ (List.mem_append_left _ hf))
  let h := append_wf h lratBytesFns_wf_local; let h := append_wf h ccFns_wf_local
  let h := append_wf h lfkCoreFns_wf_local; let h := append_wf h ordFns_wf_local
  let h := append_wf h bvpolyFns_wf_local; let h := append_wf h acFns_wf_local
  let h := append_wf h liaFast_fns_wf; let h := append_wf h liaBn_fns_wf
  let h := append_wf h crpMonFns_wf_local; let h := append_wf h crpBv64CoreFns_wf_local
  let h := append_wf h crpIntCoreFns_wf_local; append_wf h bbCoreModule_wf

private theorem checkCoreExtMod_wf_local : ∀ f ∈ checkCoreExtMod.fns, f.Wf :=
  let rWf := LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay.fns_wf
  let h := append_wf sharedSubCheckerFns_wf_local cpcValidateExtMod_wf
  let h := append_wf h cpcRulesFns_wf; let h := append_wf h cpcSubCcLfkFns_wf
  let h := append_wf h cpcRulesArrayFns_wf; let h := append_wf h cpcSubBvpLratFns_wf
  let h := append_wf h cpcSubArtFns_wf; let h := append_wf h (wc (rWf _ List.mem_cons_self) wn)
  let h := append_wf h cpcSubAcCrpLiaFns_wf
  let h := append_wf h (wc (rWf _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (wc (rWf _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) wn))
  append_wf h cpcCoreEntryFns_wf

private theorem bvSolveBytesFn_wf_local : ∀ f ∈ [bvSolveBytesFn], f.Wf :=
  wc (bitblastModule_wf bvSolveBytesFn (by
    rw [bitblastModule_fns, bitblastFns_split]
    exact List.mem_append_right _ List.mem_cons_self)) wn

/-- Every function elaborated in `Sundance.Src.Driver` is PHOAS well-formed (`Func.Wf`, `<= std3`).
-/
theorem sundanceDriverFns_wf : ∀ f ∈ sundanceDriverFns, f.Wf :=
  let h := append_wf drv_prob_loader_fns_wf drv_ufdt_loader_fns_wf
  let h := append_wf h drv_bv_ops_fns_wf; let h := append_wf h drv_bv_preds_fns_wf
  let h := append_wf h drv_arith_eval_fns_wf; let h := append_wf h drv_arr_eval_fns_wf
  let h := append_wf h drv_dag_eval_fns_wf; append_wf h drv_router_gate_fns_wf

/-- Every function in the unified `sundanceSolverMod` is PHOAS well-formed (`Func.Wf`, `<= std3`).
-/
theorem sundanceSolverMod_wf : ∀ f ∈ sundanceSolverMod.fns, f.Wf :=
  let hBi : ∀ f ∈ BigInt.biCore_fns, f.Wf :=
    fun f hf => bigNumMod_wf_local f (List.mem_append_left _ (List.mem_append_right _ hf))
  let hBr : ∀ f ∈ BigRat.brCore_fns, f.Wf :=
    fun f hf => bigNumMod_wf_local f (List.mem_append_right _ hf)
  let h := append_wf Slab.c0AllocMod_wf checkCoreExtMod_wf_local
  let h := append_wf h hBi; let h := append_wf h hBr
  let h := append_wf h Header.sd_header_fns_wf; let h := append_wf h Arena.sd_arena_fns_wf
  let h := append_wf h Parser.sd_parser_fns_wf; let h := append_wf h Cnf.sd_cnf_fns_wf
  let h := append_wf h kissatModule_wf; let h := append_wf h bvSolveBytesFn_wf_local
  let h := append_wf h bvLowerModule_wf; let h := append_wf h bvPolyEmitModule_wf
  let h := append_wf h kissatBridgeModule_wf; let h := append_wf h kissat_prop_driver_fns_wf
  let h := append_wf h cdclTFull_fns_wf; let h := append_wf h bvTheoryElimFns_wf
  let h := append_wf h liraTableauFns_wf; let h := append_wf h lraSimplexFns_wf
  let h := append_wf h liraBbFns_wf; let h := append_wf h farkasEmitFns_wf
  let h := append_wf h liraSmt2Fns_wf; let h := append_wf h nopCombineFns_wf
  append_wf h sundanceDriverFns_wf

theorem sundanceSolverMod_externs : sundanceSolverMod.externs = [] := rfl

theorem sundanceSolverMod_noExit : sundanceSolverMod.exits = [] := rfl

end -- public section

end LeanQbe.T.Examples.Sundance.Src.Driver
