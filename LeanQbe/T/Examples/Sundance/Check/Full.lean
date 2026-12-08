/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.GrindCheckers.CC.Program
public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProgram
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Check.SubCcLfk
public import LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
import LeanQbe.T.Examples.Sundance.Check.Header
import LeanQbe.T.Examples.Sundance.Check.HeaderElab
meta import LeanQbe.T.Examples.Sundance.Check.Header

/-!
# Closed Verified Sundance Proof Checker Module (`Sundance/Check/Full.lean`)

Implements the top-level 6-argument 3-buffer entry point
`sundance_check_bytes(prob_ptr, prob_len, cert_ptr, cert_len, work_ptr, work_len)` and assembles
the closed acyclic `sundanceCheckModule` (`0` externs, `0` exits) by linking the `59` already-
verified LeanQbe sub-checker functions (`LratBytes` 8 + `CC` 14 + `Lfk` 17 + `Order` 4 +
`BvPoly` 16) directly with the new Sundance orchestrator functions (`0` duplicated checker logic!).

CRITICAL MAGIC-BYTE DISAMBIGUATION: `sundance_check_bytes` dispatches strictly by
`StepHeader.opc` (`SC_STEP_SUB_BVP = 0x0085` -> `sc_check_sub_bvp` vs `SC_STEP_SUB_ART = 0x0088`
-> fail-closed in Phase 1; NEVER sniffs `"BVP1"` magic bytes!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check

open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.CC
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.BvPoly

@[expose] public section

sundance_c0! driver "
#include \"sundance_check_internal.h\"

extern u64 sc_align8(u64 n);
extern u64 sc_rd32(u64 buf_ptr, u64 off);
extern u64 sc_prob_section_off(u64 prob_ptr, u64 sec_id);
extern u64 sc_cert_section_off(u64 cert_ptr, u64 sec_id);
extern u64 sc_validate_prob(u64 state_ptr, u64 prob_ptr, u64 prob_len);
extern u64 sc_validate_cert(u64 state_ptr, u64 cert_ptr, u64 cert_len);
extern u64 sc_check_tseitin(u64 state_ptr, u64 step_idx);
extern u64 sc_check_dt_quant(u64 state_ptr, u64 step_idx);
extern u64 sc_check_sub_cc(u64 state_ptr, u64 step_idx);
extern u64 sc_check_sub_lfk(u64 state_ptr, u64 step_idx);
extern u64 sc_check_sub_bvp(u64 state_ptr, u64 step_idx);
extern u64 sc_check_sub_lia_bb(u64 state_ptr, u64 step_idx);
extern u64 sc_check_sub_lrat(u64 state_ptr, u64 step_idx);

u64 sundance_check_bytes(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                         u64 work_ptr, u64 work_len) {
  if (work_len < SC_STATE_BYTES) { return 0ULL; }
  if (sc_validate_prob(work_ptr, prob_ptr, prob_len) == 0ULL) { return 0ULL; }
  if (sc_validate_cert(work_ptr, cert_ptr, cert_len) == 0ULL) { return 0ULL; }
  u64 n_pnodes = sc_rd32(prob_ptr, 16ULL);
  u64 n_asserts = sc_rd32(prob_ptr, 28ULL);
  u64 n_nx = sc_rd32(cert_ptr, 16ULL);
  u64 n_steps = sc_rd32(cert_ptr, 28ULL);
  u64 max_depth = sc_rd32(cert_ptr, 36ULL);
  u64 fact_off = SC_STATE_BYTES;
  u64 scope_off = sc_align8(fact_off + n_steps * 4ULL);
  u64 lit_map_off = sc_align8(scope_off + max_depth * 8ULL);
  u64 sub_work_off = lit_map_off;
  if (sub_work_off > work_len) { return 0ULL; }
  u64 sub_work_len = ((work_len - sub_work_off) >> 3ULL) << 3ULL;
  SundanceCheckState *st = (SundanceCheckState *)work_ptr;
  st->prob_ptr = prob_ptr;
  st->prob_len = prob_len;
  st->cert_ptr = cert_ptr;
  st->cert_len = cert_len;
  st->work_ptr = work_ptr;
  st->work_len = work_len;
  st->n_prob_nodes = n_pnodes;
  st->n_cert_nodes = n_nx;
  st->n_steps = n_steps;
  st->max_depth = max_depth;
  st->fact_off = fact_off;
  st->scope_off = scope_off;
  st->lit_map_off = lit_map_off;
  st->sub_work_off = sub_work_off;
  st->sub_work_len = sub_work_len;
  st->cur_step = 0ULL;
  u32 *facts = (u32 *)(work_ptr + fact_off);
  u64 i = 0ULL;
  while (i < n_steps) {
    facts[i] = 0xFFFFFFFFu;
    i = i + 1ULL;
  }
  u64 sort_off = sc_prob_section_off(prob_ptr, 0ULL);
  u64 node_off = sc_prob_section_off(prob_ptr, 2ULL);
  u64 assert_off = sc_prob_section_off(prob_ptr, 5ULL);
  u64 step_off = sc_cert_section_off(cert_ptr, 5ULL);
  u64 step_pos = 0ULL;
  u64 s = 0ULL;
  while (s < n_steps) {
    st->cur_step = s;
    u64 soff = step_off + step_pos * 4ULL;
    u64 w0 = sc_rd32(cert_ptr, soff);
    u64 opc = w0 & 0xFFFFULL;
    u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
    u64 np = sc_rd32(cert_ptr, soff + 8ULL);
    u64 na = sc_rd32(cert_ptr, soff + 12ULL);
    u64 next_pos = step_pos + 4ULL + np + na;
    if (opc == SC_STEP_SUB_LRAT) {
      return sc_check_sub_lrat(work_ptr, s);
    }
    if (opc == SC_STEP_SUB_ART) {
      return 0ULL;
    }
    u64 ok = 0ULL;
    if (opc == SC_STEP_ASSUME) {
      if (na >= 1ULL) {
        u64 aidx = sc_rd32(cert_ptr, soff + (4ULL + np) * 4ULL);
        if (aidx < n_asserts && sc_rd32(prob_ptr, assert_off + aidx * 4ULL) == concl) {
          ok = 1ULL;
        }
      }
    } else if (opc >= SC_STEP_CNF_AND_POS && opc <= SC_STEP_CNF_ITE_NEG3) {
      ok = sc_check_tseitin(work_ptr, s);
    } else if (opc == SC_STEP_SUB_CC) {
      ok = sc_check_sub_cc(work_ptr, s);
    } else if (opc == SC_STEP_SUB_LFK) {
      ok = sc_check_sub_lfk(work_ptr, s);
    } else if (opc == SC_STEP_SUB_BVP) {
      ok = sc_check_sub_bvp(work_ptr, s);
    } else if (opc == SC_STEP_SUB_LIA) {
      ok = sc_check_sub_lia_bb(work_ptr, s);
    } else if ((opc >= SC_STEP_INSTANTIATE && opc <= SC_STEP_SKOLEM_INTRO) ||
               (opc >= SC_STEP_DT_SPLIT && opc <= SC_STEP_DT_CONS_EQ)) {
      ok = sc_check_dt_quant(work_ptr, s);
    }
    if (ok == 0ULL) { return 0ULL; }
    facts[s] = (u32)concl;
    if (concl < n_pnodes) {
      u64 crec = node_off + concl * 16ULL;
      u64 ca0 = sc_rd32(prob_ptr, crec);
      u64 ca1 = sc_rd32(prob_ptr, crec + 4ULL);
      u64 cw2 = sc_rd32(prob_ptr, crec + 8ULL);
      u64 csid = sc_rd32(prob_ptr, crec + 12ULL);
      if ((cw2 & 0xFFFFULL) == SC_OP_BOOL_FALSE && (cw2 >> 16ULL) == SC_AR_INLINE0 &&
          ca0 == 0ULL && ca1 == 0ULL &&
          sc_rd32(prob_ptr, sort_off + csid * 16ULL + 4ULL) == SC_SORT_BOOL) {
        return 1ULL;
      }
    }
    step_pos = next_pos;
    s = s + 1ULL;
  }
  return 0ULL;
}
"

/-- The `59` already-verified LeanQbe sub-checker functions linked without duplication. -/
def sundanceSubCheckerFns : List Fn :=
  lratBytesFns ++ cc_fns ++ lfkFns ++ ordC0_fns ++ bvpoly_fns

/-- All newly elaborated Sundance checker functions (`Validate + Rules + SubCcLfk + SubBvpLrat +
Driver`). -/
def sundanceCheckNewFns : List Fn :=
  Validate.fns ++ Rules.fns ++ SubCcLfk.fns ++ SubBvpLrat.fns ++ driver_fns

/-- Complete function list of `sundanceCheckModule` (`59` reused verified + Sundance fns). -/
def sundanceCheckFns : List Fn :=
  sundanceSubCheckerFns ++ sundanceCheckNewFns

/-- Closed, acyclic, zero-extern, zero-exit `LeanQbe.T.Module` for `sundance_check_bytes`. -/
def sundanceCheckModule : Module :=
  { fns := sundanceCheckFns, externs := [], exits := [] }

end -- @[expose] public section

public section

theorem sundanceCheckModule_checkAcyclic :
    sundanceCheckModule.checkAcyclic = true := by
  sundance_kernel_rfl

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem sundanceCheckNewFns_wf : ∀ f ∈ sundanceCheckNewFns, f.Wf := by
  have h := append_wf Validate.fns_wf Rules.fns_wf
  have h := append_wf h SubCcLfk.fns_wf
  have h := append_wf h SubBvpLrat.fns_wf
  exact append_wf h fns_wf

end

end LeanQbe.T.Examples.Sundance.Check
