/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# Shared CPC/Sundance Pass-2 Replay Spine (`Cpc.CheckCore.Src.Replay`)

Pure zero-exit, acyclic Extended C0 (`<= 6` arguments per function) implementation of the shared
Pass-2 certificate replay spine (delivering `CPC PR 1.2` and unifying `Cpc` / `Sundance` replay):

1. `cpc_is_false_node(in0_ptr, cert_ptr, tid) -> {0, 1}`: checks canonical `boolFalse`
   (`.inline0`, `a0 == 0`, `a1 == 0`) across `PROB.NODE ‖ CERT.NODEX`.
2. `cpc_replay_one_step(work_ptr, step_base, pos, step_idx, mode_flags) -> next_pos`:
   dispatches `ASSUME`/`LEMMA`/`PUSH`/`POP` control steps directly via `cpc_validate_one_step`
   and delegates non-control steps to the pluggable `extern cpc_dispatch_rule` hook (fail-closed,
   never bypassing scope-depth or `boolFalse` termination checks).
3. `cpc_replay_loop(work_ptr, mode_flags) -> {0, 1}`: replays all `n_steps > 0` steps, enforces
   `cur_depth == 0` at exit, and verifies that the final live fact is a `boolFalse` node.
4. Closed control-only module `cpcReplayControlMod` (`47` fns, `0` externs, `0` exits) pairing
   `cpc_validate_fns` + fail-closed `cpc_dispatch_rule` + `cpc_replay_fns` +
   `cpc_check_control_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate

public section

namespace DispatchFail

run_cmd elabProjectC0 (postlude := true) `cpc_replay_dispatch_fail "
#include \"cpc_internal.h\"

u64 cpc_dispatch_rule(u64 work_ptr, u64 step_base, u64 pos, u32 step_idx, u64 mode_flags) {
  (void)work_ptr;
  (void)step_base;
  (void)pos;
  (void)step_idx;
  (void)mode_flags;
  return 0ULL;
}
"

end DispatchFail

run_cmd elabProjectC0 (postlude := true) `cpc_replay "
#include \"cpc_internal.h\"

extern u64 cpc_node_addr(u64 in0_ptr, u64 cert_ptr, u32 nid);
extern u64 cpc_validate_one_step(u64 work_ptr, u64 step_base, u64 pos, u32 step_idx);
extern u64 cpc_dispatch_rule(u64 work_ptr, u64 step_base, u64 pos, u32 step_idx,
                             u64 mode_flags);

u64 cpc_is_false_node(u64 in0_ptr, u64 cert_ptr, u32 tid) {
  const CpcNodeRec *nr = (const CpcNodeRec *)cpc_node_addr(in0_ptr, cert_ptr, tid);
  u32 want_op_ar = CPC_OP_BOOL_FALSE | (CPC_AR_INLINE0 << 16u);
  if (nr->op_ar == want_op_ar && nr->a0 == 0u && nr->a1 == 0u) {
    return 1ULL;
  }
  return 0ULL;
}

u64 cpc_replay_one_step(u64 work_ptr, u64 step_base, u64 pos, u32 step_idx, u64 mode_flags) {
  const CpcStepHdr *sh = (const CpcStepHdr *)(step_base + (pos << 2ULL));
  u32 opc = sh->opc_flags & 0xFFFFu;
  if (opc >= CPC_STEP_ASSUME && opc <= CPC_STEP_POP) {
    return cpc_validate_one_step(work_ptr, step_base, pos, step_idx);
  }
  if (cpc_dispatch_rule(work_ptr, step_base, pos, step_idx, mode_flags) == 0ULL) {
    return 0ULL;
  }
  return cpc_validate_one_step(work_ptr, step_base, pos, step_idx);
}

u64 cpc_replay_loop(u64 work_ptr, u64 mode_flags) {
  CpcState *st = (CpcState *)work_ptr;
  if (st->n_steps == 0u || st->cur_depth != 0u) {
    return 0ULL;
  }
  const CpcCertHdr *ch = (const CpcCertHdr *)st->cert_ptr;
  u64 c_pool_off = CPC_CERT_HDR_BYTES +
    (((u64)ch->n_sorts_x + (u64)ch->n_syms_x + (u64)ch->n_nodes_x) << 4ULL);
  u64 c_lit_off = (c_pool_off + ((u64)ch->n_pool_x << 2ULL) + 7ULL) & ~7ULL;
  u64 step_base = st->cert_ptr + c_lit_off + ((u64)ch->n_lit_x << 3ULL);
  u64 pos = 0ULL;
  u32 step_idx = 0u;
  while (step_idx < st->n_steps) {
    pos = cpc_replay_one_step(work_ptr, step_base, pos, step_idx, mode_flags);
    if (pos == 0ULL) {
      return 0ULL;
    }
    step_idx = step_idx + 1u;
  }
  if (st->cur_depth != 0u) {
    return 0ULL;
  }
  const u32 *fact_arr = (const u32 *)(work_ptr + st->fact_off);
  u32 last_tid = fact_arr[st->n_steps - 1u];
  if (last_tid == CPC_NONE_ID || last_tid >= st->total_nodes) {
    return 0ULL;
  }
  return cpc_is_false_node(st->in0_ptr, st->cert_ptr, last_tid);
}
"

namespace CtrlEntry

run_cmd elabProjectC0 (postlude := true) `cpc_replay_ctrl_entry "
#include \"cpc_internal.h\"

extern u64 cpc_validate_dag(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                            u64 work_ptr, u64 work_len);
extern u64 cpc_replay_loop(u64 work_ptr, u64 mode_flags);

u64 cpc_check_control_bytes(u64 in0_ptr, u64 in0_len, u64 cert_ptr, u64 cert_len,
                            u64 work_ptr, u64 work_len) {
  if (cpc_validate_dag(in0_ptr, in0_len, cert_ptr, cert_len, work_ptr, work_len) == 0ULL) {
    return 0ULL;
  }
  return cpc_replay_loop(work_ptr, CPC_MODE_PHASE1);
}
"

end CtrlEntry

/-- Combined 47-function list for the closed control-only checker (`Validate + Replay`). -/
@[expose] def cpcReplayControlFns : List Fn :=
  cpc_validate_fns ++ DispatchFail.cpc_replay_dispatch_fail_fns ++
  cpc_replay_fns ++ CtrlEntry.cpc_replay_ctrl_entry_fns

/-- Closed acyclic `LeanQbe.T.Module` for `cpc_check_control_bytes` (`0` externs, `0` exits). -/
@[expose] def cpcReplayControlMod : LeanQbe.T.Module :=
  { fns := cpcReplayControlFns, externs := [], exits := [] }

theorem cpcReplayControlMod_fns : cpcReplayControlMod.fns = cpcReplayControlFns := rfl

theorem cpcReplayControlMod_externs : cpcReplayControlMod.externs = [] := rfl

theorem cpcReplayControlMod_exits : cpcReplayControlMod.exits = [] := rfl

theorem cpcReplayControlMod_checkAcyclic : cpcReplayControlMod.checkAcyclic = true := by
  c0_kernel_rfl

theorem cpcReplayControlMod_len : cpcReplayControlMod.fns.length = 47 := rfl

theorem cpcReplayControlMod_wf : ∀ f ∈ cpcReplayControlMod.fns, f.Wf := by
  intro f hf
  simp only [cpcReplayControlMod, cpcReplayControlFns, List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · exact cpcValidateMod_wf f h1
  · exact DispatchFail.fns_wf f h2
  · exact fns_wf f h3
  · exact CtrlEntry.fns_wf f h4

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
