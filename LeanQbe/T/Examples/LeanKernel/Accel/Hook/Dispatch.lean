/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.HookElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned

/-!
# Read-Only Trigger Recognition & Verified `CoreVM.lqb0_exec` Dispatch (`Accel/Hook/Dispatch`)

Implements the strictly read-only upstream kernel hook entrypoint (`0` `lk_inc`, `0` `lk_dec`,
`0` heap mutation on `env` / `expr`, `0` externs, `0` exits, `0` `stackalloc`, `m_rc == 0`
persistent-safe), deduplicated directly onto the verified `CoreVM` 30-opcode interpreter
(`lqb0_validate_mod`, `lqb0_exec`, `lqb0_load_le`):
1. `lk_ro_extract_nat_lit` & `lk_ro_recognize_trigger`:
   - Enforces cache-invariant ground check `(Expr.Data & LK_EXPR_NON_GROUND_MASK) == 0ULL`.
   - Recognizes exact 4-argument `Kernel_0`-reducible `runSafeLqb0 prog inBuf scrLen fuel` trigger
     applications (`LK_TRIG_RUN_SAFE_LQB0`, never `evalFuelFree` which uses opaque `thmInfo`).
2. `lk_hook_prepare_ro`:
   - Checks trigger + `EnvPinned` strictly read-only.
3. `lk_hook_eval_ro`:
   - Calls `lk_hook_prepare_ro`, copies `prog_nat` and `inbuf_nat` via `lk_ro_sized_bytes_copy`,
     validates via `CoreVM.lqb0_validate_mod`, invokes verified `CoreVM.lqb0_exec` directly, and
     writes plain C `LkHookOut` + caller `sc->work_buf[sc->out_off .. sc->out_off + out_len)`
     (NEVER returning a `C0MultiHeap` `lean_object*` to upstream Lean).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned

public section

lk_hook_c0! lkHookDispatchTrigger "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_nat_to_u64(u64 o, u64 *out);
extern u32 lk_ro_name_eq(u64 a, u64 b);
extern u32 lk_ro_expr_is_ground(u64 o);
extern u32 lk_ro_verify_env_pinned(u64 env, LkPinEntry *pins, u64 num_pins, LkHookWorklist *wl);

u32 lk_ro_extract_nat_lit(u64 expr_o, u64 *out_nat) {
  if (lk_ro_is_ptr(expr_o) == 0u) {
    return 0u;
  }
  if (lk_ro_obj_tag(expr_o) != LK_H_EXPR_LIT) {
    return 0u;
  }
  u64 lit = lk_ro_ctor_get(expr_o, 0u);
  if (lk_ro_is_ptr(lit) == 0u || lk_ro_obj_tag(lit) != LK_H_LIT_NAT) {
    return 0u;
  }
  *out_nat = lk_ro_ctor_get(lit, 0u);
  return 1u;
}

/* Strictly read-only, 0-stackalloc trigger recognition for Kernel_0-reducible `runSafeLqb0`. */
u32 lk_ro_recognize_trigger(u64 expr_o, u64 rsl_name, LkHookTrigger *out) {
  if ((u64)out == 0ULL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  out->kind = LK_TRIG_NONE;
  out->prog_nat = 0ULL;
  out->inbuf_nat = 0ULL;
  out->scr_len = 0ULL;
  out->fuel = 0ULL;
  out->_reserved = 0ULL;
  if (lk_ro_is_ptr(expr_o) == 0u || lk_ro_obj_tag(expr_o) != LK_H_EXPR_APP) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if (lk_ro_expr_is_ground(expr_o) == 0u) {
    return LK_HOOK_ERR_NON_GROUND;
  }
  u64 a3 = lk_ro_ctor_get(expr_o, 1u);
  u64 e3 = lk_ro_ctor_get(expr_o, 0u);
  if (lk_ro_is_ptr(e3) == 0u || lk_ro_obj_tag(e3) != LK_H_EXPR_APP) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u64 a2 = lk_ro_ctor_get(e3, 1u);
  u64 e2 = lk_ro_ctor_get(e3, 0u);
  if (lk_ro_is_ptr(e2) == 0u || lk_ro_obj_tag(e2) != LK_H_EXPR_APP) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u64 a1 = lk_ro_ctor_get(e2, 1u);
  u64 e1 = lk_ro_ctor_get(e2, 0u);
  if (lk_ro_is_ptr(e1) == 0u || lk_ro_obj_tag(e1) != LK_H_EXPR_APP) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u64 a0 = lk_ro_ctor_get(e1, 1u);
  u64 head = lk_ro_ctor_get(e1, 0u);
  if (lk_ro_is_ptr(head) == 0u || lk_ro_obj_tag(head) != LK_H_EXPR_CONST) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if (lk_ro_ctor_get(head, 1u) != LK_H_LIST_NIL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u64 hname = lk_ro_ctor_get(head, 0u);
  if (rsl_name == 0ULL || lk_ro_name_eq(hname, rsl_name) == 0u) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if (lk_ro_extract_nat_lit(a0, &out->prog_nat) == 0u ||
      lk_ro_extract_nat_lit(a1, &out->inbuf_nat) == 0u ||
      lk_ro_extract_nat_lit(a2, &out->scr_len) == 0u ||
      lk_ro_extract_nat_lit(a3, &out->fuel) == 0u) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    out->scr_len = 0ULL;
    out->fuel = 0ULL;
    return LK_HOOK_ERR_BAD_NAT;
  }
  u64 scr_nat = out->scr_len;
  out->scr_len = 0ULL;
  if (lk_ro_nat_to_u64(scr_nat, &out->scr_len) == 0u || out->scr_len > LK_LQB0_MAX_ARENA_LEN) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    out->scr_len = 0ULL;
    out->fuel = 0ULL;
    return LK_HOOK_ERR_BAD_NAT;
  }
  u64 fuel_nat = out->fuel;
  out->fuel = 0ULL;
  if (lk_ro_nat_to_u64(fuel_nat, &out->fuel) == 0u) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    out->scr_len = 0ULL;
    out->fuel = 0ULL;
    return LK_HOOK_ERR_BAD_NAT;
  }
  out->kind = LK_TRIG_RUN_SAFE_LQB0;
  return LK_HOOK_ERR_OK;
}

/* Pluggable verified-runner frontend: checks trigger + EnvPinned strictly read-only. */
u32 lk_hook_prepare_ro(
    u64 env, u64 expr_o, LkHookConfig *cfg, LkHookWorklist *wl, LkHookTrigger *trig) {
  if ((u64)cfg == 0ULL || (u64)wl == 0ULL || (u64)trig == 0ULL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u32 rc = lk_ro_recognize_trigger(expr_o, cfg->run_safe_lqb0_name, trig);
  if (rc != LK_HOOK_ERR_OK) {
    return rc;
  }
  if (lk_ro_verify_env_pinned(env, cfg->pins, cfg->num_pins, wl) == 0u) {
    trig->kind = LK_TRIG_NONE;
    return LK_HOOK_ERR_ENV_UNPINNED;
  }
  return LK_HOOK_ERR_OK;
}
"

lk_hook_c0! lkHookDispatchRun "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern u32 lk_ro_sized_bytes_copy(u64 o, u8 *dst, u64 cap, u64 *out_len);
extern u32 lk_hook_prepare_ro(
    u64 env, u64 expr_o, LkHookConfig *cfg, LkHookWorklist *wl, LkHookTrigger *out_trig);
extern u64 lqb0_load_le(u8 *buf, u64 addr, u64 w);
extern u64 lqb0_validate_mod(u8 *mod_ptr, u64 mod_len);
extern u64 lqb0_exec(
    u8 *mod_ptr, u64 mod_len, u8 *in_ptr, u64 in_len, u8 *work_ptr, u8 *cfg_ptr);

/* End-to-end strictly read-only upstream hook wired directly into verified `CoreVM.lqb0_exec`:
 * - Zero writes to `env`, `expr_o`, or `cfg->pins`.
 * - Writes plain C `LkHookOut` + caller `sc->work_buf[sc->out_off .. sc->out_off + out_len)`
 *   (NEVER allocates a C0MultiHeap lean_object* for upstream Lean). */
u32 lk_hook_eval_ro(
    u64 env, u64 expr_o, LkHookConfig *cfg, LkHookWorklist *wl,
    LkLqb0Scratch *sc, LkHookOut *out_st) {
  if ((u64)out_st == 0ULL) {
    return 0u;
  }
  out_st->ok = 0u;
  out_st->err_code = LK_HOOK_ERR_NOT_TRIGGER;
  out_st->rc = 0ULL;
  out_st->out_len = 0ULL;
  out_st->_reserved = 0ULL;
  if ((u64)cfg == 0ULL || (u64)wl == 0ULL || (u64)sc == 0ULL) {
    return 0u;
  }
  u32 prep = lk_hook_prepare_ro(env, expr_o, cfg, wl, &sc->trig);
  if (prep != LK_HOOK_ERR_OK) {
    out_st->err_code = prep;
    return 0u;
  }
  if ((u64)sc->prog_buf == 0ULL || (u64)sc->in_buf == 0ULL || (u64)sc->work_buf == 0ULL) {
    out_st->err_code = LK_HOOK_ERR_BAD_PROG;
    return 0u;
  }
  if (lk_ro_sized_bytes_copy(sc->trig.prog_nat, sc->prog_buf,
        sc->prog_cap, &sc->prog_len) == 0u) {
    out_st->err_code = LK_HOOK_ERR_BAD_PROG;
    return 0u;
  }
  if (lk_ro_sized_bytes_copy(sc->trig.inbuf_nat, sc->in_buf,
        sc->in_cap, &sc->in_len) == 0u) {
    out_st->err_code = LK_HOOK_ERR_BUF_OVERFLOW;
    return 0u;
  }
  if (lqb0_validate_mod(sc->prog_buf, sc->prog_len) == 0ULL) {
    out_st->err_code = LK_HOOK_ERR_BAD_PROG;
    return 0u;
  }
  sc->cfg_scr_len = sc->trig.scr_len;
  sc->cfg_fuel = sc->trig.fuel;
  sc->cfg_work_len = sc->work_cap;
  sc->out_off = 0ULL;
  u64 st = lqb0_exec(
      sc->prog_buf, sc->prog_len, sc->in_buf, sc->in_len,
      sc->work_buf, (u8 *)&sc->cfg_scr_len);
  if (st == 3ULL) {
    out_st->err_code = LK_HOOK_ERR_BUF_OVERFLOW;
    return 0u;
  }
  if (st != 0ULL) {
    out_st->err_code = LK_HOOK_ERR_RUNNER_FAIL;
    return 0u;
  }
  out_st->rc = lqb0_load_le(sc->work_buf, 0ULL, 8ULL);
  out_st->out_len = lqb0_load_le(sc->work_buf, 8ULL, 8ULL);
  sc->out_off = 16ULL + sc->in_len;
  out_st->ok = 1u;
  out_st->err_code = LK_HOOK_ERR_OK;
  return 1u;
}
"

@[expose] def lkHookDispatch_fns : List Fn :=
  lkHookDispatchTrigger_fns ++ lkHookDispatchRun_fns

@[expose] def lkHookDispatchMod : LeanQbe.T.Module :=
  { fns := coreVm_module.fns ++ lkHookEnvMod.fns ++ lkHookDispatch_fns
    externs := []
    exits := [] }

@[expose] def lkHookFullMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkHookDispatchMod.fns ++ lkHookC0Marshal_fns
    externs := []
    exits := [] }

end

#guard lkHookDispatch_fns.length == 4
#guard lkHookDispatchMod.fns.length == 54
#guard lkHookDispatchMod.checkAcyclic == true
#guard lkHookFullMod.checkAcyclic == true
#guard lkHookDispatch_fns.all (fun f => f.as.length <= 6)

public section

theorem lkHookDispatchMod_checkAcyclic : lkHookDispatchMod.checkAcyclic = true := by t_kernel_rfl

theorem lkHookFullMod_checkAcyclic : lkHookFullMod.checkAcyclic = true := by t_kernel_rfl

theorem lkHookDispatch_fns_wf : ∀ f ∈ lkHookDispatch_fns, f.Wf := by
  intro f hf
  simp only [lkHookDispatch_fns, lkHookDispatchTrigger_fns, lkHookDispatchRun_fns,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact lk_ro_extract_nat_lit_wf
  · exact lk_ro_recognize_trigger_wf
  · exact lk_hook_prepare_ro_wf
  · exact lk_hook_eval_ro_wf

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
