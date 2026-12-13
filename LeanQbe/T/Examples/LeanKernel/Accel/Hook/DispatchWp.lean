/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.HookElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate

/-!
# Strictly Read-Only `Wp` Trigger Recognition & Proof-Gated Prepare (`Accel/Hook/DispatchWp`)

Implements the strictly read-only `Wp`-trigger frontend (`0` `lk_inc`/`lk_dec`, `0` stackalloc,
`0` externs, `0` exits, `m_rc == 0` persistent-safe, `<= 6` args):
1. `lk_ro_fill_wp_base`: extracts `prog_nat`, `inbuf_nat`, `scr_len <= LK_LQB0_MAX_ARENA_LEN`, and
   verifies that `proof_expr` is a ground `Expr` pointer.
2. `lk_ro_recognize_wp_trigger`: recognizes either:
   - `LK_TRIG_RUN_SAFE_LQB0_WP = 2u`: 5-arg `runSafeLqb0Wp prog inBuf scrLen fuel h`, OR
   - `LK_TRIG_EVAL_WP_LQB0 = 3u`: 4-arg `evalWpLqb0 prog inBuf scrLen h` (or `evalFuelFree`).
3. `lk_hook_prepare_wp_ro`: runs `lk_ro_recognize_wp_trigger` -> `lk_ro_check_expr_std3` ->
   `lk_ro_verify_env_pinned`, leaving upstream `m_ro` (`env`, `expr_o`, `cfg`, `cfg->pins`)
   100% unmodified (`Eq m_ro`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Accel.Hook
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate

public section

lk_hook_c0! lkHookDispatchWp "
#include \"c0_growable_alloc.h\"
#include \"lk_proof_gate.h\"

extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_nat_to_u64(u64 o, u64 *out);
extern u32 lk_ro_name_eq(u64 a, u64 b);
extern u32 lk_ro_expr_is_ground(u64 o);
extern u32 lk_ro_extract_nat_lit(u64 expr_o, u64 *out_nat);
extern u32 lk_ro_verify_env_pinned(u64 env, LkPinEntry *pins, u64 num_pins, LkHookWorklist *wl);
extern u32 lk_ro_check_expr_std3(u64 env, u64 proof_o, LkProofGateScratch *sc);

/* Extract `(prog_nat, inbuf_nat, scr_len <= maxArenaLen)` and ground `proof_expr` into `*out`. */
u32 lk_ro_fill_wp_base(u64 a_prog, u64 a_inbuf, u64 a_scr, u64 a_proof, LkWpTrigger *out) {
  if (lk_ro_extract_nat_lit(a_prog, &out->prog_nat) == 0u) {
    out->prog_nat = 0ULL;
    return LK_HOOK_ERR_BAD_NAT;
  }
  if (lk_ro_extract_nat_lit(a_inbuf, &out->inbuf_nat) == 0u) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    return LK_HOOK_ERR_BAD_NAT;
  }
  if (lk_ro_extract_nat_lit(a_scr, &out->scr_len) == 0u) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    out->scr_len = 0ULL;
    return LK_HOOK_ERR_BAD_NAT;
  }
  u64 scr_nat = out->scr_len;
  out->scr_len = 0ULL;
  if (lk_ro_nat_to_u64(scr_nat, &out->scr_len) == 0u) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    out->scr_len = 0ULL;
    return LK_HOOK_ERR_BAD_NAT;
  }
  if (out->scr_len > LK_LQB0_MAX_ARENA_LEN) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    out->scr_len = 0ULL;
    return LK_HOOK_ERR_BAD_NAT;
  }
  if (lk_ro_is_ptr(a_proof) == 0u) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    out->scr_len = 0ULL;
    return LK_HOOK_ERR_NON_GROUND;
  }
  if (lk_ro_expr_is_ground(a_proof) == 0u) {
    out->prog_nat = 0ULL;
    out->inbuf_nat = 0ULL;
    out->scr_len = 0ULL;
    return LK_HOOK_ERR_NON_GROUND;
  }
  out->proof_expr = a_proof;
  return LK_HOOK_ERR_OK;
}

/* Recognize either 5-arg `runSafeLqb0Wp prog inBuf scrLen fuel h` (kind=2)
 * or 4-arg `evalWpLqb0 prog inBuf scrLen h` (kind=3), strictly read-only & 0-stackalloc. */
u32 lk_ro_recognize_wp_trigger(
    u64 expr_o, u64 rsl_wp_name, u64 eval_wp_name, LkWpTrigger *out) {
  if ((u64)out == 0ULL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  out->kind = LK_TRIG_NONE;
  out->prog_nat = 0ULL;
  out->inbuf_nat = 0ULL;
  out->scr_len = 0ULL;
  out->fuel = 0ULL;
  out->proof_expr = 0ULL;
  if (lk_ro_is_ptr(expr_o) == 0u) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if (lk_ro_obj_tag(expr_o) != LK_H_EXPR_APP) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if (lk_ro_expr_is_ground(expr_o) == 0u) {
    return LK_HOOK_ERR_NON_GROUND;
  }
  u64 a_last = lk_ro_ctor_get(expr_o, 1u);
  u64 e_p1 = lk_ro_ctor_get(expr_o, 0u);
  if (lk_ro_is_ptr(e_p1) == 0u) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if (lk_ro_obj_tag(e_p1) != LK_H_EXPR_APP) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u64 a_m1 = lk_ro_ctor_get(e_p1, 1u);
  u64 e_p2 = lk_ro_ctor_get(e_p1, 0u);
  if (lk_ro_is_ptr(e_p2) == 0u) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if (lk_ro_obj_tag(e_p2) != LK_H_EXPR_APP) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u64 a_m2 = lk_ro_ctor_get(e_p2, 1u);
  u64 e_p3 = lk_ro_ctor_get(e_p2, 0u);
  if (lk_ro_is_ptr(e_p3) == 0u) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if (lk_ro_obj_tag(e_p3) != LK_H_EXPR_APP) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u64 a_m3 = lk_ro_ctor_get(e_p3, 1u);
  u64 e_p4 = lk_ro_ctor_get(e_p3, 0u);
  if (lk_ro_is_ptr(e_p4) == 0u) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u32 t4 = lk_ro_obj_tag(e_p4);
  if (t4 == LK_H_EXPR_CONST) {
    if (lk_ro_ctor_get(e_p4, 1u) != LK_H_LIST_NIL) {
      return LK_HOOK_ERR_NOT_TRIGGER;
    }
    if (eval_wp_name == 0ULL) {
      return LK_HOOK_ERR_NOT_TRIGGER;
    }
    if (lk_ro_name_eq(lk_ro_ctor_get(e_p4, 0u), eval_wp_name) == 0u) {
      return LK_HOOK_ERR_NOT_TRIGGER;
    }
    u32 brc = lk_ro_fill_wp_base(a_m3, a_m2, a_m1, a_last, out);
    if (brc != LK_HOOK_ERR_OK) {
      return brc;
    }
    out->fuel = 0ULL;
    out->kind = LK_TRIG_EVAL_WP_LQB0;
    return LK_HOOK_ERR_OK;
  }
  if (t4 == LK_H_EXPR_APP) {
    u64 a_prog = lk_ro_ctor_get(e_p4, 1u);
    u64 head = lk_ro_ctor_get(e_p4, 0u);
    if (lk_ro_is_ptr(head) == 0u) {
      return LK_HOOK_ERR_NOT_TRIGGER;
    }
    if (lk_ro_obj_tag(head) != LK_H_EXPR_CONST) {
      return LK_HOOK_ERR_NOT_TRIGGER;
    }
    if (lk_ro_ctor_get(head, 1u) != LK_H_LIST_NIL) {
      return LK_HOOK_ERR_NOT_TRIGGER;
    }
    if (rsl_wp_name == 0ULL) {
      return LK_HOOK_ERR_NOT_TRIGGER;
    }
    if (lk_ro_name_eq(lk_ro_ctor_get(head, 0u), rsl_wp_name) == 0u) {
      return LK_HOOK_ERR_NOT_TRIGGER;
    }
    u32 brc = lk_ro_fill_wp_base(a_prog, a_m3, a_m2, a_last, out);
    if (brc != LK_HOOK_ERR_OK) {
      return brc;
    }
    if (lk_ro_extract_nat_lit(a_m1, &out->fuel) == 0u) {
      out->prog_nat = 0ULL;
      out->inbuf_nat = 0ULL;
      out->scr_len = 0ULL;
      out->fuel = 0ULL;
      out->proof_expr = 0ULL;
      return LK_HOOK_ERR_BAD_NAT;
    }
    u64 fuel_nat = out->fuel;
    out->fuel = 0ULL;
    if (lk_ro_nat_to_u64(fuel_nat, &out->fuel) == 0u) {
      out->prog_nat = 0ULL;
      out->inbuf_nat = 0ULL;
      out->scr_len = 0ULL;
      out->fuel = 0ULL;
      out->proof_expr = 0ULL;
      return LK_HOOK_ERR_BAD_NAT;
    }
    out->kind = LK_TRIG_RUN_SAFE_LQB0_WP;
    return LK_HOOK_ERR_OK;
  }
  return LK_HOOK_ERR_NOT_TRIGGER;
}

/* Strictly read-only proof-gated Wp hook frontend:
 * 1. `lk_ro_recognize_wp_trigger` (ground 4-arg or 5-arg Wp trigger + ground proof expr)
 * 2. `lk_ro_check_expr_std3` (transitive <= std3 closure gate on `trig->proof_expr`)
 * 3. `lk_ro_verify_env_pinned` (full `EnvPinned` verification via `&pg->wl`)
 * Leaves `m_ro` (`env`, `expr_o`, `cfg`, `cfg->pins`) 100% unmodified. */
u32 lk_hook_prepare_wp_ro(
    u64 env, u64 expr_o, LkWpHookConfig *cfg, LkProofGateScratch *pg, LkWpTrigger *trig) {
  if ((u64)cfg == 0ULL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if ((u64)pg == 0ULL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  if ((u64)trig == 0ULL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u32 rc = lk_ro_recognize_wp_trigger(expr_o, cfg->rsl_wp_name, cfg->eval_wp_name, trig);
  if (rc != LK_HOOK_ERR_OK) {
    return rc;
  }
  if (lk_ro_check_expr_std3(env, trig->proof_expr, pg) == 0u) {
    trig->kind = LK_TRIG_NONE;
    return LK_HOOK_ERR_PROOF_GATE;
  }
  if (lk_ro_verify_env_pinned(env, cfg->pins, cfg->num_pins, &pg->wl) == 0u) {
    trig->kind = LK_TRIG_NONE;
    return LK_HOOK_ERR_ENV_UNPINNED;
  }
  return LK_HOOK_ERR_OK;
}
"

@[expose] def lkWpHookMod : LeanQbe.T.Module :=
  { fns := lkHookDispatchMod.fns ++ lkHookProofGate_fns ++ lkHookDispatchWp_fns
    externs := []
    exits := [] }

end

#guard lkHookDispatchWp_fns.length == 3
#guard lkWpHookMod.fns.length == 71
#guard lkWpHookMod.checkAcyclic == true
#guard lkHookDispatchWp_fns.all (fun f => f.as.length <= 6)

public section

theorem lkWpHookMod_checkAcyclic : lkWpHookMod.checkAcyclic = true := by t_kernel_rfl

theorem lkHookDispatchWp_fns_wf : ∀ f ∈ lkHookDispatchWp_fns, f.Wf := by
  intro f hf
  simp only [lkHookDispatchWp_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact lk_ro_fill_wp_base_wf
  · exact lk_ro_recognize_wp_trigger_wf
  · exact lk_hook_prepare_wp_ro_wf

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
