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
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.HookElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned

/-!
# Strictly Read-Only `<= std3` Proof-Term Gate (`Accel/Hook/ProofGate`)

Defines `c0_header! "lk_proof_gate.h"` (extending `lk_accel_hook.h` without modifying any existing
`Hook/` header or proof) and `7` strictly read-only C0 functions (`0` `lk_inc`/`lk_dec`, `0`
stackalloc, `0` externs, `0` exits, `m_rc == 0` persistent-safe, `<= 6` args):

1. `lk_ro_str_eq_packed`: compares a Lean `String` (`m_size` incl. trailing NUL) against packed LE
   bytes `(w0, w1)` of length `1 <= sz <= 16`.
2. `lk_ro_name_is_std3_axiom`: returns `1u` iff `nm_o` is exact Lean `Name` `propext`,
   `Quot.sound`, or `Classical.choice` (rejecting `sorryAx`, `Lean.ofReduceBool`,
   `Lean.trustCompiler`, and every other name).
3. `lk_ro_cinfo_is_safe_decl`: validates `ConstantInfo` tags `0..7`, rejecting unsafe axioms,
   non-std3 axioms, `unsafeDef`/`partialDef`, `opaqueInfo`, and unsafe `induct`/`ctor`/`rec`.
4. `lk_ro_vis_contains`: read-only linear scan of visited `Name` pointers using `lk_ro_name_eq`.
5. `lk_ro_push_rec_rules` & `lk_ro_push_cinfo_exprs`: pushes a declaration's `ConstantVal.type`
   plus `defnInfo.value` / `thmInfo.value` / `recInfo.rules[].rhs` onto the caller expr stack.
6. `lk_ro_check_expr_std3`: bounded iterative DFS verifying that `proof_o` is ground and its
   entire transitive dependency closure in `env` contains zero `fvar`/`mvar`, zero missing
   constants or unforced `Thunk`s, zero `opaque`/`partial`/`unsafe` declarations, and only
   `{propext, Quot.sound, Classical.choice}` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Accel.Hook
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned

public section

c0_header! "lk_proof_gate.h" "
#ifndef LK_PROOF_GATE_H
#define LK_PROOF_GATE_H

#include \"lk_accel_hook.h\"

/* Wp-requiring trigger kinds (extending LK_TRIG_NONE=0, LK_TRIG_RUN_SAFE_LQB0=1) */
#define LK_TRIG_RUN_SAFE_LQB0_WP  2u
#define LK_TRIG_EVAL_WP_LQB0      3u

/* Proof-gate rejection error code (extending LK_HOOK_ERR_OK=0..RUNNER_FAIL=7) */
#define LK_HOOK_ERR_PROOF_GATE    8u

typedef struct {
  u64 *          expr_stk;
  u64            expr_cap;
  u64            expr_sp;
  u64 *          vis_buf;
  u64            vis_cap;
  u64            vis_len;
  u64            max_steps;
  LkHookWorklist wl;
} LkProofGateScratch;

typedef struct {
  u32 kind;
  u32 _pad;
  u64 prog_nat;
  u64 inbuf_nat;
  u64 scr_len;
  u64 fuel;
  u64 proof_expr;
} LkWpTrigger;

typedef struct {
  u64          rsl_wp_name;
  u64          eval_wp_name;
  LkPinEntry * pins;
  u64          num_pins;
} LkWpHookConfig;

_Static_assert(sizeof(LkProofGateScratch) == 80, \"LkProofGateScratch size\");
_Static_assert(offsetof(LkProofGateScratch, expr_sp) == 16, \"LkProofGateScratch.expr_sp\");
_Static_assert(offsetof(LkProofGateScratch, vis_buf) == 24, \"LkProofGateScratch.vis_buf\");
_Static_assert(offsetof(LkProofGateScratch, vis_len) == 40, \"LkProofGateScratch.vis_len\");
_Static_assert(offsetof(LkProofGateScratch, max_steps) == 48, \"LkProofGateScratch.max_steps\");
_Static_assert(offsetof(LkProofGateScratch, wl) == 56, \"LkProofGateScratch.wl\");
_Static_assert(sizeof(LkWpTrigger) == 48, \"LkWpTrigger size\");
_Static_assert(offsetof(LkWpTrigger, proof_expr) == 40, \"LkWpTrigger.proof_expr\");
_Static_assert(sizeof(LkWpHookConfig) == 32, \"LkWpHookConfig size\");

#endif
"

lk_hook_c0! lkHookProofGateCore "
#include \"c0_growable_alloc.h\"
#include \"lk_proof_gate.h\"

extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_ctor_get_u8(u64 o, u32 off);
extern u32 lk_ro_name_eq(u64 a, u64 b);

/* Compare Lean String `s_o` (m_size incl. trailing NUL) against packed LE bytes `(w0, w1)`
 * of total length `sz` (1 <= sz <= 16). Strictly read-only, 0 stackalloc, 0 shift UB. */
u32 lk_ro_str_eq_packed(u64 s_o, u64 sz, u64 w0, u64 w1) {
  if (sz == 0ULL) {
    return 0u;
  }
  if (sz > 16ULL) {
    return 0u;
  }
  if (lk_ro_is_ptr(s_o) == 0u) {
    return 0u;
  }
  if (lk_ro_obj_tag(s_o) != LK_H_TAG_STRING) {
    return 0u;
  }
  LkHookString *s = (LkHookString *)s_o;
  if (s->m_size != sz) {
    return 0u;
  }
  u8 *d = (u8 *)(s_o + 32ULL);
  u64 i = 0ULL;
  while (i < sz) {
    u64 want = 0ULL;
    if (i < 8ULL) {
      want = (w0 >> (i << 3ULL)) & 255ULL;
    } else {
      want = (w1 >> ((i - 8ULL) << 3ULL)) & 255ULL;
    }
    if ((u64)d[i] != want) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

/* Exact structural check for Lean 4 std3 axioms:
 * - Name.str Name.anonymous \"propext\"
 * - Name.str (Name.str Name.anonymous \"Quot\") \"sound\"
 * - Name.str (Name.str Name.anonymous \"Classical\") \"choice\"
 * Explicitly rejects sorryAx, Lean.ofReduceBool, Lean.trustCompiler, and all other names. */
u32 lk_ro_name_is_std3_axiom(u64 nm_o) {
  if (lk_ro_is_ptr(nm_o) == 0u) {
    return 0u;
  }
  if (lk_ro_obj_tag(nm_o) != LK_H_NAME_STR) {
    return 0u;
  }
  u64 pre = lk_ro_ctor_get(nm_o, 0u);
  u64 seg = lk_ro_ctor_get(nm_o, 1u);
  if (pre == LK_H_NAME_ANON) {
    return lk_ro_str_eq_packed(seg, 8ULL, 0x00747865706F7270ULL, 0ULL);
  }
  if (lk_ro_is_ptr(pre) == 0u) {
    return 0u;
  }
  if (lk_ro_obj_tag(pre) != LK_H_NAME_STR) {
    return 0u;
  }
  if (lk_ro_ctor_get(pre, 0u) != LK_H_NAME_ANON) {
    return 0u;
  }
  u64 pseg = lk_ro_ctor_get(pre, 1u);
  if (lk_ro_str_eq_packed(pseg, 5ULL, 0x00000000746F7551ULL, 0ULL) != 0u) {
    return lk_ro_str_eq_packed(seg, 6ULL, 0x000000646E756F73ULL, 0ULL);
  }
  if (lk_ro_str_eq_packed(pseg, 10ULL, 0x6163697373616C43ULL, 0x000000000000006CULL) != 0u) {
    return lk_ro_str_eq_packed(seg, 7ULL, 0x00006563696F6863ULL, 0ULL);
  }
  return 0u;
}

/* Fail-closed ConstantInfo safety check (tags 0..7):
 * - axInfo (0): isUnsafe == 0 && lk_ro_name_is_std3_axiom(cval.name) == 1
 * - defnInfo (1): safety == LK_DEF_SAFETY_SAFE (1; rejects unsafe=0 and partial=2)
 * - thmInfo (2): safe (type + value traversed by caller)
 * - opaqueInfo (3): fail-closed reject (0)
 * - quotInfo (4): safe
 * - inductInfo (5) / ctorInfo (6) / recInfo (7): isUnsafe == 0 */
u32 lk_ro_cinfo_is_safe_decl(u64 ci_o) {
  if (lk_ro_is_ptr(ci_o) == 0u) {
    return 0u;
  }
  u32 tag = lk_ro_obj_tag(ci_o);
  if (tag > LK_CINFO_REC) {
    return 0u;
  }
  u64 v = lk_ro_ctor_get(ci_o, 0u);
  if (lk_ro_is_ptr(v) == 0u) {
    return 0u;
  }
  u64 cval = lk_ro_ctor_get(v, 0u);
  if (lk_ro_is_ptr(cval) == 0u) {
    return 0u;
  }
  if (tag == LK_CINFO_AXIOM) {
    if (lk_ro_ctor_get_u8(v, LK_AXIOM_IS_UNSAFE_OFF) != 0u) {
      return 0u;
    }
    return lk_ro_name_is_std3_axiom(lk_ro_ctor_get(cval, 0u));
  }
  if (tag == LK_CINFO_DEFN) {
    if (lk_ro_ctor_get_u8(v, LK_DEFN_SAFETY_OFF) == LK_DEF_SAFETY_SAFE) {
      return 1u;
    }
    return 0u;
  }
  if (tag == LK_CINFO_THM) {
    return 1u;
  }
  if (tag == LK_CINFO_OPAQUE) {
    return 0u;
  }
  if (tag == LK_CINFO_QUOT) {
    return 1u;
  }
  if (tag == LK_CINFO_INDUCT) {
    if (lk_ro_ctor_get_u8(v, LK_INDUCT_IS_UNSAFE_OFF) == 0u) {
      return 1u;
    }
    return 0u;
  }
  if (tag == LK_CINFO_CTOR) {
    if (lk_ro_ctor_get_u8(v, LK_CTOR_IS_UNSAFE_OFF) == 0u) {
      return 1u;
    }
    return 0u;
  }
  if (tag == LK_CINFO_REC) {
    if (lk_ro_ctor_get_u8(v, LK_REC_IS_UNSAFE_OFF) == 0u) {
      return 1u;
    }
    return 0u;
  }
  return 0u;
}

/* Strictly read-only visited-set membership test via `lk_ro_name_eq`. */
u32 lk_ro_vis_contains(u64 *vis, u64 vis_len, u64 nm) {
  u64 i = 0ULL;
  while (i < vis_len) {
    if (lk_ro_name_eq(vis[i], nm) != 0u) {
      return 1u;
    }
    i = i + 1ULL;
  }
  return 0u;
}
"

lk_hook_c0! lkHookProofGateWalk "
#include \"c0_growable_alloc.h\"
#include \"lk_proof_gate.h\"

extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_expr_is_ground(u64 o);
extern u64 lk_ro_env_find(u64 env, u64 name, u64 *path_buf, u64 path_cap);
extern u32 lk_ro_name_is_std3_axiom(u64 nm_o);
extern u32 lk_ro_cinfo_is_safe_decl(u64 ci_o);
extern u32 lk_ro_vis_contains(u64 *vis, u64 vis_len, u64 nm);

/* Push all `RecursorRule.rhs` expressions in `rules` (bounded <= 256 rules) onto `stk`. */
u32 lk_ro_push_rec_rules(u64 rules, u64 *stk, u64 cap, u64 *sp_out) {
  u64 sp = *sp_out;
  u32 steps = 0u;
  while (steps < 256u) {
    if (rules == LK_H_LIST_NIL) {
      *sp_out = sp;
      return 1u;
    }
    if (lk_ro_is_ptr(rules) == 0u) {
      return 0u;
    }
    if (lk_ro_obj_tag(rules) != LK_H_LIST_CONS) {
      return 0u;
    }
    u64 rr = lk_ro_ctor_get(rules, 0u);
    if (lk_ro_is_ptr(rr) == 0u) {
      return 0u;
    }
    if (sp >= cap) {
      return 0u;
    }
    stk[sp] = lk_ro_ctor_get(rr, 2u);
    sp = sp + 1ULL;
    rules = lk_ro_ctor_get(rules, 1u);
    steps = steps + 1u;
  }
  if (rules == LK_H_LIST_NIL) {
    *sp_out = sp;
    return 1u;
  }
  return 0u;
}

/* Push all child `Expr`s of a validated `ConstantInfo` (`cval.type`, plus `defn.value`,
 * `thm.value` at `thmVal[1]`, or `rec.rules[].rhs` at `recVal[6]`) onto `stk`. */
u32 lk_ro_push_cinfo_exprs(u64 ci_o, u64 *stk, u64 cap, u64 *sp_out) {
  u32 tag = lk_ro_obj_tag(ci_o);
  u64 v = lk_ro_ctor_get(ci_o, 0u);
  u64 cval = lk_ro_ctor_get(v, 0u);
  u64 sp = *sp_out;
  if (sp >= cap) {
    return 0u;
  }
  stk[sp] = lk_ro_ctor_get(cval, 2u);
  sp = sp + 1ULL;
  if (tag == LK_CINFO_DEFN) {
    if (sp >= cap) {
      return 0u;
    }
    stk[sp] = lk_ro_ctor_get(v, 1u);
    sp = sp + 1ULL;
    *sp_out = sp;
    return 1u;
  }
  if (tag == LK_CINFO_THM) {
    if (sp >= cap) {
      return 0u;
    }
    stk[sp] = lk_ro_ctor_get(v, 1u);
    sp = sp + 1ULL;
    *sp_out = sp;
    return 1u;
  }
  *sp_out = sp;
  if (tag == LK_CINFO_REC) {
    return lk_ro_push_rec_rules(lk_ro_ctor_get(v, 6u), stk, cap, sp_out);
  }
  return 1u;
}

/* Strictly read-only transitive `<= std3` proof-term gate (0 stackalloc, 0 RC mutation).
 * Returns `1u` ONLY if `proof_o` is ground and its entire transitive dependency closure in `env`
 * has zero `fvar`/`mvar`, zero missing consts / unforced thunks, zero unsafe/partial/opaque
 * decls, and only `{propext, Quot.sound, Classical.choice}` axioms. */
u32 lk_ro_check_expr_std3(u64 env, u64 proof_o, LkProofGateScratch *sc) {
  if (lk_ro_is_ptr(env) == 0u) {
    return 0u;
  }
  if ((u64)sc == 0ULL) {
    return 0u;
  }
  if ((u64)sc->expr_stk == 0ULL) {
    return 0u;
  }
  if (sc->expr_cap == 0ULL) {
    return 0u;
  }
  if ((u64)sc->vis_buf == 0ULL) {
    return 0u;
  }
  if (sc->vis_cap == 0ULL) {
    return 0u;
  }
  if ((u64)sc->wl.pairs == 0ULL) {
    return 0u;
  }
  if (sc->wl.cap_pairs < 64ULL) {
    return 0u;
  }
  if (lk_ro_is_ptr(proof_o) == 0u) {
    return 0u;
  }
  if (lk_ro_expr_is_ground(proof_o) == 0u) {
    return 0u;
  }
  u64 *stk = sc->expr_stk;
  u64 expr_cap = sc->expr_cap;
  u64 *vis = sc->vis_buf;
  u64 vis_cap = sc->vis_cap;
  u64 max_steps = sc->max_steps;
  u64 *path_buf = sc->wl.pairs;
  u64 sp = 1ULL;
  u64 vis_len = 0ULL;
  u64 steps = 0ULL;
  stk[0ULL] = proof_o;
  sc->expr_sp = 1ULL;
  sc->vis_len = 0ULL;
  while (sp > 0ULL) {
    if (steps >= max_steps) {
      return 0u;
    }
    steps = steps + 1ULL;
    sp = sp - 1ULL;
    u64 e = stk[sp];
    if (lk_ro_is_ptr(e) == 0u) {
      return 0u;
    }
    u32 tag = lk_ro_obj_tag(e);
    if (tag == LK_H_EXPR_BVAR) {
      continue;
    }
    if (tag == LK_H_EXPR_SORT) {
      continue;
    }
    if (tag == LK_H_EXPR_LIT) {
      continue;
    }
    if (tag == LK_H_EXPR_FVAR) {
      return 0u;
    }
    if (tag == LK_H_EXPR_MVAR) {
      return 0u;
    }
    if (tag == LK_H_EXPR_CONST) {
      u64 nm = lk_ro_ctor_get(e, 0u);
      if (lk_ro_vis_contains(vis, vis_len, nm) != 0u) {
        continue;
      }
      u64 ci = lk_ro_env_find(env, nm, path_buf, 64ULL);
      if (ci == 0ULL) {
        return 0u;
      }
      if (lk_ro_cinfo_is_safe_decl(ci) == 0u) {
        return 0u;
      }
      if (lk_ro_obj_tag(ci) == LK_CINFO_AXIOM) {
        if (lk_ro_name_is_std3_axiom(nm) == 0u) {
          return 0u;
        }
      }
      if (vis_len >= vis_cap) {
        return 0u;
      }
      vis[vis_len] = nm;
      vis_len = vis_len + 1ULL;
      sc->expr_sp = sp;
      sc->vis_len = vis_len;
      if (lk_ro_push_cinfo_exprs(ci, stk, expr_cap, &sc->expr_sp) == 0u) {
        return 0u;
      }
      sp = sc->expr_sp;
      continue;
    }
    if (tag == LK_H_EXPR_APP) {
      if (expr_cap - sp < 2ULL) {
        return 0u;
      }
      stk[sp] = lk_ro_ctor_get(e, 0u);
      stk[sp + 1ULL] = lk_ro_ctor_get(e, 1u);
      sp = sp + 2ULL;
      continue;
    }
    if (tag == LK_H_EXPR_LAM) {
      if (expr_cap - sp < 2ULL) {
        return 0u;
      }
      stk[sp] = lk_ro_ctor_get(e, 1u);
      stk[sp + 1ULL] = lk_ro_ctor_get(e, 2u);
      sp = sp + 2ULL;
      continue;
    }
    if (tag == LK_H_EXPR_FORALLE) {
      if (expr_cap - sp < 2ULL) {
        return 0u;
      }
      stk[sp] = lk_ro_ctor_get(e, 1u);
      stk[sp + 1ULL] = lk_ro_ctor_get(e, 2u);
      sp = sp + 2ULL;
      continue;
    }
    if (tag == LK_H_EXPR_LETE) {
      if (expr_cap - sp < 3ULL) {
        return 0u;
      }
      stk[sp] = lk_ro_ctor_get(e, 1u);
      stk[sp + 1ULL] = lk_ro_ctor_get(e, 2u);
      stk[sp + 2ULL] = lk_ro_ctor_get(e, 3u);
      sp = sp + 3ULL;
      continue;
    }
    if (tag == LK_H_EXPR_MDATA) {
      if (sp >= expr_cap) {
        return 0u;
      }
      stk[sp] = lk_ro_ctor_get(e, 1u);
      sp = sp + 1ULL;
      continue;
    }
    if (tag == LK_H_EXPR_PROJ) {
      if (sp >= expr_cap) {
        return 0u;
      }
      stk[sp] = lk_ro_ctor_get(e, 2u);
      sp = sp + 1ULL;
      continue;
    }
    return 0u;
  }
  sc->expr_sp = 0ULL;
  sc->vis_len = vis_len;
  return 1u;
}
"

@[expose] def lkHookProofGate_fns : List Fn :=
  lkHookProofGateCore_fns ++ lkHookProofGateWalk_fns

@[expose] def lkHookProofGateMod : LeanQbe.T.Module :=
  { fns := lkHookEnvMod.fns ++ lkHookProofGate_fns
    externs := []
    exits := [] }

end

#guard lkHookProofGateCore_fns.length == 4
#guard lkHookProofGateWalk_fns.length == 3
#guard lkHookProofGate_fns.length == 7
#guard lkHookProofGateMod.checkAcyclic == true
#guard lkHookProofGate_fns.all (fun f => f.as.length <= 6)

public section

theorem lkHookProofGateMod_checkAcyclic : lkHookProofGateMod.checkAcyclic = true := by
  t_kernel_rfl

theorem lkHookProofGate_fns_wf : ∀ f ∈ lkHookProofGate_fns, f.Wf := by
  intro f hf
  simp only [lkHookProofGate_fns, lkHookProofGateCore_fns, lkHookProofGateWalk_fns,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_ro_str_eq_packed_wf
  · exact lk_ro_name_is_std3_axiom_wf
  · exact lk_ro_cinfo_is_safe_decl_wf
  · exact lk_ro_vis_contains_wf
  · exact lk_ro_push_rec_rules_wf
  · exact lk_ro_push_cinfo_exprs_wf
  · exact lk_ro_check_expr_std3_wf

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
