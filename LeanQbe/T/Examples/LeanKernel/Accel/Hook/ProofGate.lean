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
`Hook/` header or proof) and `14` strictly read-only C0 functions (`0` `lk_inc`/`lk_dec`, `0`
stackalloc, `0` externs, `0` exits, `m_rc == 0` persistent-safe, `<= 6` args):

1. `lk_ro_str_eq_packed`: compares a Lean `String` (`m_size` incl. trailing NUL) against packed LE
   bytes `(w0, w1)` of length `1 <= sz <= 16`.
2. `lk_ro_name_is_std3_axiom`: returns `1u` iff `nm_o` is exact Lean `Name` `propext`,
   `Quot.sound`, or `Classical.choice` (rejecting `sorryAx`, `Lean.ofReduceBool`,
   `Lean.trustCompiler`, and every other name).
3. `lk_ro_std_quot_tag` & `lk_ro_name_is_std_quot`: exact Lean `Name` whitelist for
   `{Quot, Quot.mk, Quot.lift, Quot.ind}` returning `QuotVal.kind + 1` (`1..4`, else `0`).
4. `lk_ro_cinfo_is_safe_decl`: validates `ConstantInfo` tags `0..7`, rejecting unsafe axioms,
   non-std3 axioms, `unsafeDef`/`partialDef`, `opaqueInfo`, non-whitelisted or kind-mismatched
   `quotInfo`, and unsafe `induct`/`ctor`/`rec`.
5. `lk_ro_vis_contains` & `lk_ro_vis_enqueue`: read-only visited/BFS-queue lookup & deduplicated
   append over `Name` pointers via `lk_ro_name_eq`.
6. `lk_ro_enqueue_name_list`, `lk_ro_enqueue_rec_ctors`, `lk_ro_enqueue_cinfo_names`: enqueues
   `InductiveVal.{all, ctors}`, `ConstructorVal.induct`, and `RecursorVal.{all, rules[].ctor}`.
7. `lk_ro_push_rec_rules` & `lk_ro_push_cinfo_exprs`: pushes a declaration's `ConstantVal.type`
   plus `defnInfo.value` / `thmInfo.value` / `recInfo.rules[].rhs` onto the caller expr stack.
8. `lk_ro_scan_expr_stk` & `lk_ro_check_expr_std3`: bounded iterative expression scan + BFS
   verifying that `proof_o` is ground, every visited subexpression has clean `Expr.Data` flags
   (`hasFVar | hasExprMVar | hasLevelMVar`, plus `hasLevelParam` on `proof_o` & monomorphic decls)
   and zero `fvar`/`mvar`, and the entire `CollectAxioms`-complete transitive closure (including
   `Expr.proj.typeName`, `InductiveVal.{all, ctors}`, `ConstructorVal.induct`,
   `RecursorVal.{all, rules[].ctor}`) has zero missing constants or unforced `Thunk`s, zero
   `opaque`/`partial`/`unsafe` decls, whitelisted `quotInfo`, and only `<= std3` axioms.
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

/* QuotVal.kind scalar byte offset from m_objs (1 obj field = toConstantVal) */
#ifndef LK_QUOTVAL_KIND_OFF
#define LK_QUOTVAL_KIND_OFF       8u
#endif
#define LK_QUOT_KIND_TYPE         0u
#define LK_QUOT_KIND_CTOR         1u
#define LK_QUOT_KIND_LIFT         2u
#define LK_QUOT_KIND_IND          3u

/* Expr.Data defense-in-depth masks (excluding looseBVarRange[44..63]):
 * - bits 40..42: hasFVar | hasExprMVar | hasLevelMVar
 * - bits 40..43: + hasLevelParam */
#define LK_EXPR_NO_FVAR_MVAR_MASK         0x0000070000000000ULL
#define LK_EXPR_NO_FVAR_MVAR_LPARAM_MASK  0x00000F0000000000ULL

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

/* Exact structural check for Lean 4 primitive quotient names, returning `QuotKind + 1`:
 * - Quot -> 1u (kind=0), Quot.mk -> 2u (kind=1), Quot.lift -> 3u (kind=2),
 * - Quot.ind -> 4u (kind=3), all other names -> 0u. */
u32 lk_ro_std_quot_tag(u64 nm_o) {
  if (lk_ro_is_ptr(nm_o) == 0u) {
    return 0u;
  }
  if (lk_ro_obj_tag(nm_o) != LK_H_NAME_STR) {
    return 0u;
  }
  u64 pre = lk_ro_ctor_get(nm_o, 0u);
  u64 seg = lk_ro_ctor_get(nm_o, 1u);
  if (pre == LK_H_NAME_ANON) {
    if (lk_ro_str_eq_packed(seg, 5ULL, 0x00000000746F7551ULL, 0ULL) != 0u) {
      return 1u;
    }
    return 0u;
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
  if (lk_ro_str_eq_packed(pseg, 5ULL, 0x00000000746F7551ULL, 0ULL) == 0u) {
    return 0u;
  }
  if (lk_ro_str_eq_packed(seg, 3ULL, 0x0000000000006B6DULL, 0ULL) != 0u) {
    return 2u;
  }
  if (lk_ro_str_eq_packed(seg, 5ULL, 0x000000007466696CULL, 0ULL) != 0u) {
    return 3u;
  }
  if (lk_ro_str_eq_packed(seg, 4ULL, 0x0000000000646E69ULL, 0ULL) != 0u) {
    return 4u;
  }
  return 0u;
}

/* Returns 1u iff `nm_o` is one of `{Quot, Quot.mk, Quot.lift, Quot.ind}`. */
u32 lk_ro_name_is_std_quot(u64 nm_o) {
  if (lk_ro_std_quot_tag(nm_o) != 0u) {
    return 1u;
  }
  return 0u;
}

/* Fail-closed ConstantInfo safety check (tags 0..7):
 * - quotInfo (4): cval.name in {Quot, Quot.mk, Quot.lift, Quot.ind} matching QuotVal.kind (0..3)
 * - ALL non-quotInfo tags: MUST NOT shadow {Quot, Quot.mk, Quot.lift, Quot.ind} (TCB-P0-1)!
 * - axInfo (0): isUnsafe == 0 && lk_ro_name_is_std3_axiom(cval.name) == 1
 * - defnInfo (1): safety == LK_DEF_SAFETY_SAFE (1; rejects unsafe=0 and partial=2)
 * - thmInfo (2): safe (type + value traversed by caller)
 * - opaqueInfo (3): fail-closed reject (0)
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
  u64 nm_o = lk_ro_ctor_get(cval, 0u);
  u32 qtag = lk_ro_std_quot_tag(nm_o);
  if (tag == LK_CINFO_QUOT) {
    u32 qkind = lk_ro_ctor_get_u8(v, LK_QUOTVAL_KIND_OFF);
    if (qtag == 0u) {
      return 0u;
    }
    if (qtag != qkind + 1u) {
      return 0u;
    }
    return 1u;
  }
  if (qtag != 0u) {
    return 0u;
  }
  if (tag == LK_CINFO_AXIOM) {
    if (lk_ro_ctor_get_u8(v, LK_AXIOM_IS_UNSAFE_OFF) != 0u) {
      return 0u;
    }
    return lk_ro_name_is_std3_axiom(nm_o);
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
extern u64 lk_ro_expr_data(u64 o);
extern u32 lk_ro_expr_is_ground(u64 o);
extern u64 lk_ro_env_find(u64 env, u64 name, u64 *path_buf, u64 path_cap);
extern u32 lk_ro_name_is_std3_axiom(u64 nm_o);
extern u32 lk_ro_name_is_std_quot(u64 nm_o);
extern u32 lk_ro_cinfo_is_safe_decl(u64 ci_o);
extern u32 lk_ro_vis_contains(u64 *vis, u64 vis_len, u64 nm);

/* Deduplicated append of `nm` onto `vis[0..*vis_len_out-1]` (fail-closed on capacity). */
u32 lk_ro_vis_enqueue(u64 *vis, u64 vis_cap, u64 *vis_len_out, u64 nm) {
  u64 vis_len = *vis_len_out;
  if (lk_ro_vis_contains(vis, vis_len, nm) != 0u) {
    return 1u;
  }
  if (vis_len >= vis_cap) {
    return 0u;
  }
  vis[vis_len] = nm;
  *vis_len_out = vis_len + 1ULL;
  return 1u;
}

/* Enqueue every `Name` in a Lean `List Name` (bounded <= 256) into `vis`. */
u32 lk_ro_enqueue_name_list(u64 nms, u64 *vis, u64 vis_cap, u64 *vis_len_out) {
  u32 steps = 0u;
  while (steps < 256u) {
    if (nms == LK_H_LIST_NIL) {
      return 1u;
    }
    if (lk_ro_is_ptr(nms) == 0u) {
      return 0u;
    }
    if (lk_ro_obj_tag(nms) != LK_H_LIST_CONS) {
      return 0u;
    }
    if (lk_ro_vis_enqueue(vis, vis_cap, vis_len_out, lk_ro_ctor_get(nms, 0u)) == 0u) {
      return 0u;
    }
    nms = lk_ro_ctor_get(nms, 1u);
    steps = steps + 1u;
  }
  if (nms == LK_H_LIST_NIL) {
    return 1u;
  }
  return 0u;
}

/* Enqueue every `RecursorRule.ctor` (obj 0) in `rules` (bounded <= 256) into `vis`. */
u32 lk_ro_enqueue_rec_ctors(u64 rules, u64 *vis, u64 vis_cap, u64 *vis_len_out) {
  u32 steps = 0u;
  while (steps < 256u) {
    if (rules == LK_H_LIST_NIL) {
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
    if (lk_ro_vis_enqueue(vis, vis_cap, vis_len_out, lk_ro_ctor_get(rr, 0u)) == 0u) {
      return 0u;
    }
    rules = lk_ro_ctor_get(rules, 1u);
    steps = steps + 1u;
  }
  if (rules == LK_H_LIST_NIL) {
    return 1u;
  }
  return 0u;
}

/* Enqueue direct constant-name metadata dependencies of a validated `ConstantInfo`:
 * - inductInfo (5): `InductiveVal.all` (obj 3) and `InductiveVal.ctors` (obj 4)
 * - ctorInfo (6): `ConstructorVal.induct` (obj 1)
 * - recInfo (7): `RecursorVal.all` (obj 1) and `RecursorVal.rules[].ctor` (obj 0 of each rule) */
u32 lk_ro_enqueue_cinfo_names(u64 ci_o, u64 *vis, u64 vis_cap, u64 *vis_len_out) {
  u32 tag = lk_ro_obj_tag(ci_o);
  u64 v = lk_ro_ctor_get(ci_o, 0u);
  if (tag == LK_CINFO_INDUCT) {
    if (lk_ro_enqueue_name_list(lk_ro_ctor_get(v, 3u), vis, vis_cap, vis_len_out) == 0u) {
      return 0u;
    }
    return lk_ro_enqueue_name_list(lk_ro_ctor_get(v, 4u), vis, vis_cap, vis_len_out);
  }
  if (tag == LK_CINFO_CTOR) {
    return lk_ro_vis_enqueue(vis, vis_cap, vis_len_out, lk_ro_ctor_get(v, 1u));
  }
  if (tag == LK_CINFO_REC) {
    if (lk_ro_enqueue_name_list(lk_ro_ctor_get(v, 1u), vis, vis_cap, vis_len_out) == 0u) {
      return 0u;
    }
    return lk_ro_enqueue_rec_ctors(lk_ro_ctor_get(v, 6u), vis, vis_cap, vis_len_out);
  }
  return 1u;
}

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

/* Drain `sc->expr_stk[0..sc->expr_sp-1]`, structurally verifying every popped node:
 * - tracks binder depth (`depth` + tagged pop marker `1ULL` on `expr_stk`) so loose `bvar`s are
 *   rejected even with forged `Expr.Data = 0` (TCB-P0-2 / P1-1),
 * - structurally walks `Level`s in `Sort` and `Const` (using `sc->wl.pairs`), rejecting
 *   `Level.mvar` unconditionally (and `Level.param` when bit 43 of `data_mask` is set) without
 *   trusting cached `Level.Data = 0`,
 * - rejects `fvar`/`mvar` and dirty `Expr.Data` flags, and enqueues all referenced constant
 *   names (`Expr.const.declName` and `Expr.proj.typeName`) into `sc->vis_buf`.
 * Signals success via `sc->expr_sp == 0ULL` (failure via `1ULL`) and returns updated `steps`. */
u64 lk_ro_scan_expr_stk(LkProofGateScratch *sc, u64 data_mask, u64 steps) {
  u64 *stk = sc->expr_stk;
  u64 expr_cap = sc->expr_cap;
  u64 sp = sc->expr_sp;
  u64 *vis = sc->vis_buf;
  u64 vis_cap = sc->vis_cap;
  u64 max_steps = sc->max_steps;
  u64 *lvl_stk = sc->wl.pairs;
  u64 lvl_cap = sc->wl.cap_pairs;
  u64 depth = 0ULL;
  sc->expr_sp = 1ULL;
  if ((u64)lvl_stk == 0ULL) {
    return steps;
  }
  if (lvl_cap == 0ULL) {
    return steps;
  }
  while (sp > 0ULL) {
    if (steps >= max_steps) {
      return steps;
    }
    steps = steps + 1ULL;
    sp = sp - 1ULL;
    u64 e = stk[sp];
    if (e == 1ULL) {
      if (depth == 0ULL) {
        return steps;
      }
      depth = depth - 1ULL;
      continue;
    }
    if (lk_ro_is_ptr(e) == 0u) {
      return steps;
    }
    u32 tag = lk_ro_obj_tag(e);
    if (tag > LK_H_EXPR_PROJ) {
      return steps;
    }
    if ((lk_ro_expr_data(e) & data_mask) != 0ULL) {
      return steps;
    }
    if (tag == LK_H_EXPR_BVAR) {
      u64 idx_o = lk_ro_ctor_get(e, 0u);
      if ((idx_o & 1ULL) == 0ULL) {
        return steps;
      }
      if ((idx_o >> 1ULL) >= depth) {
        return steps;
      }
      continue;
    }
    if (tag == LK_H_EXPR_LIT) {
      continue;
    }
    if (tag == LK_H_EXPR_FVAR) {
      return steps;
    }
    if (tag == LK_H_EXPR_MVAR) {
      return steps;
    }
    if (tag == LK_H_EXPR_SORT || tag == LK_H_EXPR_CONST) {
      u64 lsp = 0ULL;
      if (tag == LK_H_EXPR_SORT) {
        lvl_stk[0ULL] = lk_ro_ctor_get(e, 0u);
        lsp = 1ULL;
      } else {
        if (lk_ro_vis_enqueue(vis, vis_cap, &sc->vis_len, lk_ro_ctor_get(e, 0u)) == 0u) {
          return steps;
        }
        u64 us = lk_ro_ctor_get(e, 1u);
        while (us != LK_H_LIST_NIL) {
          if (steps >= max_steps) {
            return steps;
          }
          steps = steps + 1ULL;
          if (lk_ro_is_ptr(us) == 0u) {
            return steps;
          }
          if (lk_ro_obj_tag(us) != LK_H_LIST_CONS) {
            return steps;
          }
          if (lsp >= lvl_cap) {
            return steps;
          }
          lvl_stk[lsp] = lk_ro_ctor_get(us, 0u);
          lsp = lsp + 1ULL;
          us = lk_ro_ctor_get(us, 1u);
        }
      }
      while (lsp > 0ULL) {
        if (steps >= max_steps) {
          return steps;
        }
        steps = steps + 1ULL;
        lsp = lsp - 1ULL;
        u64 lv = lvl_stk[lsp];
        if (lv == 1ULL) {
          continue;
        }
        if (lk_ro_is_ptr(lv) == 0u) {
          return steps;
        }
        u32 lt = lk_ro_obj_tag(lv);
        if (lt == LK_H_LVL_ZERO) {
          continue;
        }
        if (lt == LK_H_LVL_PARAM) {
          if ((data_mask & 0x0000080000000000ULL) != 0ULL) {
            return steps;
          }
          continue;
        }
        if (lt == LK_H_LVL_SUCC) {
          if (lsp >= lvl_cap) {
            return steps;
          }
          lvl_stk[lsp] = lk_ro_ctor_get(lv, 0u);
          lsp = lsp + 1ULL;
          continue;
        }
        if (lt == LK_H_LVL_MAX) {
          if (lvl_cap - lsp < 2ULL) {
            return steps;
          }
          lvl_stk[lsp] = lk_ro_ctor_get(lv, 0u);
          lvl_stk[lsp + 1ULL] = lk_ro_ctor_get(lv, 1u);
          lsp = lsp + 2ULL;
          continue;
        }
        if (lt == LK_H_LVL_IMAX) {
          if (lvl_cap - lsp < 2ULL) {
            return steps;
          }
          lvl_stk[lsp] = lk_ro_ctor_get(lv, 0u);
          lvl_stk[lsp + 1ULL] = lk_ro_ctor_get(lv, 1u);
          lsp = lsp + 2ULL;
          continue;
        }
        return steps;
      }
      continue;
    }
    if (tag == LK_H_EXPR_APP) {
      if (expr_cap - sp < 2ULL) {
        return steps;
      }
      stk[sp] = lk_ro_ctor_get(e, 0u);
      stk[sp + 1ULL] = lk_ro_ctor_get(e, 1u);
      sp = sp + 2ULL;
      continue;
    }
    if (tag == LK_H_EXPR_LAM) {
      if (expr_cap - sp < 3ULL) {
        return steps;
      }
      if (depth == 0xFFFFFFFFFFFFFFFFULL) {
        return steps;
      }
      stk[sp] = lk_ro_ctor_get(e, 1u);
      stk[sp + 1ULL] = 1ULL;
      stk[sp + 2ULL] = lk_ro_ctor_get(e, 2u);
      sp = sp + 3ULL;
      depth = depth + 1ULL;
      continue;
    }
    if (tag == LK_H_EXPR_FORALLE) {
      if (expr_cap - sp < 3ULL) {
        return steps;
      }
      if (depth == 0xFFFFFFFFFFFFFFFFULL) {
        return steps;
      }
      stk[sp] = lk_ro_ctor_get(e, 1u);
      stk[sp + 1ULL] = 1ULL;
      stk[sp + 2ULL] = lk_ro_ctor_get(e, 2u);
      sp = sp + 3ULL;
      depth = depth + 1ULL;
      continue;
    }
    if (tag == LK_H_EXPR_LETE) {
      if (expr_cap - sp < 4ULL) {
        return steps;
      }
      if (depth == 0xFFFFFFFFFFFFFFFFULL) {
        return steps;
      }
      stk[sp] = lk_ro_ctor_get(e, 1u);
      stk[sp + 1ULL] = lk_ro_ctor_get(e, 2u);
      stk[sp + 2ULL] = 1ULL;
      stk[sp + 3ULL] = lk_ro_ctor_get(e, 3u);
      sp = sp + 4ULL;
      depth = depth + 1ULL;
      continue;
    }
    if (tag == LK_H_EXPR_MDATA) {
      if (sp >= expr_cap) {
        return steps;
      }
      stk[sp] = lk_ro_ctor_get(e, 1u);
      sp = sp + 1ULL;
      continue;
    }
    if (tag == LK_H_EXPR_PROJ) {
      if (lk_ro_vis_enqueue(vis, vis_cap, &sc->vis_len, lk_ro_ctor_get(e, 0u)) == 0u) {
        return steps;
      }
      if (sp >= expr_cap) {
        return steps;
      }
      stk[sp] = lk_ro_ctor_get(e, 2u);
      sp = sp + 1ULL;
      continue;
    }
    return steps;
  }
  sc->expr_sp = 0ULL;
  return steps;
}

/* Strictly read-only transitive `<= std3` proof-term gate (0 stackalloc, 0 RC mutation).
 * Phase 1 scans `proof_o` with `LK_EXPR_NO_FVAR_MVAR_LPARAM_MASK` (bits 40..43) into BFS queue
 * `sc->vis_buf`; Phase 2 drains every transitively reachable constant (including `proj.typeName`,
 * `InductiveVal.{all, ctors}`, `ConstructorVal.induct`, `RecursorVal.{all, rules[].ctor}`),
 * rejecting missing constants, unforced thunks, unsafe/partial/opaque decls, non-whitelisted
 * `quotInfo`, non-std3 axioms (on both `cval.name` and key `nm`), `fvar`/`mvar`, and dirty
 * child `Expr.Data` flags. */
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
  stk[0ULL] = proof_o;
  sc->expr_sp = 1ULL;
  sc->vis_len = 0ULL;
  u64 steps = lk_ro_scan_expr_stk(sc, LK_EXPR_NO_FVAR_MVAR_LPARAM_MASK, 0ULL);
  if (sc->expr_sp != 0ULL) {
    return 0u;
  }
  u64 vis_head = 0ULL;
  while (vis_head < sc->vis_len) {
    if (steps >= max_steps) {
      return 0u;
    }
    steps = steps + 1ULL;
    u64 nm = vis[vis_head];
    vis_head = vis_head + 1ULL;
    u64 ci = lk_ro_env_find(env, nm, path_buf, 64ULL);
    if (ci == 0ULL) {
      return 0u;
    }
    if (lk_ro_cinfo_is_safe_decl(ci) == 0u) {
      return 0u;
    }
    u32 ci_tag = lk_ro_obj_tag(ci);
    if (ci_tag == LK_CINFO_AXIOM) {
      if (lk_ro_name_is_std3_axiom(nm) == 0u) {
        return 0u;
      }
    } else if (ci_tag == LK_CINFO_QUOT) {
      if (lk_ro_name_is_std_quot(nm) == 0u) {
        return 0u;
      }
    } else {
      if (lk_ro_name_is_std_quot(nm) != 0u) {
        return 0u;
      }
    }
    if (lk_ro_enqueue_cinfo_names(ci, vis, vis_cap, &sc->vis_len) == 0u) {
      return 0u;
    }
    sc->expr_sp = 0ULL;
    if (lk_ro_push_cinfo_exprs(ci, stk, expr_cap, &sc->expr_sp) == 0u) {
      return 0u;
    }
    u64 v = lk_ro_ctor_get(ci, 0u);
    u64 cval = lk_ro_ctor_get(v, 0u);
    u64 dmask = LK_EXPR_NO_FVAR_MVAR_MASK;
    if (lk_ro_ctor_get(cval, 1u) == LK_H_LIST_NIL) {
      dmask = LK_EXPR_NO_FVAR_MVAR_LPARAM_MASK;
    }
    steps = lk_ro_scan_expr_stk(sc, dmask, steps);
    if (sc->expr_sp != 0ULL) {
      return 0u;
    }
  }
  sc->expr_sp = 0ULL;
  return 1u;
}
"

/-! ### [STD3-CLEAN-CACHE] Read-Only `LkEnv` Clean-Bit Lookup, Leaf-Pruned Gate, & Fast Path -/

lk_hook_c0! lkHookProofGateCache "
#include \"c0_growable_alloc.h\"
#include \"lk_proof_gate.h\"

extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u64 lk_ro_name_hash(u64 n);
extern u32 lk_ro_name_eq(u64 a, u64 b);
extern u32 lk_ro_expr_is_ground(u64 o);
extern u32 lk_ro_expr_eq(u64 a, u64 b, LkHookWorklist *wl);
extern u64 lk_ro_env_find(u64 env, u64 name, u64 *path_buf, u64 path_cap);
extern u32 lk_ro_name_is_std3_axiom(u64 nm_o);
extern u32 lk_ro_name_is_std_quot(u64 nm_o);
extern u32 lk_ro_cinfo_is_safe_decl(u64 ci_o);
extern u32 lk_ro_enqueue_cinfo_names(u64 ci_o, u64 *vis, u64 vis_cap, u64 *vis_len_out);
extern u32 lk_ro_push_cinfo_exprs(u64 ci_o, u64 *stk, u64 cap, u64 *sp_out);
extern u64 lk_ro_scan_expr_stk(LkProofGateScratch *sc, u64 data_mask, u64 steps);
extern u32 lk_ro_check_expr_std3(u64 env, u64 proof_o, LkProofGateScratch *sc);

/* Strictly read-only O(1) lookup of `LK_ENTRY_STD3_CLEAN` on a local `LkEnv *` (`64` B):
 * returns the verified clean `cinfo` pointer iff `upstream_env == 0`, `clean_valid == 1`,
 * and the matching `LK_SLOT_USED` entry has `LK_ENTRY_STD3_CLEAN` set; else `0ULL`. */
u64 lk_ro_env_clean_lookup(u64 lk_env_ptr, u64 nm) {
  if (lk_env_ptr == 0ULL || nm == 0ULL) {
    return 0ULL;
  }
  if (*(u64 *)(lk_env_ptr + 48ULL) != 0ULL) {
    return 0ULL;
  }
  if ((*(u32 *)(lk_env_ptr + 32ULL) & 0x00000100u) == 0u) {
    return 0ULL;
  }
  u64 es = *(u64 *)lk_env_ptr;
  u64 cap = *(u64 *)(lk_env_ptr + 8ULL);
  if (es == 0ULL || cap == 0ULL || (cap & (cap - 1ULL)) != 0ULL) {
    return 0ULL;
  }
  u64 h = lk_ro_name_hash(nm);
  u64 mask = cap - 1ULL;
  u64 idx = h & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 base = es + (idx << 5ULL);
    u64 raw_st = *(u64 *)(base + 24ULL);
    u64 st = raw_st & 3ULL;
    if (st == 0ULL) {
      return 0ULL;
    }
    if (st == 1ULL && *(u64 *)(base + 8ULL) == h) {
      u64 kn = *(u64 *)base;
      if (kn == nm || lk_ro_name_eq(kn, nm) != 0u) {
        if ((raw_st & 0x0000000100000000ULL) != 0ULL) {
          return *(u64 *)(base + 16ULL);
        }
        return 0ULL;
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

/* Strictly read-only cached `<= std3` proof gate:
 * - O(1) top-level `.const c []` fast path when `lk_ro_env_clean_lookup(lk_env_ptr, c) != 0`.
 * - O(|h|) leaf-pruned BFS treating already-clean constants as leaves.
 * - Falls back cleanly to `lk_ro_check_expr_std3` whenever `lk_env_ptr == 0` or `clean_valid == 0`. */
u32 lk_ro_check_expr_std3_cached(
    u64 env, u64 proof_o, LkProofGateScratch *sc, u64 lk_env_ptr) {
  if (lk_env_ptr == 0ULL) {
    return lk_ro_check_expr_std3(env, proof_o, sc);
  }
  if (lk_ro_is_ptr(proof_o) != 0u && lk_ro_expr_is_ground(proof_o) != 0u &&
      lk_ro_obj_tag(proof_o) == LK_H_EXPR_CONST &&
      lk_ro_ctor_get(proof_o, 1u) == LK_H_LIST_NIL &&
      lk_ro_env_clean_lookup(lk_env_ptr, lk_ro_ctor_get(proof_o, 0u)) != 0ULL) {
    return 1u;
  }
  if (lk_ro_is_ptr(env) == 0u || (u64)sc == 0ULL || (u64)sc->expr_stk == 0ULL ||
      sc->expr_cap == 0ULL || (u64)sc->vis_buf == 0ULL || sc->vis_cap == 0ULL ||
      (u64)sc->wl.pairs == 0ULL || sc->wl.cap_pairs < 64ULL) {
    return 0u;
  }
  if (lk_ro_is_ptr(proof_o) == 0u || lk_ro_expr_is_ground(proof_o) == 0u) {
    return 0u;
  }
  u64 *stk = sc->expr_stk;
  u64 expr_cap = sc->expr_cap;
  u64 *vis = sc->vis_buf;
  u64 vis_cap = sc->vis_cap;
  u64 max_steps = sc->max_steps;
  u64 *path_buf = sc->wl.pairs;
  stk[0ULL] = proof_o;
  sc->expr_sp = 1ULL;
  sc->vis_len = 0ULL;
  u64 steps = lk_ro_scan_expr_stk(sc, LK_EXPR_NO_FVAR_MVAR_LPARAM_MASK, 0ULL);
  if (sc->expr_sp != 0ULL) {
    return 0u;
  }
  u64 vis_head = 0ULL;
  while (vis_head < sc->vis_len) {
    if (steps >= max_steps) {
      return 0u;
    }
    steps = steps + 1ULL;
    u64 nm = vis[vis_head];
    vis_head = vis_head + 1ULL;
    if (lk_ro_env_clean_lookup(lk_env_ptr, nm) != 0ULL) {
      continue;
    }
    u64 ci = lk_ro_env_find(env, nm, path_buf, 64ULL);
    if (ci == 0ULL || lk_ro_cinfo_is_safe_decl(ci) == 0u) {
      return 0u;
    }
    u32 ci_tag = lk_ro_obj_tag(ci);
    if (ci_tag == LK_CINFO_AXIOM) {
      if (lk_ro_name_is_std3_axiom(nm) == 0u) {
        return 0u;
      }
    } else if (ci_tag == LK_CINFO_QUOT) {
      if (lk_ro_name_is_std_quot(nm) == 0u) {
        return 0u;
      }
    } else {
      if (lk_ro_name_is_std_quot(nm) != 0u) {
        return 0u;
      }
    }
    if (lk_ro_enqueue_cinfo_names(ci, vis, vis_cap, &sc->vis_len) == 0u) {
      return 0u;
    }
    sc->expr_sp = 0ULL;
    if (lk_ro_push_cinfo_exprs(ci, stk, expr_cap, &sc->expr_sp) == 0u) {
      return 0u;
    }
    u64 v = lk_ro_ctor_get(ci, 0u);
    u64 cval = lk_ro_ctor_get(v, 0u);
    u64 dmask = LK_EXPR_NO_FVAR_MVAR_MASK;
    if (lk_ro_ctor_get(cval, 1u) == LK_H_LIST_NIL) {
      dmask = LK_EXPR_NO_FVAR_MVAR_LPARAM_MASK;
    }
    steps = lk_ro_scan_expr_stk(sc, dmask, steps);
    if (sc->expr_sp != 0ULL) {
      return 0u;
    }
  }
  sc->expr_sp = 0ULL;
  return 1u;
}

/* Strictly read-only O(1) top-level `const`-proof fast path on `LkEnv *`. */
u32 lk_ro_const_proof_fastpath(
    u64 lk_env_ptr, u64 proof_o, u64 expected_ty, LkHookWorklist *wl) {
  if (lk_env_ptr == 0ULL || lk_ro_is_ptr(proof_o) == 0u || expected_ty == 0ULL) {
    return 0u;
  }
  if (lk_ro_obj_tag(proof_o) != LK_H_EXPR_CONST ||
      lk_ro_ctor_get(proof_o, 1u) != LK_H_LIST_NIL) {
    return 0u;
  }
  u64 ci = lk_ro_env_clean_lookup(lk_env_ptr, lk_ro_ctor_get(proof_o, 0u));
  if (lk_ro_is_ptr(ci) == 0u) {
    return 0u;
  }
  u64 v = lk_ro_ctor_get(ci, 0u);
  if (lk_ro_is_ptr(v) == 0u) {
    return 0u;
  }
  u64 cval = lk_ro_ctor_get(v, 0u);
  if (lk_ro_is_ptr(cval) == 0u || lk_ro_ctor_get(cval, 1u) != LK_H_LIST_NIL) {
    return 0u;
  }
  return lk_ro_expr_eq(lk_ro_ctor_get(cval, 2u), expected_ty, wl);
}
"

@[expose] def lkHookProofGate_fns : List Fn :=
  lkHookProofGateCore_fns ++ lkHookProofGateWalk_fns

@[expose] def lkHookProofGateMod : LeanQbe.T.Module :=
  { fns := lkHookEnvMod.fns ++ lkHookProofGate_fns
    externs := []
    exits := [] }

@[expose] def lkHookProofGateCacheMod : LeanQbe.T.Module :=
  { fns := lkHookProofGateMod.fns ++ lkHookProofGateCache_fns
    externs := []
    exits := [] }

end

#guard lkHookProofGateCore_fns.length == 6
#guard lkHookProofGateWalk_fns.length == 8
#guard lkHookProofGate_fns.length == 14
#guard lkHookProofGateCache_fns.length == 3
#guard lkHookProofGateMod.checkAcyclic == true
#guard lkHookProofGateCacheMod.checkAcyclic == true
#guard lkHookProofGate_fns.all (fun f => f.as.length <= 6)
#guard lkHookProofGateCache_fns.all (fun f => f.as.length <= 6)

public section

theorem lkHookProofGateMod_checkAcyclic : lkHookProofGateMod.checkAcyclic = true := by
  t_kernel_rfl

theorem lkHookProofGateCacheMod_checkAcyclic : lkHookProofGateCacheMod.checkAcyclic = true := by
  t_kernel_rfl

theorem lkHookProofGateCache_fns_wf : ∀ f ∈ lkHookProofGateCache_fns, f.Wf := by
  intro f hf
  simp only [lkHookProofGateCache_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact lk_ro_env_clean_lookup_wf
  · exact lk_ro_check_expr_std3_cached_wf
  · exact lk_ro_const_proof_fastpath_wf

theorem lkHookProofGate_fns_wf : ∀ f ∈ lkHookProofGate_fns, f.Wf := by
  intro f hf
  simp only [lkHookProofGate_fns, lkHookProofGateCore_fns, lkHookProofGateWalk_fns,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_ro_str_eq_packed_wf
  · exact lk_ro_name_is_std3_axiom_wf
  · exact lk_ro_std_quot_tag_wf
  · exact lk_ro_name_is_std_quot_wf
  · exact lk_ro_cinfo_is_safe_decl_wf
  · exact lk_ro_vis_contains_wf
  · exact lk_ro_vis_enqueue_wf
  · exact lk_ro_enqueue_name_list_wf
  · exact lk_ro_enqueue_rec_ctors_wf
  · exact lk_ro_enqueue_cinfo_names_wf
  · exact lk_ro_push_rec_rules_wf
  · exact lk_ro_push_cinfo_exprs_wf
  · exact lk_ro_scan_expr_stk_wf
  · exact lk_ro_check_expr_std3_wf

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
