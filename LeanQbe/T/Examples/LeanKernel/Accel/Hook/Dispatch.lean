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
# Read-Only Trigger Recognition, Dispatch, & SFI `LQB0` Runner (`Accel/Hook/Dispatch`)

Implements the strictly read-only upstream kernel hook entrypoint (`0` `lk_inc`, `0` `lk_dec`,
`0` heap mutation on `env` / `expr`, `0` externs, `0` exits, `0` stackalloc, `m_rc == 0`
persistent-safe):
1. `lk_ro_extract_nat_lit` & `lk_ro_recognize_trigger`:
   - Enforces cache-invariant ground check `(Expr.Data & LK_EXPR_NON_GROUND_MASK) == 0ULL`.
   - Recognizes exact 4-argument `evalFuelFree prog inBuf scrLen proof` (proof-irrelevant: never
     reduces/inspects `proof`) and `runSafeLqb0 prog inBuf scrLen fuel` trigger applications.
2. `lk_hook_prepare_ro`:
   - Pluggable verified runner frontend: checks trigger + `EnvPinned`, leaving dispatch to any
     verified runner (`CoreVM` `LK-M1`, Option J-A JIT `LK-M2`, or built-in `lk_lqb0_run_buf`).
3. `lk_lqb0_run_buf` & `lk_hook_eval_ro`:
   - Self-contained `0`-extern SFI-safe `LQB0` bytecode interpreter (all `30` opcodes `0..29`
     matching `Accel.InterpSpec.stepInstr` bit-for-bit) + end-to-end read-only hook writing
     plain C `LkHookOut` + caller `u8 *out_buf` (NEVER returning a `C0MultiHeap` `lean_object*`
     to upstream Lean!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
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
extern u32 lk_ro_sized_bytes_copy(u64 o, u8 *dst, u64 cap, u64 *out_len);
extern u32 lk_ro_sized_words_copy(u64 o, u64 *dst, u64 cap_words, u64 *out_words);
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

/* Strictly read-only trigger recognition for `evalFuelFree` and `runSafeLqb0`. */
u32 lk_ro_recognize_trigger(u64 expr_o, u64 eff_name, u64 rsl_name, LkHookTrigger *out) {
  if ((u64)out == 0ULL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  out->kind = LK_TRIG_NONE;
  out->prog_nat = 0ULL;
  out->inbuf_nat = 0ULL;
  out->scr_len = 0ULL;
  out->fuel = 0ULL;
  out->proof_arg = 0ULL;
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
  u32 kind = LK_TRIG_NONE;
  if (eff_name != 0ULL && lk_ro_name_eq(hname, eff_name) != 0u) {
    kind = LK_TRIG_EVAL_FUEL_FREE;
  } else if (rsl_name != 0ULL && lk_ro_name_eq(hname, rsl_name) != 0u) {
    kind = LK_TRIG_RUN_SAFE_LQB0;
  } else {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u64 prog_nat = 0ULL;
  u64 inbuf_nat = 0ULL;
  u64 scr_nat = 0ULL;
  if (lk_ro_extract_nat_lit(a0, &prog_nat) == 0u ||
      lk_ro_extract_nat_lit(a1, &inbuf_nat) == 0u ||
      lk_ro_extract_nat_lit(a2, &scr_nat) == 0u) {
    return LK_HOOK_ERR_BAD_NAT;
  }
  u64 scr_len = 0ULL;
  if (lk_ro_nat_to_u64(scr_nat, &scr_len) == 0u || scr_len > LK_LQB0_MAX_ARENA_LEN) {
    return LK_HOOK_ERR_BAD_NAT;
  }
  u64 fuel = 0ULL;
  u64 proof_arg = 0ULL;
  if (kind == LK_TRIG_RUN_SAFE_LQB0) {
    u64 fuel_nat = 0ULL;
    if (lk_ro_extract_nat_lit(a3, &fuel_nat) == 0u) {
      return LK_HOOK_ERR_BAD_NAT;
    }
    if (lk_ro_nat_to_u64(fuel_nat, &fuel) == 0u) {
      return LK_HOOK_ERR_BAD_NAT;
    }
  } else {
    proof_arg = a3;
  }
  out->kind = kind;
  out->prog_nat = prog_nat;
  out->inbuf_nat = inbuf_nat;
  out->scr_len = scr_len;
  out->fuel = fuel;
  out->proof_arg = proof_arg;
  return LK_HOOK_ERR_OK;
}

/* Pluggable verified-runner frontend: checks trigger + EnvPinned strictly read-only. */
u32 lk_hook_prepare_ro(
    u64 env, u64 expr_o, LkHookConfig *cfg, LkHookWorklist *wl, LkHookTrigger *trig) {
  if ((u64)cfg == 0ULL || (u64)wl == 0ULL || (u64)trig == 0ULL) {
    return LK_HOOK_ERR_NOT_TRIGGER;
  }
  u32 rc = lk_ro_recognize_trigger(expr_o, cfg->eval_fuel_free_name,
    cfg->run_safe_lqb0_name, trig);
  if (rc != LK_HOOK_ERR_OK) {
    return rc;
  }
  if (lk_ro_verify_env_pinned(env, cfg->pins, cfg->num_pins, wl) == 0u) {
    trig->kind = LK_TRIG_NONE;
    return LK_HOOK_ERR_ENV_UNPINNED;
  }
  return LK_HOOK_ERR_OK;
}

u64 lk_lqb0_eval_binop(u32 op, u64 a, u64 b) {
  if (op == 3u) {
    return a + b;
  }
  if (op == 4u) {
    return a - b;
  }
  if (op == 5u) {
    return a * b;
  }
  if (op == 6u) {
    return (b == 0ULL) ? 0ULL : (a / b);
  }
  if (op == 7u) {
    return (b == 0ULL) ? a : (a % b);
  }
  if (op == 8u) {
    return a & b;
  }
  if (op == 9u) {
    return a | b;
  }
  if (op == 10u) {
    return a ^ b;
  }
  if (op == 11u) {
    return a << (b & 63ULL);
  }
  if (op == 12u) {
    return a >> (b & 63ULL);
  }
  if (op == 13u) {
    u64 sh = b & 63ULL;
    if (sh == 0ULL || a < 0x8000000000000000ULL) {
      return a >> sh;
    }
    return (a >> sh) | (0ULL - (1ULL << (64ULL - sh)));
  }
  if (op == 14u) {
    return (a == b) ? 1ULL : 0ULL;
  }
  if (op == 15u) {
    return (a < b) ? 1ULL : 0ULL;
  }
  if (op == 16u) {
    u64 sa = a ^ 0x8000000000000000ULL;
    u64 sb = b ^ 0x8000000000000000ULL;
    return (sa < sb) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 lk_lqb0_load_le(u8 *mem, u64 addr, u64 width) {
  u64 acc = 0ULL;
  u64 i = 0ULL;
  while (i < width) {
    acc = acc | (((u64)mem[addr + i]) << (i << 3ULL));
    i = i + 1ULL;
  }
  return acc;
}

void lk_lqb0_store_le(u8 *mem, u64 addr, u64 val, u64 width) {
  u64 i = 0ULL;
  while (i < width) {
    mem[addr + i] = (u8)((val >> (i << 3ULL)) & 255ULL);
    i = i + 1ULL;
  }
}

/* Locate function index `target_fn` inside validated LQB0 word buffer. */
u32 lk_lqb0_find_fn(
    u64 *words, u64 nwords, u64 target_fn, u64 *out_code_off, u64 *out_meta) {
  u64 num_fns = words[0ULL] >> 32ULL;
  if (target_fn >= num_fns) {
    return 0u;
  }
  u64 pos = 2ULL;
  u64 i = 0ULL;
  while (i < num_fns) {
    if (pos >= nwords) {
      return 0u;
    }
    u64 hdr = words[pos];
    u64 clen = hdr >> 32ULL;
    if (clen > nwords - (pos + 1ULL)) {
      return 0u;
    }
    if (i == target_fn) {
      *out_code_off = pos + 1ULL;
      *out_meta = hdr;
      return 1u;
    }
    pos = pos + 1ULL + clen;
    i = i + 1ULL;
  }
  return 0u;
}
"

lk_hook_c0! lkHookDispatchRun "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern u32 lk_ro_sized_bytes_copy(u64 o, u8 *dst, u64 cap, u64 *out_len);
extern u32 lk_ro_sized_words_copy(u64 o, u64 *dst, u64 cap_words, u64 *out_words);
extern u32 lk_hook_prepare_ro(
    u64 env, u64 expr_o, LkHookConfig *cfg, LkHookWorklist *wl, LkHookTrigger *out_trig);
extern u64 lk_lqb0_eval_binop(u32 op, u64 a, u64 b);
extern u64 lk_lqb0_load_le(u8 *mem, u64 addr, u64 width);
extern void lk_lqb0_store_le(u8 *mem, u64 addr, u64 val, u64 width);
extern u32 lk_lqb0_find_fn(
    u64 *words, u64 nwords, u64 target_fn, u64 *out_code_off, u64 *out_meta);

/* Self-contained SFI-safe LQB0 runner over caller scratch (matches InterpSpec bit-for-bit). */
u32 lk_lqb0_run_buf(LkLqb0Scratch *sc, LkHookOut *out_st) {
  if ((u64)sc == 0ULL || (u64)out_st == 0ULL || (u64)sc->prog_words == 0ULL ||
      (u64)sc->arena == 0ULL || (u64)sc->reg_stack == 0ULL || (u64)sc->frame_stack == 0ULL) {
    return LK_HOOK_ERR_BAD_PROG;
  }
  u64 *words = sc->prog_words;
  u64 nwords = sc->prog_len;
  u64 in_len = sc->in_len;
  u64 scr_len = sc->scr_len;
  u64 fuel = sc->fuel;
  if (nwords < 2ULL || nwords > sc->prog_cap_words) {
    return LK_HOOK_ERR_BAD_PROG;
  }
  u64 w0 = words[0ULL];
  u64 w1 = words[1ULL];
  if ((u32)(w0 & 0xFFFFFFFFULL) != LK_LQB0_MAGIC) {
    return LK_HOOK_ERR_BAD_PROG;
  }
  u64 num_fns = w0 >> 32ULL;
  u64 out_len = w1 & 0xFFFFFFFFULL;
  u64 max_depth = w1 >> 32ULL;
  if (num_fns == 0ULL || out_len > LK_LQB0_MAX_BUF_LEN || max_depth > LK_LQB0_MAX_DEPTH) {
    return LK_HOOK_ERR_BAD_PROG;
  }
  if (in_len > LK_LQB0_MAX_BUF_LEN || scr_len > LK_LQB0_MAX_ARENA_LEN) {
    return LK_HOOK_ERR_BUF_OVERFLOW;
  }
  u64 arena_len = in_len + out_len + scr_len;
  if (arena_len > LK_LQB0_MAX_ARENA_LEN || arena_len > sc->arena_cap) {
    return LK_HOOK_ERR_BUF_OVERFLOW;
  }
  /* Validate every function header & exact word count (`endIdx == nwords`). */
  u64 pos = 2ULL;
  u64 fi = 0ULL;
  u64 fn0_off = 0ULL;
  u64 fn0_meta = 0ULL;
  while (fi < num_fns) {
    if (pos >= nwords) {
      return LK_HOOK_ERR_BAD_PROG;
    }
    u64 hdr = words[pos];
    u64 nargs = hdr & 255ULL;
    u64 nregs = (hdr >> 8ULL) & 255ULL;
    u64 rsvd = (hdr >> 16ULL) & 65535ULL;
    u64 clen = hdr >> 32ULL;
    if (rsvd != 0ULL || nargs > nregs || nregs > LK_LQB0_MAX_REGS ||
        clen > nwords - (pos + 1ULL)) {
      return LK_HOOK_ERR_BAD_PROG;
    }
    if (fi == 0ULL) {
      if (nargs != LK_LQB0_ABI_NUM_ARGS) {
        return LK_HOOK_ERR_BAD_PROG;
      }
      fn0_off = pos + 1ULL;
      fn0_meta = hdr;
    }
    pos = pos + 1ULL + clen;
    fi = fi + 1ULL;
  }
  if (pos != nwords) {
    return LK_HOOK_ERR_BAD_PROG;
  }
  /* Zero output + scratch regions (`arena[0..in_len)` holds input bytes). */
  u64 zi = in_len;
  while (zi < arena_len) {
    sc->arena[zi] = 0u;
    zi = zi + 1ULL;
  }
  u64 cur_fn = 0ULL;
  u64 cur_off = fn0_off;
  u64 cur_nregs = (fn0_meta >> 8ULL) & 255ULL;
  u64 cur_clen = fn0_meta >> 32ULL;
  u64 pc = 0ULL;
  u64 reg_base = 0ULL;
  if (cur_nregs > sc->reg_cap) {
    return LK_HOOK_ERR_BUF_OVERFLOW;
  }
  u64 ri = 0ULL;
  while (ri < cur_nregs) {
    sc->reg_stack[ri] = 0ULL;
    ri = ri + 1ULL;
  }
  sc->reg_stack[0ULL] = 0ULL;
  sc->reg_stack[1ULL] = in_len;
  sc->reg_stack[2ULL] = in_len;
  sc->reg_stack[3ULL] = out_len;
  sc->reg_stack[4ULL] = in_len + out_len;
  sc->reg_stack[5ULL] = scr_len;
  u64 sp_frames = 0ULL;
  u64 rem_depth = max_depth;
  u64 rem_fuel = fuel;
  while (rem_fuel > 0ULL) {
    rem_fuel = rem_fuel - 1ULL;
    if (pc >= cur_clen) {
      return LK_HOOK_ERR_RUNNER_FAIL;
    }
    u64 ins = words[cur_off + pc];
    u32 op = (u32)(ins & 255ULL);
    u64 dst = (ins >> 8ULL) & 255ULL;
    u64 s1 = (ins >> 16ULL) & 255ULL;
    u64 s2 = (ins >> 24ULL) & 255ULL;
    u64 imm = ins >> 32ULL;
    if (op == 0u) {
      if (dst >= cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      sc->reg_stack[reg_base + dst] = imm;
      pc = pc + 1ULL;
    } else if (op == 1u) {
      if (dst >= cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 lo = sc->reg_stack[reg_base + dst] & 0xFFFFFFFFULL;
      sc->reg_stack[reg_base + dst] = lo | (imm << 32ULL);
      pc = pc + 1ULL;
    } else if (op == 2u) {
      if (dst >= cur_nregs || s1 >= cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      sc->reg_stack[reg_base + dst] = sc->reg_stack[reg_base + s1];
      pc = pc + 1ULL;
    } else if (op >= 3u && op <= 16u) {
      if (dst >= cur_nregs || s1 >= cur_nregs || s2 >= cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 va = sc->reg_stack[reg_base + s1];
      u64 vb = sc->reg_stack[reg_base + s2];
      sc->reg_stack[reg_base + dst] = lk_lqb0_eval_binop(op, va, vb);
      pc = pc + 1ULL;
    } else if (op >= 17u && op <= 19u) {
      u64 w = (op == 17u) ? 1ULL : ((op == 18u) ? 4ULL : 8ULL);
      if (dst >= cur_nregs || s1 >= cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 addr = sc->reg_stack[reg_base + s1];
      if (addr > arena_len || w > arena_len - addr) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      sc->reg_stack[reg_base + dst] = lk_lqb0_load_le(sc->arena, addr, w);
      pc = pc + 1ULL;
    } else if (op >= 20u && op <= 22u) {
      u64 w = (op == 20u) ? 1ULL : ((op == 21u) ? 4ULL : 8ULL);
      if (s1 >= cur_nregs || s2 >= cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 addr = sc->reg_stack[reg_base + s1];
      u64 val = sc->reg_stack[reg_base + s2];
      if (addr > arena_len || w > arena_len - addr) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      lk_lqb0_store_le(sc->arena, addr, val, w);
      pc = pc + 1ULL;
    } else if (op == 23u) {
      if (imm >= cur_clen) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      pc = imm;
    } else if (op == 24u) {
      if (s1 >= cur_nregs || imm >= cur_clen) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      pc = (sc->reg_stack[reg_base + s1] == 0ULL) ? (pc + 1ULL) : imm;
    } else if (op == 25u) {
      if (dst >= cur_nregs || rem_depth == 0ULL || (sp_frames + 1ULL) * 4ULL > sc->frame_cap) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 c_off = 0ULL;
      u64 c_meta = 0ULL;
      if (lk_lqb0_find_fn(words, nwords, imm, &c_off, &c_meta) == 0u) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 c_nargs = c_meta & 255ULL;
      u64 c_nregs = (c_meta >> 8ULL) & 255ULL;
      u64 c_clen = c_meta >> 32ULL;
      if (s2 != c_nargs || s1 + s2 > cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 new_base = reg_base + cur_nregs;
      if (new_base + c_nregs > sc->reg_cap) {
        return LK_HOOK_ERR_BUF_OVERFLOW;
      }
      u64 ai = 0ULL;
      while (ai < c_nargs) {
        sc->reg_stack[new_base + ai] = sc->reg_stack[reg_base + s1 + ai];
        ai = ai + 1ULL;
      }
      while (ai < c_nregs) {
        sc->reg_stack[new_base + ai] = 0ULL;
        ai = ai + 1ULL;
      }
      u64 fpos = sp_frames << 2ULL;
      sc->frame_stack[fpos] = cur_fn;
      sc->frame_stack[fpos + 1ULL] = pc + 1ULL;
      sc->frame_stack[fpos + 2ULL] = dst;
      sc->frame_stack[fpos + 3ULL] = reg_base;
      sp_frames = sp_frames + 1ULL;
      rem_depth = rem_depth - 1ULL;
      cur_fn = imm;
      cur_off = c_off;
      cur_nregs = c_nregs;
      cur_clen = c_clen;
      reg_base = new_base;
      pc = 0ULL;
    } else if (op == 26u) {
      if (s1 >= cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 rv = sc->reg_stack[reg_base + s1];
      if (sp_frames == 0ULL) {
        out_st->rc = rv;
        out_st->out_len = out_len;
        return LK_HOOK_ERR_OK;
      }
      sp_frames = sp_frames - 1ULL;
      rem_depth = rem_depth + 1ULL;
      u64 fpos = sp_frames << 2ULL;
      u64 p_fn = sc->frame_stack[fpos];
      u64 p_pc = sc->frame_stack[fpos + 1ULL];
      u64 p_dst = sc->frame_stack[fpos + 2ULL];
      u64 p_base = sc->frame_stack[fpos + 3ULL];
      u64 p_off = 0ULL;
      u64 p_meta = 0ULL;
      if (lk_lqb0_find_fn(words, nwords, p_fn, &p_off, &p_meta) == 0u) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      cur_fn = p_fn;
      cur_off = p_off;
      cur_nregs = (p_meta >> 8ULL) & 255ULL;
      cur_clen = p_meta >> 32ULL;
      reg_base = p_base;
      sc->reg_stack[reg_base + p_dst] = rv;
      pc = p_pc;
    } else if (op == 27u) {
      if (s1 >= cur_nregs) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      u64 addr = sc->reg_stack[reg_base + s1];
      if (addr > arena_len || imm > arena_len - addr) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      pc = pc + 1ULL;
    } else if (op == 28u) {
      if (rem_depth == 0ULL) {
        return LK_HOOK_ERR_RUNNER_FAIL;
      }
      pc = pc + 1ULL;
    } else {
      return LK_HOOK_ERR_RUNNER_FAIL;
    }
  }
  return LK_HOOK_ERR_RUNNER_FAIL;
}

/* End-to-end strictly read-only upstream hook:
 * - Zero writes to `env`, `expr_o`, or `cfg->pins`.
 * - Writes plain C `LkHookOut` + caller `sc->arena[0..out_len)` (NEVER allocates a C0MultiHeap
 *   lean_object* for upstream Lean). */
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
  u64 nwords = 0ULL;
  if (lk_ro_sized_words_copy(sc->trig.prog_nat, sc->prog_words,
        sc->prog_cap_words, &nwords) == 0u) {
    out_st->err_code = LK_HOOK_ERR_BAD_PROG;
    return 0u;
  }
  u64 in_len = 0ULL;
  if (lk_ro_sized_bytes_copy(sc->trig.inbuf_nat, sc->arena, sc->arena_cap, &in_len) == 0u) {
    out_st->err_code = LK_HOOK_ERR_BUF_OVERFLOW;
    return 0u;
  }
  sc->prog_len = nwords;
  sc->in_len = in_len;
  sc->scr_len = sc->trig.scr_len;
  sc->fuel = (sc->trig.kind == LK_TRIG_RUN_SAFE_LQB0) ? sc->trig.fuel : cfg->default_fuel;
  u32 run_err = lk_lqb0_run_buf(sc, out_st);
  if (run_err != LK_HOOK_ERR_OK) {
    out_st->err_code = run_err;
    return 0u;
  }
  /* Slide output slice `arena[in_len .. in_len + out_len)` to `arena[0 .. out_len)` for caller. */
  u64 out_len = out_st->out_len;
  u64 i = 0ULL;
  while (i < out_len) {
    sc->arena[i] = sc->arena[in_len + i];
    i = i + 1ULL;
  }
  out_st->ok = 1u;
  out_st->err_code = LK_HOOK_ERR_OK;
  return 1u;
}
"

@[expose] def lkHookDispatch_fns : List Fn :=
  lkHookDispatchTrigger_fns ++ lkHookDispatchRun_fns

@[expose] def lkHookDispatchMod : LeanQbe.T.Module :=
  { fns := lkHookEnvMod.fns ++ lkHookDispatch_fns, externs := [], exits := [] }

@[expose] def lkHookFullMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkHookDispatchMod.fns ++ lkHookC0Marshal_fns
    externs := []
    exits := [] }

end

#guard lkHookDispatch_fns.length == 9
#guard lkHookDispatchMod.checkAcyclic == true
#guard lkHookFullMod.checkAcyclic == true
#guard lkHookDispatch_fns.all (fun f => f.as.length <= 6)

public section

theorem lkHookDispatchMod_checkAcyclic : lkHookDispatchMod.checkAcyclic = true := by t_kernel_rfl

theorem lkHookFullMod_checkAcyclic : lkHookFullMod.checkAcyclic = true := by t_kernel_rfl

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
