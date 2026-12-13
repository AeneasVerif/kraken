/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
meta import Lean
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Shared Linear-Time C0 `LQBA` Validate & `sfiWrap` Materializer (`Accel/SfiWrapC0/Program`)

Architecture-free (`0` ISA imports, `0` externs, `0` `stackalloc`, every function `<= 6` args,
acyclic callees-first) shared Extended C0 front-end for both `JitA64/EmitC0` and `JitX64/EmitC0`:
1. **CoreVM-identical wire helpers** (`lqb0_load_le`, `lqb0_store_le`, `lqb0_mem_width`,
   `lqb0_validate_mod`): byte-identical to `CoreVM.Program`, so their `CoreVM.ProofsDecode` WP
   proofs are reused directly without duplication.
2. **Strictly linear `O(total_words)` SFI checker & materializer** (closes Wave 3 P0-2 & Wave 6
   P0-4):
   - `sfi_build_fn_offs`: single `O(num_fns)` pass caching `fnWordOff m0.fns fi` for `O(1)`
     `opCall` callee lookup in `sfi_instr_valid` (eliminating `O(calls * num_fns)` scan).
   - `sfi_build_pc_map`: single `O(code_len)` pass per function caching `pcMap` for `O(1)`
     jump-target remapping in `sfi_wrap_fn` (eliminating `O(jumps * code_len)` scan).
   - `sfi_copy_mod`: `O(total_words)` word copy for already-`ModuleOk` modules (`sfiWrap m0 = m0`).
   - `sfi_materialize_mod(mod_ptr, mod_len, ws, ws_cap_words)`: explicit `ws_cap_words` bounds
     check returning `0` (`WORK_TOO_SMALL`), `1` (4-word `trapMod0` materialized), or `2`
     (`sfiWrap p` materialized, leaving `WsHolds ws' (emitMod progBs)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

run_cmd elabC0Module (some `sfiWrapC0) (forceExpose := true) (emitWf := true) "
u64 lqb0_load_le(const u8 *buf, u64 addr, u64 w) {
  u64 acc = 0ULL;
  u64 i = 0ULL;
  while (i < w) {
    u64 b = (u64)buf[addr + i];
    acc = acc | (b << (i * 8ULL));
    i = i + 1ULL;
  }
  return acc;
}

void lqb0_store_le(u8 *buf, u64 addr, u64 val, u64 w) {
  u64 i = 0ULL;
  while (i < w) {
    u8 b = (u8)((val >> (i * 8ULL)) & 0xFFULL);
    buf[addr + i] = b;
    i = i + 1ULL;
  }
}

u64 lqb0_mem_width(u64 op) {
  if (op == 17ULL || op == 20ULL) { return 1ULL; }
  if (op == 18ULL || op == 21ULL) { return 4ULL; }
  if (op == 19ULL || op == 22ULL) { return 8ULL; }
  return 0ULL;
}

u64 lqb0_validate_mod(const u8 *mod_ptr, u64 mod_len) {
  if (mod_len >= 268435456ULL) { return 0ULL; }
  if ((mod_len & 7ULL) != 0ULL) { return 0ULL; }
  u64 total_words = mod_len >> 3ULL;
  if (total_words < 2ULL) { return 0ULL; }
  u64 w0 = lqb0_load_le(mod_ptr, 0ULL, 8ULL);
  u64 w1 = lqb0_load_le(mod_ptr, 8ULL, 8ULL);
  u64 magic = w0 & 0xFFFFFFFFULL;
  u64 num_fns = w0 >> 32ULL;
  u64 out_len = w1 & 0xFFFFFFFFULL;
  u64 max_depth = w1 >> 32ULL;
  if (magic != 0x4142514CULL) { return 0ULL; }
  if (num_fns == 0ULL) { return 0ULL; }
  if (out_len > 134217728ULL) { return 0ULL; }
  if (max_depth > 256ULL) { return 0ULL; }
  u64 word_idx = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    if (word_idx >= total_words) { return 0ULL; }
    u64 hdr = lqb0_load_le(mod_ptr, word_idx * 8ULL, 8ULL);
    u64 num_args = hdr & 0xFFULL;
    u64 num_regs = (hdr >> 8ULL) & 0xFFULL;
    u64 reserved = (hdr >> 16ULL) & 0xFFFFULL;
    u64 code_len = hdr >> 32ULL;
    if (reserved != 0ULL) { return 0ULL; }
    if (code_len > total_words - (word_idx + 1ULL)) { return 0ULL; }
    if (num_args > num_regs) { return 0ULL; }
    if (fi == 0ULL) {
      if (num_args != 6ULL || num_regs < 6ULL) { return 0ULL; }
    }
    word_idx = word_idx + 1ULL + code_len;
    fi = fi + 1ULL;
  }
  if (word_idx != total_words) { return 0ULL; }
  return 1ULL;
}

void sfi_build_fn_offs(const u8 *mod_ptr, u64 num_fns, u64 *fn_offs) {
  u64 wi = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    fn_offs[fi] = wi;
    u64 hdr = lqb0_load_le(mod_ptr, wi * 8ULL, 8ULL);
    wi = wi + 1ULL + (hdr >> 32ULL);
    fi = fi + 1ULL;
  }
}

u64 sfi_instr_valid(const u8 *mod_ptr, const u64 *fn_offs, u64 num_fns,
                    u64 nr, u64 code_len, u64 w) {
  u64 op = w % 256ULL;
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 s2 = (w >> 24ULL) % 256ULL;
  u64 imm = w >> 32ULL;
  if (op <= 1ULL) {
    if (dst < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op == 2ULL) {
    if (dst < nr && s1 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op <= 16ULL) {
    if (dst < nr && s1 < nr && s2 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op <= 19ULL) {
    if (dst < nr && s1 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op <= 22ULL) {
    if (s1 < nr && s2 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op == 23ULL) {
    if (imm < code_len) { return 1ULL; }
    return 0ULL;
  }
  if (op == 24ULL) {
    if (s1 < nr && imm < code_len) { return 1ULL; }
    return 0ULL;
  }
  if (op == 25ULL) {
    if (dst >= nr) { return 0ULL; }
    if (imm >= num_fns) { return 0ULL; }
    u64 off = fn_offs[imm];
    u64 hdr = lqb0_load_le(mod_ptr, off * 8ULL, 8ULL);
    if (s2 != hdr % 256ULL) { return 0ULL; }
    if (s1 + s2 <= nr) { return 1ULL; }
    return 0ULL;
  }
  if (op == 26ULL || op == 27ULL) {
    if (s1 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op == 28ULL || op == 29ULL) { return 1ULL; }
  return 0ULL;
}

u64 sfi_guard_ok(const u8 *mod_ptr, u64 code_wi, u64 pc, u64 w) {
  u64 op = w % 256ULL;
  if (op >= 17ULL && op <= 22ULL) {
    if (pc == 0ULL) { return 0ULL; }
    u64 prev = lqb0_load_le(mod_ptr, (code_wi + pc - 1ULL) * 8ULL, 8ULL);
    u64 s1 = (w >> 16ULL) % 256ULL;
    u64 wd = lqb0_mem_width(op);
    if (prev == 27ULL + s1 * 65536ULL + wd * 4294967296ULL) { return 1ULL; }
    return 0ULL;
  }
  if (op == 25ULL) {
    if (pc == 0ULL) { return 0ULL; }
    u64 prev = lqb0_load_le(mod_ptr, (code_wi + pc - 1ULL) * 8ULL, 8ULL);
    if (prev == 28ULL) { return 1ULL; }
    return 0ULL;
  }
  return 1ULL;
}

u64 sfi_jump_ok(const u8 *mod_ptr, u64 code_wi, u64 code_len, u64 w) {
  u64 op = w % 256ULL;
  if (op == 23ULL || op == 24ULL) {
    u64 imm = w >> 32ULL;
    if (imm >= code_len) { return 0ULL; }
    u64 tw = lqb0_load_le(mod_ptr, (code_wi + imm) * 8ULL, 8ULL);
    u64 top = tw % 256ULL;
    if ((top >= 17ULL && top <= 22ULL) || top == 25ULL) { return 0ULL; }
    return 1ULL;
  }
  return 1ULL;
}

u64 sfi_module_ok(const u8 *mod_ptr, const u64 *fn_offs, u64 num_fns) {
  u64 wi = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    u64 hdr = lqb0_load_le(mod_ptr, wi * 8ULL, 8ULL);
    u64 nr = (hdr >> 8ULL) % 256ULL;
    u64 cl = hdr >> 32ULL;
    if (cl == 0ULL) { return 0ULL; }
    u64 last = lqb0_load_le(mod_ptr, (wi + cl) * 8ULL, 8ULL);
    u64 lop = last % 256ULL;
    if (lop != 23ULL && lop != 26ULL && lop != 29ULL) { return 0ULL; }
    u64 pc = 0ULL;
    while (pc < cl) {
      u64 w = lqb0_load_le(mod_ptr, (wi + 1ULL + pc) * 8ULL, 8ULL);
      u64 v = sfi_instr_valid(mod_ptr, fn_offs, num_fns, nr, cl, w);
      if (v == 0ULL) { return 0ULL; }
      u64 g = sfi_guard_ok(mod_ptr, wi + 1ULL, pc, w);
      if (g == 0ULL) { return 0ULL; }
      u64 j = sfi_jump_ok(mod_ptr, wi + 1ULL, cl, w);
      if (j == 0ULL) { return 0ULL; }
      pc = pc + 1ULL;
    }
    wi = wi + 1ULL + cl;
    fi = fi + 1ULL;
  }
  return 1ULL;
}

u64 sfi_emit_len(const u8 *mod_ptr, const u64 *fn_offs, u64 num_fns,
                 u64 nr, u64 code_len, u64 w) {
  u64 v = sfi_instr_valid(mod_ptr, fn_offs, num_fns, nr, code_len, w);
  if (v == 0ULL) { return 1ULL; }
  u64 op = w % 256ULL;
  if ((op >= 17ULL && op <= 22ULL) || op == 25ULL) { return 2ULL; }
  return 1ULL;
}

void sfi_build_pc_map(const u8 *mod_ptr, const u64 *fn_offs, u64 num_fns,
                      u64 wi, u64 *pm) {
  u64 hdr = lqb0_load_le(mod_ptr, wi * 8ULL, 8ULL);
  u64 nr = (hdr >> 8ULL) % 256ULL;
  u64 cl = hdr >> 32ULL;
  u64 acc = 0ULL;
  u64 i = 0ULL;
  while (i < cl) {
    pm[i] = acc;
    u64 w = lqb0_load_le(mod_ptr, (wi + 1ULL + i) * 8ULL, 8ULL);
    u64 e = sfi_emit_len(mod_ptr, fn_offs, num_fns, nr, cl, w);
    acc = acc + e;
    i = i + 1ULL;
  }
  pm[cl] = acc;
}

void sfi_copy_mod(const u8 *mod_ptr, u64 total_words, u64 *ws) {
  u64 i = 0ULL;
  while (i < total_words) {
    ws[i] = lqb0_load_le(mod_ptr, i * 8ULL, 8ULL);
    i = i + 1ULL;
  }
}

u64 sfi_wrap_fn(const u8 *mod_ptr, const u64 *fn_offs, const u64 *pm,
                u64 wi, u64 *ws, u64 wo) {
  u64 num_fns = lqb0_load_le(mod_ptr, 0ULL, 8ULL) >> 32ULL;
  u64 hdr = lqb0_load_le(mod_ptr, wi * 8ULL, 8ULL);
  u64 na = hdr % 256ULL;
  u64 nr = (hdr >> 8ULL) % 256ULL;
  u64 cl = hdr >> 32ULL;
  u64 o = wo + 1ULL;
  u64 pc = 0ULL;
  while (pc < cl) {
    u64 w = lqb0_load_le(mod_ptr, (wi + 1ULL + pc) * 8ULL, 8ULL);
    u64 op = w % 256ULL;
    u64 v = sfi_instr_valid(mod_ptr, fn_offs, num_fns, nr, cl, w);
    if (v == 0ULL) {
      ws[o] = 29ULL;
      o = o + 1ULL;
    } else {
      if (op >= 17ULL && op <= 22ULL) {
        u64 s1 = (w >> 16ULL) % 256ULL;
        u64 wd = lqb0_mem_width(op);
        ws[o] = 27ULL + s1 * 65536ULL + wd * 4294967296ULL;
        ws[o + 1ULL] = w;
        o = o + 2ULL;
      } else {
        if (op == 25ULL) {
          ws[o] = 28ULL;
          ws[o + 1ULL] = w;
          o = o + 2ULL;
        } else {
          if (op == 23ULL || op == 24ULL) {
            u64 tgt = pm[w >> 32ULL];
            ws[o] = w % 4294967296ULL + tgt * 4294967296ULL;
            o = o + 1ULL;
          } else {
            ws[o] = w;
            o = o + 1ULL;
          }
        }
      }
    }
    pc = pc + 1ULL;
  }
  ws[o] = 29ULL;
  o = o + 1ULL;
  ws[wo] = na + nr * 256ULL + (o - wo - 1ULL) * 4294967296ULL;
  return o;
}

void sfi_wrap_mod(const u8 *mod_ptr, const u64 *fn_offs, u64 *pm, u64 *ws) {
  u64 w0 = lqb0_load_le(mod_ptr, 0ULL, 8ULL);
  u64 w1 = lqb0_load_le(mod_ptr, 8ULL, 8ULL);
  u64 num_fns = w0 >> 32ULL;
  ws[0] = w0;
  ws[1] = w1;
  u64 wi = 2ULL;
  u64 wo = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    u64 hdr = lqb0_load_le(mod_ptr, wi * 8ULL, 8ULL);
    sfi_build_pc_map(mod_ptr, fn_offs, num_fns, wi, pm);
    wo = sfi_wrap_fn(mod_ptr, fn_offs, pm, wi, ws, wo);
    wi = wi + 1ULL + (hdr >> 32ULL);
    fi = fi + 1ULL;
  }
}

u64 sfi_materialize_mod(const u8 *mod_ptr, u64 mod_len, u64 *ws, u64 ws_cap_words) {
  u64 ok = lqb0_validate_mod(mod_ptr, mod_len);
  if (ok == 0ULL) {
    if (ws_cap_words < 4ULL) { return 0ULL; }
    ws[0] = 0x4142514CULL + 4294967296ULL;
    ws[1] = 0ULL;
    ws[2] = 6ULL + 6ULL * 256ULL + 4294967296ULL;
    ws[3] = 29ULL;
    return 1ULL;
  }
  u64 total_words = mod_len >> 3ULL;
  if (ws_cap_words < 3ULL * total_words) { return 0ULL; }
  u64 w0 = lqb0_load_le(mod_ptr, 0ULL, 8ULL);
  u64 num_fns = w0 >> 32ULL;
  u64 *fn_offs = ws + (2ULL * total_words);
  u64 *pm = fn_offs + num_fns;
  sfi_build_fn_offs(mod_ptr, num_fns, fn_offs);
  u64 mok = sfi_module_ok(mod_ptr, fn_offs, num_fns);
  if (mok != 0ULL) {
    sfi_copy_mod(mod_ptr, total_words, ws);
  } else {
    sfi_wrap_mod(mod_ptr, fn_offs, pm, ws);
  }
  return 2ULL;
}
"

end

#guard sfiWrapC0_fns.length == 15
#guard sfiWrapC0_module.checkAcyclic == true
#guard sfiWrapC0_module.fns.all (fun f => f.as.length <= 6)

end LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0
