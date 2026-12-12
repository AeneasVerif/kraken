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
# Verified C0 `LQBA -> AArch64` Byte Emitter (`JitA64.EmitC0`)

Architecture-free (`0` ISA imports, `0` externs, `0` `stackalloc`, acyclic callees-first) Extended
C0 implementation of `JitA64.Lower.jitCompileLqb0`, proved byte-for-byte equal to it in
`EmitC0Cert`:

1. **Decode \& validate** (`lqb0_load_le`, `lqb0_validate_mod`, `lqb0_find_fn`,
   `lqb0_mem_width`, byte-identical to `CoreVM.Program`, so their `CoreVM` WP proofs are reused).
2. **`sfiWrap` phase** (`jea_instr_valid` .. `jea_wrap_mod`): materializes the `LQBA` words of
   `sfiWrap p` (or `trapMod0` for malformed modules) into the caller-provided `u64` scratch buffer.
3. **Emit phase** (`jea_arm_len` .. `jea_emit_fns`): lowers the materialized module into
   little-endian AArch64 instruction words exactly as `lowerMod`, using pre-encoded constant words
   plus `+`/`*` field insertion (no ISA semantics needed in the proofs).
4. **Entry** `jita64_emit(mod_ptr, mod_len, out_ptr, out_cap, ws_ptr) -> nbytes` returns the number
   of emitted bytes, or `0` if `jitCompileLqb0` fails (more than `2^25` instructions) or the output
   does not fit in `out_cap` bytes.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

run_cmd elabC0Module (some `jitA64Emit) (forceExpose := true) (emitWf := true) "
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

u64 lqb0_find_fn(const u8 *mod_ptr, u64 target_idx) {
  u64 word_idx = 2ULL;
  u64 fi = 0ULL;
  while (fi < target_idx) {
    u64 hdr = lqb0_load_le(mod_ptr, word_idx * 8ULL, 8ULL);
    u64 code_len = hdr >> 32ULL;
    word_idx = word_idx + 1ULL + code_len;
    fi = fi + 1ULL;
  }
  return word_idx;
}

u64 jea_instr_valid(const u8 *mod_ptr, u64 num_fns, u64 nr, u64 code_len, u64 w) {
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
    u64 off = lqb0_find_fn(mod_ptr, imm);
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

u64 jea_guard_ok(const u8 *mod_ptr, u64 code_wi, u64 pc, u64 w) {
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

u64 jea_jump_ok(const u8 *mod_ptr, u64 code_wi, u64 code_len, u64 w) {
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

u64 jea_module_ok(const u8 *mod_ptr, u64 num_fns) {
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
      u64 v = jea_instr_valid(mod_ptr, num_fns, nr, cl, w);
      if (v == 0ULL) { return 0ULL; }
      u64 g = jea_guard_ok(mod_ptr, wi + 1ULL, pc, w);
      if (g == 0ULL) { return 0ULL; }
      u64 j = jea_jump_ok(mod_ptr, wi + 1ULL, cl, w);
      if (j == 0ULL) { return 0ULL; }
      pc = pc + 1ULL;
    }
    wi = wi + 1ULL + cl;
    fi = fi + 1ULL;
  }
  return 1ULL;
}

u64 jea_emit_len(const u8 *mod_ptr, u64 num_fns, u64 nr, u64 code_len, u64 w) {
  u64 v = jea_instr_valid(mod_ptr, num_fns, nr, code_len, w);
  if (v == 0ULL) { return 1ULL; }
  u64 op = w % 256ULL;
  if ((op >= 17ULL && op <= 22ULL) || op == 25ULL) { return 2ULL; }
  return 1ULL;
}

u64 jea_pc_map(const u8 *mod_ptr, u64 num_fns, u64 nr, u64 code_len, u64 code_wi, u64 k) {
  u64 acc = 0ULL;
  u64 i = 0ULL;
  while (i < k) {
    u64 w = lqb0_load_le(mod_ptr, (code_wi + i) * 8ULL, 8ULL);
    u64 e = jea_emit_len(mod_ptr, num_fns, nr, code_len, w);
    acc = acc + e;
    i = i + 1ULL;
  }
  return acc;
}

u64 jea_wrap_fn(const u8 *mod_ptr, u64 num_fns, u64 wi, u64 *ws, u64 wo, u64 mode) {
  u64 hdr = lqb0_load_le(mod_ptr, wi * 8ULL, 8ULL);
  u64 na = hdr % 256ULL;
  u64 nr = (hdr >> 8ULL) % 256ULL;
  u64 cl = hdr >> 32ULL;
  u64 o = wo + 1ULL;
  u64 pc = 0ULL;
  while (pc < cl) {
    u64 w = lqb0_load_le(mod_ptr, (wi + 1ULL + pc) * 8ULL, 8ULL);
    u64 op = w % 256ULL;
    u64 v = 1ULL;
    if (mode != 0ULL) { v = jea_instr_valid(mod_ptr, num_fns, nr, cl, w); }
    if (v == 0ULL) {
      ws[o] = 29ULL;
      o = o + 1ULL;
    } else {
      if (mode != 0ULL && op >= 17ULL && op <= 22ULL) {
        u64 s1 = (w >> 16ULL) % 256ULL;
        u64 wd = lqb0_mem_width(op);
        ws[o] = 27ULL + s1 * 65536ULL + wd * 4294967296ULL;
        ws[o + 1ULL] = w;
        o = o + 2ULL;
      } else {
        if (mode != 0ULL && op == 25ULL) {
          ws[o] = 28ULL;
          ws[o + 1ULL] = w;
          o = o + 2ULL;
        } else {
          if (mode != 0ULL && (op == 23ULL || op == 24ULL)) {
            u64 pm = jea_pc_map(mod_ptr, num_fns, nr, cl, wi + 1ULL, w >> 32ULL);
            ws[o] = w % 4294967296ULL + pm * 4294967296ULL;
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
  if (mode != 0ULL) {
    ws[o] = 29ULL;
    o = o + 1ULL;
  }
  ws[wo] = na + nr * 256ULL + (o - wo - 1ULL) * 4294967296ULL;
  return o;
}

void jea_wrap_mod(const u8 *mod_ptr, u64 *ws, u64 mode) {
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
    wo = jea_wrap_fn(mod_ptr, num_fns, wi, ws, wo, mode);
    wi = wi + 1ULL + (hdr >> 32ULL);
    fi = fi + 1ULL;
  }
}

u64 jea_arm_len(u64 op) {
  if (op == 0ULL) { return 3ULL; }
  if (op == 1ULL) { return 4ULL; }
  if (op == 2ULL) { return 2ULL; }
  if (op <= 16ULL) {
    if (op == 7ULL || op == 14ULL || op == 15ULL || op == 16ULL) { return 5ULL; }
    return 4ULL;
  }
  if (op <= 22ULL) { return 4ULL; }
  if (op == 23ULL) { return 1ULL; }
  if (op == 24ULL) { return 3ULL; }
  if (op == 25ULL) { return 16ULL; }
  if (op == 26ULL) { return 3ULL; }
  if (op == 27ULL) { return 9ULL; }
  if (op == 28ULL) { return 2ULL; }
  return 1ULL;
}

u64 jea_code_arm_len(const u64 *ws, u64 start, u64 n) {
  u64 acc = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u64 w = ws[start + i];
    u64 l = jea_arm_len(w % 256ULL);
    acc = acc + l;
    i = i + 1ULL;
  }
  return acc;
}

u64 jea_fn_start(const u64 *ws, u64 fidx) {
  u64 wi = 2ULL;
  u64 acc = 42ULL;
  u64 fi = 0ULL;
  while (fi < fidx) {
    u64 cl = ws[wi] >> 32ULL;
    u64 l = jea_code_arm_len(ws, wi + 1ULL, cl);
    acc = acc + 8ULL + l;
    wi = wi + 1ULL + cl;
    fi = fi + 1ULL;
  }
  return acc;
}

void jea_put(u8 *out, u64 idx, u64 w) {
  lqb0_store_le(out, idx * 4ULL, w, 4ULL);
}

u64 jea_bword(u64 base, u64 from, u64 to) {
  return base + (to - from) % 67108864ULL;
}

void jea_emit_stub(u8 *out, u64 max_depth) {
  jea_put(out, 0ULL, 0xD100C3FFULL);
  jea_put(out, 1ULL, 0xA90053F3ULL);
  jea_put(out, 2ULL, 0xA9015BF5ULL);
  jea_put(out, 3ULL, 0xA9027BF7ULL);
  jea_put(out, 4ULL, 0xAA0203F3ULL);
  jea_put(out, 5ULL, 0xAA0303F4ULL);
  jea_put(out, 6ULL, 0xAA0403F5ULL);
  jea_put(out, 7ULL, 0x91004096ULL);
  jea_put(out, 8ULL, 0xD2800017ULL + (max_depth % 65536ULL) * 32ULL);
  jea_put(out, 9ULL, 0xAA0003E9ULL);
  jea_put(out, 10ULL, 0xAA1303EAULL);
  jea_put(out, 11ULL, 0xAA0103EBULL);
  jea_put(out, 12ULL, 0xB40000EBULL);
  jea_put(out, 13ULL, 0x3940012CULL);
  jea_put(out, 14ULL, 0x3900014CULL);
  jea_put(out, 15ULL, 0x91000529ULL);
  jea_put(out, 16ULL, 0x9100054AULL);
  jea_put(out, 17ULL, 0xD100056BULL);
  jea_put(out, 18ULL, 0x17FFFFFAULL);
  jea_put(out, 19ULL, 0xF90002DFULL);
  jea_put(out, 20ULL, 0xF90006C1ULL);
  jea_put(out, 21ULL, 0xF9000AC1ULL);
  jea_put(out, 22ULL, 0xF9000EC5ULL);
  jea_put(out, 23ULL, 0x8B050029ULL);
  jea_put(out, 24ULL, 0xF90012C9ULL);
  jea_put(out, 25ULL, 0xCB09028AULL);
  jea_put(out, 26ULL, 0xF90016CAULL);
  jea_put(out, 27ULL, 0x9400000FULL);
  jea_put(out, 28ULL, 0xF90002BFULL);
  jea_put(out, 29ULL, 0xA94053F3ULL);
  jea_put(out, 30ULL, 0xA9415BF5ULL);
  jea_put(out, 31ULL, 0xA9427BF7ULL);
  jea_put(out, 32ULL, 0x9100C3FFULL);
  jea_put(out, 33ULL, 0xD65F03C0ULL);
  jea_put(out, 34ULL, 0xD2800029ULL);
  jea_put(out, 35ULL, 0xF90002A9ULL);
  jea_put(out, 36ULL, 0xD2800000ULL);
  jea_put(out, 37ULL, 0xA94053F3ULL);
  jea_put(out, 38ULL, 0xA9415BF5ULL);
  jea_put(out, 39ULL, 0xA9427BF7ULL);
  jea_put(out, 40ULL, 0x9100C3FFULL);
  jea_put(out, 41ULL, 0xD65F03C0ULL);
}

void jea_emit_prologue(u8 *out, u64 cur, u64 na, u64 nr) {
  jea_put(out, cur, 0xF903FEDEULL);
  jea_put(out, cur + 1ULL, 0x910002CAULL + na * 8192ULL);
  jea_put(out, cur + 2ULL, 0xD280000BULL + ((nr - na) % 65536ULL) * 32ULL);
  jea_put(out, cur + 3ULL, 0xB40000ABULL);
  jea_put(out, cur + 4ULL, 0xF900015FULL);
  jea_put(out, cur + 5ULL, 0x9100214AULL);
  jea_put(out, cur + 6ULL, 0xD100056BULL);
  jea_put(out, cur + 7ULL, 0x17FFFFFCULL);
}

void jea_emit_binop(u8 *out, u64 cur, u64 w) {
  u64 op = w % 256ULL;
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 s2 = (w >> 24ULL) % 256ULL;
  jea_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
  jea_put(out, cur + 1ULL, 0xF94002CAULL + s2 * 1024ULL);
  u64 k = 2ULL;
  if (op == 7ULL) {
    jea_put(out, cur + 2ULL, 0x9ACA092BULL);
    jea_put(out, cur + 3ULL, 0x9B0AA569ULL);
    k = 4ULL;
  } else {
    if (op == 14ULL || op == 15ULL || op == 16ULL) {
      jea_put(out, cur + 2ULL, 0xEB0A013FULL);
      u64 cs = 0x9A9F17E9ULL;
      if (op == 15ULL) { cs = 0x9A9F27E9ULL; }
      if (op == 16ULL) { cs = 0x9A9FA7E9ULL; }
      jea_put(out, cur + 3ULL, cs);
      k = 4ULL;
    } else {
      u64 a = 0xD2800009ULL;
      if (op == 3ULL) { a = 0x8B0A0129ULL; }
      if (op == 4ULL) { a = 0xCB0A0129ULL; }
      if (op == 5ULL) { a = 0x9B0A7D29ULL; }
      if (op == 6ULL) { a = 0x9ACA0929ULL; }
      if (op == 8ULL) { a = 0x8A0A0129ULL; }
      if (op == 9ULL) { a = 0xAA0A0129ULL; }
      if (op == 10ULL) { a = 0xCA0A0129ULL; }
      if (op == 11ULL) { a = 0x9ACA2129ULL; }
      if (op == 12ULL) { a = 0x9ACA2529ULL; }
      if (op == 13ULL) { a = 0x9ACA2929ULL; }
      jea_put(out, cur + 2ULL, a);
      k = 3ULL;
    }
  }
  jea_put(out, cur + k, 0xF90002C9ULL + dst * 1024ULL);
}

void jea_emit_mem(u8 *out, u64 cur, u64 w) {
  u64 op = w % 256ULL;
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 s2 = (w >> 24ULL) % 256ULL;
  jea_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
  if (op <= 19ULL) {
    jea_put(out, cur + 1ULL, 0x8B090269ULL);
    u64 ld = 0xF940012AULL;
    if (op == 17ULL) { ld = 0x3940012AULL; }
    if (op == 18ULL) { ld = 0xB940012AULL; }
    jea_put(out, cur + 2ULL, ld);
    jea_put(out, cur + 3ULL, 0xF90002CAULL + dst * 1024ULL);
  } else {
    jea_put(out, cur + 1ULL, 0xF94002CAULL + s2 * 1024ULL);
    jea_put(out, cur + 2ULL, 0x8B090269ULL);
    u64 st = 0xF900012AULL;
    if (op == 20ULL) { st = 0x3900012AULL; }
    if (op == 21ULL) { st = 0xB900012AULL; }
    jea_put(out, cur + 3ULL, st);
  }
}

void jea_emit_call(u8 *out, u64 cur, u64 w, u64 tgt) {
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 s2 = (w >> 24ULL) % 256ULL;
  jea_put(out, cur, 0x910002C9ULL + s1 * 8192ULL);
  jea_put(out, cur + 1ULL, 0x912002CAULL);
  jea_put(out, cur + 2ULL, 0xD280000BULL + s2 * 32ULL);
  jea_put(out, cur + 3ULL, 0xB40000EBULL);
  jea_put(out, cur + 4ULL, 0xF940012CULL);
  jea_put(out, cur + 5ULL, 0xF900014CULL);
  jea_put(out, cur + 6ULL, 0x91002129ULL);
  jea_put(out, cur + 7ULL, 0x9100214AULL);
  jea_put(out, cur + 8ULL, 0xD100056BULL);
  jea_put(out, cur + 9ULL, 0x17FFFFFAULL);
  jea_put(out, cur + 10ULL, 0x912002D6ULL);
  jea_put(out, cur + 11ULL, 0xD10006F7ULL);
  u64 bl = jea_bword(0x94000000ULL, cur + 12ULL, tgt);
  jea_put(out, cur + 12ULL, bl);
  jea_put(out, cur + 13ULL, 0xD12002D6ULL);
  jea_put(out, cur + 14ULL, 0x910006F7ULL);
  jea_put(out, cur + 15ULL, 0xF90002C0ULL + dst * 1024ULL);
}

void jea_emit_check(u8 *out, u64 cur, u64 w) {
  u64 op = w % 256ULL;
  if (op == 27ULL) {
    u64 s1 = (w >> 16ULL) % 256ULL;
    u64 imm = w >> 32ULL;
    jea_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
    jea_put(out, cur + 1ULL, 0xD280000AULL + (imm % 65536ULL) * 32ULL);
    jea_put(out, cur + 2ULL, 0xF2A0000AULL + (imm >> 16ULL) * 32ULL);
    jea_put(out, cur + 3ULL, 0xEB0A028BULL);
    jea_put(out, cur + 4ULL, 0x54000042ULL);
    u64 b1 = jea_bword(0x14000000ULL, cur + 5ULL, 34ULL);
    jea_put(out, cur + 5ULL, b1);
    jea_put(out, cur + 6ULL, 0xEB09017FULL);
    jea_put(out, cur + 7ULL, 0x54000042ULL);
    u64 b2 = jea_bword(0x14000000ULL, cur + 8ULL, 34ULL);
    jea_put(out, cur + 8ULL, b2);
  } else {
    jea_put(out, cur, 0xB5000057ULL);
    u64 b3 = jea_bword(0x14000000ULL, cur + 1ULL, 34ULL);
    jea_put(out, cur + 1ULL, b3);
  }
}

void jea_emit_instr(u8 *out, u64 cur, u64 w, u64 tgt) {
  u64 op = w % 256ULL;
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 imm = w >> 32ULL;
  if (op == 0ULL) {
    jea_put(out, cur, 0xD2800009ULL + (imm % 65536ULL) * 32ULL);
    jea_put(out, cur + 1ULL, 0xF2A00009ULL + (imm >> 16ULL) * 32ULL);
    jea_put(out, cur + 2ULL, 0xF90002C9ULL + dst * 1024ULL);
  } else {
    if (op == 1ULL) {
      jea_put(out, cur, 0xF94002C9ULL + dst * 1024ULL);
      jea_put(out, cur + 1ULL, 0xF2C00009ULL + (imm % 65536ULL) * 32ULL);
      jea_put(out, cur + 2ULL, 0xF2E00009ULL + (imm >> 16ULL) * 32ULL);
      jea_put(out, cur + 3ULL, 0xF90002C9ULL + dst * 1024ULL);
    } else {
      if (op == 2ULL) {
        jea_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
        jea_put(out, cur + 1ULL, 0xF90002C9ULL + dst * 1024ULL);
      } else {
        if (op <= 16ULL) {
          jea_emit_binop(out, cur, w);
        } else {
          if (op <= 22ULL) {
            jea_emit_mem(out, cur, w);
          } else {
            if (op == 23ULL) {
              u64 b = jea_bword(0x14000000ULL, cur, tgt);
              jea_put(out, cur, b);
            } else {
              if (op == 24ULL) {
                jea_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
                jea_put(out, cur + 1ULL, 0xB4000049ULL);
                u64 bj = jea_bword(0x14000000ULL, cur + 2ULL, tgt);
                jea_put(out, cur + 2ULL, bj);
              } else {
                if (op == 25ULL) {
                  jea_emit_call(out, cur, w, tgt);
                } else {
                  if (op == 26ULL) {
                    jea_put(out, cur, 0xF94002C0ULL + s1 * 1024ULL);
                    jea_put(out, cur + 1ULL, 0xF943FEDEULL);
                    jea_put(out, cur + 2ULL, 0xD65F03C0ULL);
                  } else {
                    if (op == 27ULL || op == 28ULL) {
                      jea_emit_check(out, cur, w);
                    } else {
                      u64 bt = jea_bword(0x14000000ULL, cur, 34ULL);
                      jea_put(out, cur, bt);
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}

void jea_emit_fns(u8 *out, const u64 *ws) {
  u64 nf = ws[0] >> 32ULL;
  u64 fi = 0ULL;
  u64 wi = 2ULL;
  u64 cur = 42ULL;
  while (fi < nf) {
    u64 hdr = ws[wi];
    u64 cl = hdr >> 32ULL;
    jea_emit_prologue(out, cur, hdr % 256ULL, (hdr >> 8ULL) % 256ULL);
    u64 base = cur + 8ULL;
    cur = base;
    u64 pc = 0ULL;
    while (pc < cl) {
      u64 w = ws[wi + 1ULL + pc];
      u64 op = w % 256ULL;
      u64 tgt = 0ULL;
      if (op == 23ULL || op == 24ULL) {
        u64 off = jea_code_arm_len(ws, wi + 1ULL, w >> 32ULL);
        tgt = base + off;
      }
      if (op == 25ULL) { tgt = jea_fn_start(ws, w >> 32ULL); }
      jea_emit_instr(out, cur, w, tgt);
      u64 l = jea_arm_len(op);
      cur = cur + l;
      pc = pc + 1ULL;
    }
    wi = wi + 1ULL + cl;
    fi = fi + 1ULL;
  }
}

void jea_materialize(const u8 *mod_ptr, u64 mod_len, u64 *ws) {
  u64 ok = lqb0_validate_mod(mod_ptr, mod_len);
  if (ok == 0ULL) {
    ws[0] = 0x4142514CULL + 4294967296ULL;
    ws[1] = 0ULL;
    ws[2] = 6ULL + 6ULL * 256ULL + 4294967296ULL;
    ws[3] = 29ULL;
  } else {
    u64 w0 = lqb0_load_le(mod_ptr, 0ULL, 8ULL);
    u64 mok = jea_module_ok(mod_ptr, w0 >> 32ULL);
    u64 mode = 1ULL;
    if (mok != 0ULL) { mode = 0ULL; }
    jea_wrap_mod(mod_ptr, ws, mode);
  }
}

u64 jea_finish(u8 *out, u64 out_cap, const u64 *ws) {
  u64 n = jea_fn_start(ws, ws[0] >> 32ULL);
  if (n >= 33554432ULL) { return 0ULL; }
  if (out_cap < n * 4ULL) { return 0ULL; }
  jea_emit_stub(out, ws[1] >> 32ULL);
  jea_emit_fns(out, ws);
  return n * 4ULL;
}

u64 jita64_emit(const u8 *mod_ptr, u64 mod_len, u8 *out, u64 out_cap, u64 *ws) {
  jea_materialize(mod_ptr, mod_len, ws);
  u64 r = jea_finish(out, out_cap, ws);
  return r;
}
"

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
