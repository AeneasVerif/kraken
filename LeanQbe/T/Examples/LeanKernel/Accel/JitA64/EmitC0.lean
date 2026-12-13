/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Program
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
meta import Lean
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Verified C0 `LQBA -> AArch64` Byte Emitter (`JitA64.EmitC0`)

Architecture-free (`0` ISA imports, `0` externs in composed module, `0` `stackalloc`, `<= 6` args,
acyclic callees-first) Extended C0 implementation of `JitA64.Lower.jitCompileLqb0` composed directly
with the shared strictly-linear `O(total_words)` `SfiWrapC0` front-end:

1. **Shared linear `SfiWrapC0` front-end (`15` fns, imported from `SfiWrapC0.Program`)**:
   validates the `LQBA` wire stream, enforces `work_cap_words`, and materializes `sfiWrap p` (or
   fail-closed `trapMod0`) in `O(total_words)` into `work`.
2. **AArch64 backend (`15` fns, elaborated here)**: lowers the materialized module into
   little-endian AArch64 instruction words matching `lowerMod` (64-instruction fuel-metered +
   dirty-arena-zeroing entry stub, 8-instruction fn prologue, 3-instruction per-op fuel prefix +
   opcode body).
3. **Unified 6-arg Stage T2 entry**
   `jita64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`:
   - `0` (`OK`): `out[0..total_bytes)` holds `img.text`, `work[0..3]` holds
     `[total_bytes, eff_out_len, eff_max_depth, valid_header]`.
   - `1` (`CODE_TOO_LARGE`): lowered code `>= 2^25` instructions; `work[0..3]` still populated.
   - `2` (`OUT_TOO_SMALL`): `out_cap < total_bytes`; `work[0] = needed total_bytes` for 1-retry.
   - `3` (`WORK_TOO_SMALL`): `work_cap_bytes / 8` insufficient; `work[0..3]` zeroed when `>= 32` B.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

public section

run_cmd
  elabC0Module (some `jitA64Backend) (emitModule := false) (forceExpose := true) (emitWf := true) "
extern void lqb0_store_le(u8 *buf, u64 addr, u64 val, u64 w);
extern u64 sfi_materialize_mod(const u8 *mod_ptr, u64 mod_len, u64 *ws, u64 ws_cap_words);

u64 jea_arm_len(u64 op) {
  if (op == 0ULL) { return 6ULL; }
  if (op == 1ULL) { return 7ULL; }
  if (op == 2ULL) { return 5ULL; }
  if (op <= 16ULL) {
    if (op == 7ULL || op == 14ULL || op == 15ULL || op == 16ULL) { return 8ULL; }
    return 7ULL;
  }
  if (op <= 22ULL) { return 7ULL; }
  if (op == 23ULL) { return 4ULL; }
  if (op == 24ULL) { return 6ULL; }
  if (op == 25ULL) { return 19ULL; }
  if (op == 26ULL) { return 6ULL; }
  if (op == 27ULL) { return 12ULL; }
  if (op == 28ULL) { return 5ULL; }
  return 4ULL;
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
  u64 acc = 64ULL;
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

void jea_emit_stub(u8 *out, u64 out_len, u64 max_depth) {
  jea_put(out, 0ULL, 0xD10103FFULL);
  jea_put(out, 1ULL, 0xA90053F3ULL);
  jea_put(out, 2ULL, 0xA9015BF5ULL);
  jea_put(out, 3ULL, 0xA90263F7ULL);
  jea_put(out, 4ULL, 0xA9037BF9ULL);
  jea_put(out, 5ULL, 0xAA0203F3ULL);
  jea_put(out, 6ULL, 0xAA0303F4ULL);
  jea_put(out, 7ULL, 0xAA0403F5ULL);
  jea_put(out, 8ULL, 0x91004096ULL);
  jea_put(out, 9ULL, 0xD2800017ULL + (max_depth % 65536ULL) * 32ULL);
  jea_put(out, 10ULL, 0xAA0503F8ULL);
  jea_put(out, 11ULL, 0xAA0003E9ULL);
  jea_put(out, 12ULL, 0xAA1303EAULL);
  jea_put(out, 13ULL, 0xAA0103EBULL);
  jea_put(out, 14ULL, 0xB40000EBULL);
  jea_put(out, 15ULL, 0x3940012CULL);
  jea_put(out, 16ULL, 0x3900014CULL);
  jea_put(out, 17ULL, 0x91000529ULL);
  jea_put(out, 18ULL, 0x9100054AULL);
  jea_put(out, 19ULL, 0xD100056BULL);
  jea_put(out, 20ULL, 0x17FFFFFAULL);
  jea_put(out, 21ULL, 0xCB01028BULL);
  jea_put(out, 22ULL, 0xD280000CULL);
  jea_put(out, 23ULL, 0xB40000ABULL);
  jea_put(out, 24ULL, 0x3900014CULL);
  jea_put(out, 25ULL, 0x9100054AULL);
  jea_put(out, 26ULL, 0xD100056BULL);
  jea_put(out, 27ULL, 0x17FFFFFCULL);
  jea_put(out, 28ULL, 0xF90002DFULL);
  jea_put(out, 29ULL, 0xF90006C1ULL);
  jea_put(out, 30ULL, 0xF9000AC1ULL);
  jea_put(out, 31ULL, 0xD2800009ULL + (out_len % 65536ULL) * 32ULL);
  jea_put(out, 32ULL, 0xF2A00009ULL + ((out_len >> 16ULL) % 65536ULL) * 32ULL);
  jea_put(out, 33ULL, 0xF9000EC9ULL);
  jea_put(out, 34ULL, 0x8B090029ULL);
  jea_put(out, 35ULL, 0xF90012C9ULL);
  jea_put(out, 36ULL, 0xCB09028AULL);
  jea_put(out, 37ULL, 0xF90016CAULL);
  jea_put(out, 38ULL, 0x9400001AULL);
  jea_put(out, 39ULL, 0xF90002BFULL);
  jea_put(out, 40ULL, 0xA94053F3ULL);
  jea_put(out, 41ULL, 0xA9415BF5ULL);
  jea_put(out, 42ULL, 0xA94263F7ULL);
  jea_put(out, 43ULL, 0xA9437BF9ULL);
  jea_put(out, 44ULL, 0x910103FFULL);
  jea_put(out, 45ULL, 0xD65F03C0ULL);
  jea_put(out, 46ULL, 0xD2800029ULL);
  jea_put(out, 47ULL, 0xF90002A9ULL);
  jea_put(out, 48ULL, 0xD2800000ULL);
  jea_put(out, 49ULL, 0xA94053F3ULL);
  jea_put(out, 50ULL, 0xA9415BF5ULL);
  jea_put(out, 51ULL, 0xA94263F7ULL);
  jea_put(out, 52ULL, 0xA9437BF9ULL);
  jea_put(out, 53ULL, 0x910103FFULL);
  jea_put(out, 54ULL, 0xD65F03C0ULL);
  jea_put(out, 55ULL, 0xD2800049ULL);
  jea_put(out, 56ULL, 0xF90002A9ULL);
  jea_put(out, 57ULL, 0xD2800000ULL);
  jea_put(out, 58ULL, 0xA94053F3ULL);
  jea_put(out, 59ULL, 0xA9415BF5ULL);
  jea_put(out, 60ULL, 0xA94263F7ULL);
  jea_put(out, 61ULL, 0xA9437BF9ULL);
  jea_put(out, 62ULL, 0x910103FFULL);
  jea_put(out, 63ULL, 0xD65F03C0ULL);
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
    u64 b1 = jea_bword(0x14000000ULL, cur + 5ULL, 46ULL);
    jea_put(out, cur + 5ULL, b1);
    jea_put(out, cur + 6ULL, 0xEB09017FULL);
    jea_put(out, cur + 7ULL, 0x54000042ULL);
    u64 b2 = jea_bword(0x14000000ULL, cur + 8ULL, 46ULL);
    jea_put(out, cur + 8ULL, b2);
  } else {
    jea_put(out, cur, 0xB5000057ULL);
    u64 b3 = jea_bword(0x14000000ULL, cur + 1ULL, 46ULL);
    jea_put(out, cur + 1ULL, b3);
  }
}

void jea_emit_instr(u8 *out, u64 cur, u64 w, u64 tgt) {
  jea_put(out, cur, 0xB5000058ULL);
  u64 boof = jea_bword(0x14000000ULL, cur + 1ULL, 55ULL);
  jea_put(out, cur + 1ULL, boof);
  jea_put(out, cur + 2ULL, 0xD1000718ULL);
  u64 bcur = cur + 3ULL;
  u64 op = w % 256ULL;
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 imm = w >> 32ULL;
  if (op == 0ULL) {
    jea_put(out, bcur, 0xD2800009ULL + (imm % 65536ULL) * 32ULL);
    jea_put(out, bcur + 1ULL, 0xF2A00009ULL + (imm >> 16ULL) * 32ULL);
    jea_put(out, bcur + 2ULL, 0xF90002C9ULL + dst * 1024ULL);
  } else {
    if (op == 1ULL) {
      jea_put(out, bcur, 0xF94002C9ULL + dst * 1024ULL);
      jea_put(out, bcur + 1ULL, 0xF2C00009ULL + (imm % 65536ULL) * 32ULL);
      jea_put(out, bcur + 2ULL, 0xF2E00009ULL + (imm >> 16ULL) * 32ULL);
      jea_put(out, bcur + 3ULL, 0xF90002C9ULL + dst * 1024ULL);
    } else {
      if (op == 2ULL) {
        jea_put(out, bcur, 0xF94002C9ULL + s1 * 1024ULL);
        jea_put(out, bcur + 1ULL, 0xF90002C9ULL + dst * 1024ULL);
      } else {
        if (op <= 16ULL) {
          jea_emit_binop(out, bcur, w);
        } else {
          if (op <= 22ULL) {
            jea_emit_mem(out, bcur, w);
          } else {
            if (op == 23ULL) {
              u64 b = jea_bword(0x14000000ULL, bcur, tgt);
              jea_put(out, bcur, b);
            } else {
              if (op == 24ULL) {
                jea_put(out, bcur, 0xF94002C9ULL + s1 * 1024ULL);
                jea_put(out, bcur + 1ULL, 0xB4000049ULL);
                u64 bj = jea_bword(0x14000000ULL, bcur + 2ULL, tgt);
                jea_put(out, bcur + 2ULL, bj);
              } else {
                if (op == 25ULL) {
                  jea_emit_call(out, bcur, w, tgt);
                } else {
                  if (op == 26ULL) {
                    jea_put(out, bcur, 0xF94002C0ULL + s1 * 1024ULL);
                    jea_put(out, bcur + 1ULL, 0xF943FEDEULL);
                    jea_put(out, bcur + 2ULL, 0xD65F03C0ULL);
                  } else {
                    if (op == 27ULL || op == 28ULL) {
                      jea_emit_check(out, bcur, w);
                    } else {
                      u64 bt = jea_bword(0x14000000ULL, bcur, 46ULL);
                      jea_put(out, bcur, bt);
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
  u64 cur = 64ULL;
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

u64 jea_finish(u8 *out, u64 out_cap, const u64 *ws, u64 n) {
  if (n >= 33554432ULL) { return 1ULL; }
  if (out_cap < n * 4ULL) { return 2ULL; }
  u64 w1 = ws[1];
  jea_emit_stub(out, w1 & 0xFFFFFFFFULL, w1 >> 32ULL);
  jea_emit_fns(out, ws);
  return 0ULL;
}

u64 jita64_emit(const u8 *mod_ptr, u64 mod_len, u8 *out, u64 out_cap,
                u64 *work, u64 work_cap_bytes) {
  u64 work_words = work_cap_bytes >> 3ULL;
  u64 st = sfi_materialize_mod(mod_ptr, mod_len, work, work_words);
  if (st == 0ULL) {
    if (work_words >= 4ULL) {
      work[0] = 0ULL;
      work[1] = 0ULL;
      work[2] = 0ULL;
      work[3] = 0ULL;
    }
    return 3ULL;
  }
  u64 w0 = work[0];
  u64 w1 = work[1];
  u64 eff_out_len = w1 & 0xFFFFFFFFULL;
  u64 eff_max_depth = w1 >> 32ULL;
  u64 valid = 0ULL;
  if (st == 2ULL) { valid = 1ULL; }
  u64 n = jea_fn_start(work, w0 >> 32ULL);
  u64 rc = jea_finish(out, out_cap, work, n);
  work[0] = n * 4ULL;
  work[1] = eff_out_len;
  work[2] = eff_max_depth;
  work[3] = valid;
  return rc;
}
"

/-- Composed 30-function C0 `LQBA -> AArch64` emitter function list (`15` shared `SfiWrapC0` +
`15` AArch64 backend functions). -/
@[expose] def jitA64Emit_fns : List Fn :=
  sfiWrapC0_fns ++ jitA64Backend_fns

/-- Closed 30-function C0 `LQBA -> AArch64` emitter module (`0` externs, `0` exits). -/
@[expose] def jitA64Emit_module : Module :=
  { fns := jitA64Emit_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
