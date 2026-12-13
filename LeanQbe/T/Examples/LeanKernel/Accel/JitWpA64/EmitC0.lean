/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
meta import Lean
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Verified Strictly-Linear Zero-SFI C0 `LQBA -> AArch64` Emitter (`JitWpA64.EmitC0`)

Architecture-free (`0` ISA imports, `0` `SfiWrapC0` imports, `0` externs in composed module,
`0` `stackalloc`, `<= 6` args, acyclic callees-first) Extended C0 implementation of
`JitWpA64.Lower.jitWpCompileMod`:

1. **Reused `CoreVM` wire helpers (`3` fns, imported directly from `CoreVM.Program`)**:
   `lqb0_load_le`, `lqb0_store_le`, `lqb0_validate_mod` — ZERO `SfiWrapC0` rewriting!
2. **Strictly linear `O(total_words)` Mode-V AArch64 backend (`14` fns)**:
   - Pass 1 (`jwa_build_tables`): single linear scan over `mod_ptr` populating
     `work[0..num_fns)` with `wpFnStartIdx` and `work[num_fns..num_fns+total_instrs)` with
     `wpInstrStartIdx`, returning `wpTotalArmInstrs m`.
   - Pass 2 (`jwa_emit_stub`, `jwa_emit_fns`): emits the 37-instruction Mode-V entry stub and
     all lowered functions in ONE linear scan using `O(1)` table lookups with dead-code target
     clamping matching `wpJmpTarget`/`wpCallTarget`.
3. **Unified 6-arg Stage-T2 entry**
   `jitwpa64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`:
   - `0` (`OK`): `out[0..total_bytes)` holds `img.text`, `work[0..3]` holds
     `[total_bytes, m.outLen, m.maxDepth, 1]`.
   - `1` (`CODE_TOO_LARGE`): lowered code `>= 2^25` instructions; `work[0..3]` populated.
   - `2` (`OUT_TOO_SMALL`): `out_cap < total_bytes`; `work[0] = total_bytes` for 1-retry.
   - `3` (`WORK_TOO_SMALL`): `work_cap_bytes / 8 < max 4 (mod_len / 8)`; `work[0..3]` zeroed.
   - `4` (`INVALID_MOD`): `lqb0_validate_mod == 0`; `work[0..3]` zeroed when `>= 32` B.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

public section

run_cmd
  elabC0Module (some `jitWpA64Backend) (emitModule := false)
    (forceExpose := true) (emitWf := true) "
extern u64 lqb0_load_le(const u8 *buf, u64 addr, u64 w);
extern void lqb0_store_le(u8 *buf, u64 addr, u64 val, u64 w);
extern u64 lqb0_validate_mod(const u8 *mod_ptr, u64 mod_len);

u64 jwa_arm_len(u64 op) {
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
  if (op == 25ULL) { return 14ULL; }
  if (op == 26ULL) { return 3ULL; }
  return 0ULL;
}

u64 jwa_build_tables(const u8 *mod_ptr, u64 num_fns, u64 *fn_tbl, u64 *ins_tbl) {
  u64 wi = 2ULL;
  u64 fi = 0ULL;
  u64 ip = 0ULL;
  u64 cur = 37ULL;
  while (fi < num_fns) {
    fn_tbl[fi] = cur;
    u64 hdr = lqb0_load_le(mod_ptr, wi * 8ULL, 8ULL);
    u64 cl = hdr >> 32ULL;
    cur = cur + 8ULL;
    u64 pc = 0ULL;
    while (pc < cl) {
      ins_tbl[ip + pc] = cur;
      u64 w = lqb0_load_le(mod_ptr, (wi + 1ULL + pc) * 8ULL, 8ULL);
      u64 l = jwa_arm_len(w % 256ULL);
      cur = cur + l;
      pc = pc + 1ULL;
    }
    wi = wi + 1ULL + cl;
    ip = ip + cl;
    fi = fi + 1ULL;
  }
  return cur;
}

void jwa_put(u8 *out, u64 idx, u64 w) {
  lqb0_store_le(out, idx * 4ULL, w, 4ULL);
}

u64 jwa_bword(u64 base, u64 from, u64 to) {
  return base + (to - from) % 67108864ULL;
}

void jwa_emit_stub(u8 *out, u64 out_len) {
  jwa_put(out, 0ULL, 0xD10083FFULL);
  jwa_put(out, 1ULL, 0xA9005BF3ULL);
  jwa_put(out, 2ULL, 0xA9017BFDULL);
  jwa_put(out, 3ULL, 0xAA0203F3ULL);
  jwa_put(out, 4ULL, 0xAA0403F6ULL);
  jwa_put(out, 5ULL, 0xAA0003E9ULL);
  jwa_put(out, 6ULL, 0xAA1303EAULL);
  jwa_put(out, 7ULL, 0xAA0103EBULL);
  jwa_put(out, 8ULL, 0xB40000EBULL);
  jwa_put(out, 9ULL, 0x3940012CULL);
  jwa_put(out, 10ULL, 0x3900014CULL);
  jwa_put(out, 11ULL, 0x91000529ULL);
  jwa_put(out, 12ULL, 0x9100054AULL);
  jwa_put(out, 13ULL, 0xD100056BULL);
  jwa_put(out, 14ULL, 0x17FFFFFAULL);
  jwa_put(out, 15ULL, 0xCB01006BULL);
  jwa_put(out, 16ULL, 0xD280000CULL);
  jwa_put(out, 17ULL, 0xB40000ABULL);
  jwa_put(out, 18ULL, 0x3900014CULL);
  jwa_put(out, 19ULL, 0x9100054AULL);
  jwa_put(out, 20ULL, 0xD100056BULL);
  jwa_put(out, 21ULL, 0x17FFFFFCULL);
  jwa_put(out, 22ULL, 0xF90002DFULL);
  jwa_put(out, 23ULL, 0xF90006C1ULL);
  jwa_put(out, 24ULL, 0xF9000AC1ULL);
  jwa_put(out, 25ULL, 0xD2800009ULL + (out_len % 65536ULL) * 32ULL);
  jwa_put(out, 26ULL, 0xF2A00009ULL + ((out_len >> 16ULL) % 65536ULL) * 32ULL);
  jwa_put(out, 27ULL, 0xF9000EC9ULL);
  jwa_put(out, 28ULL, 0x8B090029ULL);
  jwa_put(out, 29ULL, 0xF90012C9ULL);
  jwa_put(out, 30ULL, 0xCB09006AULL);
  jwa_put(out, 31ULL, 0xF90016CAULL);
  jwa_put(out, 32ULL, 0x94000005ULL);
  jwa_put(out, 33ULL, 0xA9405BF3ULL);
  jwa_put(out, 34ULL, 0xA9417BFDULL);
  jwa_put(out, 35ULL, 0x910083FFULL);
  jwa_put(out, 36ULL, 0xD65F03C0ULL);
}

void jwa_emit_prologue(u8 *out, u64 cur, u64 na, u64 nr) {
  jwa_put(out, cur, 0xF903FEDEULL);
  jwa_put(out, cur + 1ULL, 0x910002CAULL + na * 8192ULL);
  jwa_put(out, cur + 2ULL, 0xD280000BULL + ((nr - na) % 65536ULL) * 32ULL);
  jwa_put(out, cur + 3ULL, 0xB40000ABULL);
  jwa_put(out, cur + 4ULL, 0xF900015FULL);
  jwa_put(out, cur + 5ULL, 0x9100214AULL);
  jwa_put(out, cur + 6ULL, 0xD100056BULL);
  jwa_put(out, cur + 7ULL, 0x17FFFFFCULL);
}

void jwa_emit_binop(u8 *out, u64 cur, u64 w) {
  u64 op = w % 256ULL;
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 s2 = (w >> 24ULL) % 256ULL;
  jwa_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
  jwa_put(out, cur + 1ULL, 0xF94002CAULL + s2 * 1024ULL);
  u64 k = 2ULL;
  if (op == 7ULL) {
    jwa_put(out, cur + 2ULL, 0x9ACA092BULL);
    jwa_put(out, cur + 3ULL, 0x9B0AA569ULL);
    k = 4ULL;
  } else {
    if (op == 14ULL || op == 15ULL || op == 16ULL) {
      jwa_put(out, cur + 2ULL, 0xEB0A013FULL);
      u64 cs = 0x9A9F17E9ULL;
      if (op == 15ULL) { cs = 0x9A9F27E9ULL; }
      if (op == 16ULL) { cs = 0x9A9FA7E9ULL; }
      jwa_put(out, cur + 3ULL, cs);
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
      jwa_put(out, cur + 2ULL, a);
      k = 3ULL;
    }
  }
  jwa_put(out, cur + k, 0xF90002C9ULL + dst * 1024ULL);
}

void jwa_emit_mem(u8 *out, u64 cur, u64 w) {
  u64 op = w % 256ULL;
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 s2 = (w >> 24ULL) % 256ULL;
  jwa_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
  if (op <= 19ULL) {
    jwa_put(out, cur + 1ULL, 0x8B090269ULL);
    u64 ld = 0xF940012AULL;
    if (op == 17ULL) { ld = 0x3940012AULL; }
    if (op == 18ULL) { ld = 0xB940012AULL; }
    jwa_put(out, cur + 2ULL, ld);
    jwa_put(out, cur + 3ULL, 0xF90002CAULL + dst * 1024ULL);
  } else {
    jwa_put(out, cur + 1ULL, 0xF94002CAULL + s2 * 1024ULL);
    jwa_put(out, cur + 2ULL, 0x8B090269ULL);
    u64 st = 0xF900012AULL;
    if (op == 20ULL) { st = 0x3900012AULL; }
    if (op == 21ULL) { st = 0xB900012AULL; }
    jwa_put(out, cur + 3ULL, st);
  }
}

void jwa_emit_call(u8 *out, u64 cur, u64 w, u64 tgt) {
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 s2 = (w >> 24ULL) % 256ULL;
  jwa_put(out, cur, 0x910002C9ULL + s1 * 8192ULL);
  jwa_put(out, cur + 1ULL, 0x912002CAULL);
  jwa_put(out, cur + 2ULL, 0xD280000BULL + s2 * 32ULL);
  jwa_put(out, cur + 3ULL, 0xB40000EBULL);
  jwa_put(out, cur + 4ULL, 0xF940012CULL);
  jwa_put(out, cur + 5ULL, 0xF900014CULL);
  jwa_put(out, cur + 6ULL, 0x91002129ULL);
  jwa_put(out, cur + 7ULL, 0x9100214AULL);
  jwa_put(out, cur + 8ULL, 0xD100056BULL);
  jwa_put(out, cur + 9ULL, 0x17FFFFFAULL);
  jwa_put(out, cur + 10ULL, 0x912002D6ULL);
  u64 bl = jwa_bword(0x94000000ULL, cur + 11ULL, tgt);
  jwa_put(out, cur + 11ULL, bl);
  jwa_put(out, cur + 12ULL, 0xD12002D6ULL);
  jwa_put(out, cur + 13ULL, 0xF90002C0ULL + dst * 1024ULL);
}

void jwa_emit_instr(u8 *out, u64 cur, u64 w, u64 tgt) {
  u64 op = w % 256ULL;
  u64 dst = (w >> 8ULL) % 256ULL;
  u64 s1 = (w >> 16ULL) % 256ULL;
  u64 imm = w >> 32ULL;
  if (op == 0ULL) {
    jwa_put(out, cur, 0xD2800009ULL + (imm % 65536ULL) * 32ULL);
    jwa_put(out, cur + 1ULL, 0xF2A00009ULL + (imm >> 16ULL) * 32ULL);
    jwa_put(out, cur + 2ULL, 0xF90002C9ULL + dst * 1024ULL);
  } else {
    if (op == 1ULL) {
      jwa_put(out, cur, 0xF94002C9ULL + dst * 1024ULL);
      jwa_put(out, cur + 1ULL, 0xF2C00009ULL + (imm % 65536ULL) * 32ULL);
      jwa_put(out, cur + 2ULL, 0xF2E00009ULL + (imm >> 16ULL) * 32ULL);
      jwa_put(out, cur + 3ULL, 0xF90002C9ULL + dst * 1024ULL);
    } else {
      if (op == 2ULL) {
        jwa_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
        jwa_put(out, cur + 1ULL, 0xF90002C9ULL + dst * 1024ULL);
      } else {
        if (op <= 16ULL) {
          jwa_emit_binop(out, cur, w);
        } else {
          if (op <= 22ULL) {
            jwa_emit_mem(out, cur, w);
          } else {
            if (op == 23ULL) {
              u64 b = jwa_bword(0x14000000ULL, cur, tgt);
              jwa_put(out, cur, b);
            } else {
              if (op == 24ULL) {
                jwa_put(out, cur, 0xF94002C9ULL + s1 * 1024ULL);
                jwa_put(out, cur + 1ULL, 0xB4000049ULL);
                u64 bj = jwa_bword(0x14000000ULL, cur + 2ULL, tgt);
                jwa_put(out, cur + 2ULL, bj);
              } else {
                if (op == 25ULL) {
                  jwa_emit_call(out, cur, w, tgt);
                } else {
                  if (op == 26ULL) {
                    jwa_put(out, cur, 0xF94002C0ULL + s1 * 1024ULL);
                    jwa_put(out, cur + 1ULL, 0xF943FEDEULL);
                    jwa_put(out, cur + 2ULL, 0xD65F03C0ULL);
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

void jwa_emit_fns(const u8 *mod_ptr, u64 num_fns, const u64 *fn_tbl,
                  const u64 *ins_tbl, u8 *out) {
  u64 fi = 0ULL;
  u64 wi = 2ULL;
  u64 ip = 0ULL;
  u64 cur = 37ULL;
  while (fi < num_fns) {
    u64 hdr = lqb0_load_le(mod_ptr, wi * 8ULL, 8ULL);
    u64 cl = hdr >> 32ULL;
    jwa_emit_prologue(out, cur, hdr % 256ULL, (hdr >> 8ULL) % 256ULL);
    cur = cur + 8ULL;
    u64 pc = 0ULL;
    while (pc < cl) {
      u64 w = lqb0_load_le(mod_ptr, (wi + 1ULL + pc) * 8ULL, 8ULL);
      u64 op = w % 256ULL;
      u64 imm = w >> 32ULL;
      u64 tgt = cur;
      if ((op == 23ULL || op == 24ULL) && imm < cl) {
        tgt = ins_tbl[ip + imm];
      } else {
        if (op == 25ULL && imm < num_fns) {
          tgt = fn_tbl[imm];
        }
      }
      jwa_emit_instr(out, cur, w, tgt);
      u64 l = jwa_arm_len(op);
      cur = cur + l;
      pc = pc + 1ULL;
    }
    wi = wi + 1ULL + cl;
    ip = ip + cl;
    fi = fi + 1ULL;
  }
}

u64 jwa_finish(const u8 *mod_ptr, u8 *out, u64 out_cap,
               const u64 *work, u64 num_fns, u64 n) {
  if (n >= 33554432ULL) { return 1ULL; }
  if (out_cap < n * 4ULL) { return 2ULL; }
  u64 w1 = lqb0_load_le(mod_ptr, 8ULL, 8ULL);
  jwa_emit_stub(out, w1 & 0xFFFFFFFFULL);
  jwa_emit_fns(mod_ptr, num_fns, work, work + num_fns, out);
  return 0ULL;
}

void jwa_set_meta(u64 *work, u64 a0, u64 a1, u64 a2, u64 a3) {
  work[0] = a0;
  work[1] = a1;
  work[2] = a2;
  work[3] = a3;
}

u64 jitwpa64_emit(const u8 *mod_ptr, u64 mod_len, u8 *out, u64 out_cap,
                  u64 *work, u64 work_cap_bytes) {
  u64 work_words = work_cap_bytes >> 3ULL;
  u64 ok = lqb0_validate_mod(mod_ptr, mod_len);
  if (ok == 0ULL) {
    if (work_words >= 4ULL) { jwa_set_meta(work, 0ULL, 0ULL, 0ULL, 0ULL); }
    return 4ULL;
  }
  u64 total_words = mod_len >> 3ULL;
  if (work_words < 4ULL || work_words < total_words) {
    if (work_words >= 4ULL) { jwa_set_meta(work, 0ULL, 0ULL, 0ULL, 0ULL); }
    return 3ULL;
  }
  u64 w0 = lqb0_load_le(mod_ptr, 0ULL, 8ULL);
  u64 w1 = lqb0_load_le(mod_ptr, 8ULL, 8ULL);
  u64 num_fns = w0 >> 32ULL;
  u64 out_len = w1 & 0xFFFFFFFFULL;
  u64 max_depth = w1 >> 32ULL;
  u64 n = jwa_build_tables(mod_ptr, num_fns, work, work + num_fns);
  u64 rc = jwa_finish(mod_ptr, out, out_cap, work, num_fns, n);
  jwa_set_meta(work, n * 4ULL, out_len, max_depth, 1ULL);
  return rc;
}
"

/-- Composed 17-function strictly-linear zero-SFI C0 `LQBA -> AArch64` emitter function list
(`3` reused `CoreVM` wire helpers + `14` Mode-V AArch64 backend functions). -/
@[expose] def jitWpA64Emit_fns : List Fn :=
  [CoreVM.lqb0_load_le, CoreVM.lqb0_store_le, CoreVM.lqb0_validate_mod] ++ jitWpA64Backend_fns

/-- Closed 17-function C0 `LQBA -> AArch64` Mode-V emitter module (`0` externs, `0` exits). -/
@[expose] def jitWpA64Emit_module : Module :=
  { fns := jitWpA64Emit_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
