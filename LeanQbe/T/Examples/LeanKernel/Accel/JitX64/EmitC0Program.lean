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
# Verified Extended C0 x86-64 `LQB0` JIT Byte Emitter (`JitX64.EmitC0Program`)

Pure architecture-free (`0` ISA imports, `0` externs in composed module, `0` `stackalloc`,
acyclic callees-first, every function `<= 6` arguments) Extended C0 implementation of
`JitX64.Lower.jitCompileLqb0` / `jitCompileMod` composed directly with the shared strictly-linear
`O(total_words)` `SfiWrapC0` front-end:

1. **Shared linear `SfiWrapC0` front-end (`15` fns, imported from `SfiWrapC0.Program`)**:
   validates the `LQBA` wire stream, enforces `work_cap_words`, and materializes `sfiWrap p` (or
   fail-closed `trapMod0`) in `O(total_words)` into `work_ptr[0..m_words)`.
2. **x86-64 backend (`16` fns, elaborated here)**:
   - Pass 1 (`jit_x64_pass1`): strictly linear `O(m_words)` scan storing `instrStartOff` in
     `work_ptr[m_cap .. 2*m_cap)` and `fnStartOff` in `work_ptr[2*m_cap .. 2*m_cap + num_fns)`.
   - Pass 2 (`jit_x64_pass2`): strictly linear `O(m_words)` byte emission with `O(1)` branch/call
     target lookup matching `JitX64.Lower.encodeJitInstrs (lowerMod M)` byte-for-byte (227-byte
     fuel-metered + dirty-arena-zeroing entry stub, 38..42-byte fn prologue, 22-byte per-op fuel
     prefix + opcode body).
3. **Unified 6-arg Stage T2 C ABI**
   `jit_x64_emit_lqb0(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`:
   - `0` (`OK`): `out[0..total_bytes)` holds `img.text`, `work[0..3]` holds
     `[total_bytes, eff_out_len, eff_max_depth, valid_header]`.
   - `1` (`CODE_TOO_LARGE`): lowered code `>= 2^30` bytes; `work[0..3]` still populated.
   - `2` (`OUT_TOO_SMALL`): `out_cap < total_bytes`; `work[0] = needed total_bytes` for 1-retry.
   - `3` (`WORK_TOO_SMALL`): `work_cap_bytes / 8` insufficient; `work[0..3]` zeroed when `>= 32` B.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

public section

run_cmd
  elabC0Module (some `jitX64Backend) (emitModule := false) (forceExpose := true) (emitWf := true) "
extern void lqb0_store_le(u8 *buf, u64 addr, u64 val, u64 w);
extern u64 sfi_materialize_mod(const u8 *mod_ptr, u64 mod_len, u64 *ws, u64 ws_cap_words);

u64 jit_emit_le(u8 *out, u64 pos, u64 val, u64 w) {
  lqb0_store_le(out, pos, val, w);
  return pos + w;
}

u64 jit_slot_disp_bytes(u64 r) {
  u64 idx = r & 255ULL;
  if (idx == 0ULL) { return 0ULL; }
  if (idx <= 15ULL) { return 1ULL; }
  return 4ULL;
}

u64 jit_emit_r15_op(u8 *out, u64 pos, u64 opc, u64 reg3, u64 slot) {
  u64 idx = slot & 255ULL;
  u64 disp = idx * 8ULL;
  u64 mod_bits = 0ULL;
  u64 db = 0ULL;
  if (idx != 0ULL) {
    if (idx <= 15ULL) {
      mod_bits = 1ULL;
      db = 1ULL;
    } else {
      mod_bits = 2ULL;
      db = 4ULL;
    }
  }
  u64 modrm = (mod_bits << 6ULL) | ((reg3 & 7ULL) << 3ULL) | 7ULL;
  u64 hdr = 0x49ULL | ((opc & 255ULL) << 8ULL) | (modrm << 16ULL);
  pos = jit_emit_le(out, pos, hdr, 3ULL);
  if (db > 0ULL) {
    pos = jit_emit_le(out, pos, disp, db);
  }
  return pos;
}

u64 jit_emit_rel32(u8 *out, u64 pos, u64 from_off, u64 ins_len, u64 to_off) {
  u64 delta = to_off - (from_off + ins_len);
  return jit_emit_le(out, pos, delta & 0xFFFFFFFFULL, 4ULL);
}

u64 jit_emit_entry_stub(u8 *out, u64 out_len, u64 max_depth) {
  u64 p = 0ULL;
  p = jit_emit_le(out, p, 0x5641554154415553ULL, 8ULL);
  p = jit_emit_le(out, p, 0xCD8948D389485741ULL, 8ULL);
  p = jit_emit_le(out, p, 0x4D084E894DC6894DULL, 8ULL);
  p = jit_emit_le(out, p, 0xBC41107E8DULL, 5ULL);
  p = jit_emit_le(out, p, max_depth & 0xFFFFFFFFULL, 4ULL);
  p = jit_emit_le(out, p, 0x8948DA8948E58949ULL, 8ULL);
  p = jit_emit_le(out, p, 0x17840F00F98348F1ULL, 8ULL);
  p = jit_emit_le(out, p, 0x8807B60F48000000ULL, 8ULL);
  p = jit_emit_le(out, p, 0xC2834801C7834802ULL, 8ULL);
  p = jit_emit_le(out, p, 0xFFDFE901E9834801ULL, 8ULL);
  p = jit_emit_le(out, p, 0xF12948E98948FFFFULL, 8ULL);
  p = jit_emit_le(out, p, 0xF9834800000000B8ULL, 8ULL);
  p = jit_emit_le(out, p, 0x880000000F840F00ULL, 8ULL);
  p = jit_emit_le(out, p, 0xE9834801C2834802ULL, 8ULL);
  p = jit_emit_le(out, p, 0xC749FFFFFFE7E901ULL, 8ULL);
  p = jit_emit_le(out, p, 0x7789490000000007ULL, 8ULL);
  p = jit_emit_le(out, p, 0xB81077894908ULL, 6ULL);
  p = jit_emit_le(out, p, out_len & 0xFFFFFFFFULL, 4ULL);
  p = jit_emit_le(out, p, 0x49F0014818478949ULL, 8ULL);
  p = jit_emit_le(out, p, 0x2948EA8948204789ULL, 8ULL);
  p = jit_emit_le(out, p, 0x0046E828578949C2ULL, 8ULL);
  p = jit_emit_le(out, p, 0x00000006C7490000ULL, 8ULL);
  p = jit_emit_le(out, p, 0x415D415E415F4100ULL, 8ULL);
  p = jit_emit_le(out, p, 0x0106C749C35B5D5CULL, 8ULL);
  p = jit_emit_le(out, p, 0x00000000B8000000ULL, 8ULL);
  p = jit_emit_le(out, p, 0x415E415F41EC894CULL, 8ULL);
  p = jit_emit_le(out, p, 0xC749C35B5D5C415DULL, 8ULL);
  p = jit_emit_le(out, p, 0x0000B80000000206ULL, 8ULL);
  p = jit_emit_le(out, p, 0x415F41EC894C0000ULL, 8ULL);
  p = jit_emit_le(out, p, 0xC35B5D5C415D415EULL, 8ULL);
  return p;
}

u64 jit_emit_fn_prologue(u8 *out, u64 pos, u64 num_args, u64 num_regs) {
  pos = jit_emit_r15_op(out, pos, 0x8DULL, 7ULL, num_args);
  pos = jit_emit_le(out, pos, 0xB9ULL, 1ULL);
  pos = jit_emit_le(out, pos, (num_regs - num_args) & 0xFFFFFFFFULL, 4ULL);
  pos = jit_emit_le(out, pos, 0x0014840F00F98348ULL, 8ULL);
  pos = jit_emit_le(out, pos, 0x00000007C7480000ULL, 8ULL);
  pos = jit_emit_le(out, pos, 0xE9834808C7834800ULL, 8ULL);
  pos = jit_emit_le(out, pos, 0xFFFFFFE2E901ULL, 6ULL);
  return pos;
}

u64 jit_emit_fuel_prefix(u8 *out, u64 pos) {
  u64 cur = pos;
  pos = jit_emit_le(out, pos, 0x00F8834808468B49ULL, 8ULL);
  pos = jit_emit_le(out, pos, 0x840FULL, 2ULL);
  pos = jit_emit_rel32(out, pos, cur + 8ULL, 6ULL, 201ULL);
  return jit_emit_le(out, pos, 0x0846894901E88348ULL, 8ULL);
}

u64 jit_binop_bytes(u64 op, u64 dst, u64 src1, u64 src2) {
  u64 d1 = jit_slot_disp_bytes(src1);
  u64 d2 = jit_slot_disp_bytes(src2);
  u64 dd = jit_slot_disp_bytes(dst);
  u64 base = d1 + d2 + dd;
  if (op == 3ULL || op == 4ULL || (op >= 8ULL && op <= 13ULL)) {
    return 12ULL + base;
  }
  if (op == 5ULL) { return 13ULL + base; }
  if (op == 6ULL) { return 32ULL + base; }
  if (op == 7ULL) { return 30ULL + base; }
  if (op >= 14ULL && op <= 16ULL) { return 19ULL + base; }
  return 14ULL + base;
}

u64 jit_instr_bytes(u64 op, u64 dst, u64 src1, u64 src2) {
  if (op == 0ULL) { return 30ULL + jit_slot_disp_bytes(dst); }
  if (op == 1ULL) { return 42ULL + 2ULL * jit_slot_disp_bytes(dst); }
  if (op == 2ULL) { return 28ULL + jit_slot_disp_bytes(src1) + jit_slot_disp_bytes(dst); }
  if (op <= 16ULL) { return 22ULL + jit_binop_bytes(op, dst, src1, src2); }
  if (op <= 19ULL) {
    u64 ldb = 3ULL;
    if (op == 17ULL) { ldb = 4ULL; }
    if (op == 18ULL) { ldb = 2ULL; }
    return 31ULL + ldb + jit_slot_disp_bytes(src1) + jit_slot_disp_bytes(dst);
  }
  if (op <= 22ULL) {
    u64 stb = 3ULL;
    if (op == 20ULL || op == 21ULL) { stb = 2ULL; }
    return 31ULL + stb + jit_slot_disp_bytes(src1) + jit_slot_disp_bytes(src2);
  }
  if (op == 23ULL) { return 27ULL; }
  if (op == 24ULL) { return 35ULL + jit_slot_disp_bytes(src1); }
  if (op == 25ULL) { return 100ULL + jit_slot_disp_bytes(src1) + jit_slot_disp_bytes(dst); }
  if (op == 26ULL) { return 26ULL + jit_slot_disp_bytes(src1); }
  if (op == 27ULL) { return 51ULL + jit_slot_disp_bytes(src1); }
  if (op == 28ULL) { return 32ULL; }
  return 27ULL;
}

u64 jit_emit_binop(u8 *out, u64 pos, u64 op, u64 dst, u64 src1, u64 src2) {
  if (op == 6ULL) {
    u64 d1 = jit_slot_disp_bytes(src1);
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 1ULL, src2);
    pos = jit_emit_le(out, pos, 0xB8ULL, 5ULL);
    pos = jit_emit_le(out, pos, 0x840F00F98348ULL, 6ULL);
    pos = jit_emit_le(out, pos, 11ULL + d1, 4ULL);
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = jit_emit_le(out, pos, 0xBAULL, 5ULL);
    pos = jit_emit_le(out, pos, 0xF1F748ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
  pos = jit_emit_r15_op(out, pos, 0x8BULL, 1ULL, src2);
  if (op == 7ULL) {
    pos = jit_emit_le(out, pos, 0x00F98348C28948ULL, 7ULL);
    pos = jit_emit_le(out, pos, 0x00000008840FULL, 6ULL);
    pos = jit_emit_le(out, pos, 0xBAULL, 5ULL);
    pos = jit_emit_le(out, pos, 0xF1F748ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 2ULL, dst);
  }
  if (op == 3ULL) {
    pos = jit_emit_le(out, pos, 0xC80148ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 4ULL) {
    pos = jit_emit_le(out, pos, 0xC82948ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 5ULL) {
    pos = jit_emit_le(out, pos, 0xC1AF0F48ULL, 4ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 8ULL) {
    pos = jit_emit_le(out, pos, 0xC82148ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 9ULL) {
    pos = jit_emit_le(out, pos, 0xC80948ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 10ULL) {
    pos = jit_emit_le(out, pos, 0xC83148ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 11ULL) {
    pos = jit_emit_le(out, pos, 0xE0D348ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 12ULL) {
    pos = jit_emit_le(out, pos, 0xE8D348ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 13ULL) {
    pos = jit_emit_le(out, pos, 0xF8D348ULL, 3ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op >= 14ULL && op <= 16ULL) {
    u64 setcc = 0xC0940FULL;
    if (op == 15ULL) { setcc = 0xC0920FULL; }
    if (op == 16ULL) { setcc = 0xC09C0FULL; }
    pos = jit_emit_le(out, pos, 0xC83948ULL, 3ULL);
    pos = jit_emit_le(out, pos, setcc, 3ULL);
    pos = jit_emit_le(out, pos, 0xC0B60F48ULL, 4ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  pos = jit_emit_le(out, pos, 0xB8ULL, 5ULL);
  return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
}

u64 jit_emit_call(u8 *out, u64 pos, u64 dst, u64 src1, u64 src2, u64 call_tgt) {
  u64 cur = pos;
  u64 d1 = jit_slot_disp_bytes(src1);
  pos = jit_emit_r15_op(out, pos, 0x8DULL, 7ULL, src1);
  pos = jit_emit_le(out, pos, 0x00000800B78D49ULL, 7ULL);
  pos = jit_emit_le(out, pos, 0xB9ULL, 1ULL);
  pos = jit_emit_le(out, pos, src2 & 255ULL, 4ULL);
  pos = jit_emit_le(out, pos, 0x17840F00F98348ULL, 7ULL);
  pos = jit_emit_le(out, pos, 0x078B48000000ULL, 6ULL);
  pos = jit_emit_le(out, pos, 0x08C78348068948ULL, 7ULL);
  pos = jit_emit_le(out, pos, 0x01E9834808C68348ULL, 8ULL);
  pos = jit_emit_le(out, pos, 0xFFFFFFDFE9ULL, 5ULL);
  pos = jit_emit_le(out, pos, 0x00000800C78149ULL, 7ULL);
  pos = jit_emit_le(out, pos, 0xE801EC8349ULL, 5ULL);
  pos = jit_emit_rel32(out, pos, cur + 59ULL + d1, 5ULL, call_tgt);
  pos = jit_emit_le(out, pos, 0x00000800EF8149ULL, 7ULL);
  pos = jit_emit_le(out, pos, 0x01C48349ULL, 4ULL);
  return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
}

u64 jit_emit_op_body(u8 *out, u64 pos, u64 w, u64 jmp_tgt, u64 call_tgt) {
  u64 cur = pos;
  u64 op = w & 0xFFULL;
  u64 dst = (w >> 8ULL) & 0xFFULL;
  u64 src1 = (w >> 16ULL) & 0xFFULL;
  u64 src2 = (w >> 24ULL) & 0xFFULL;
  u64 imm = w >> 32ULL;
  if (op == 0ULL) {
    pos = jit_emit_le(out, pos, 0xB8ULL, 1ULL);
    pos = jit_emit_le(out, pos, imm, 4ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 1ULL) {
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, dst);
    pos = jit_emit_le(out, pos, 0xBAC089ULL, 3ULL);
    pos = jit_emit_le(out, pos, imm, 4ULL);
    pos = jit_emit_le(out, pos, 0xD0094820E2C148ULL, 7ULL);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 2ULL) {
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op <= 16ULL) {
    return jit_emit_binop(out, pos, op, dst, src1, src2);
  }
  if (op <= 19ULL) {
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = jit_emit_le(out, pos, 0xD80148ULL, 3ULL);
    if (op == 17ULL) {
      pos = jit_emit_le(out, pos, 0x00B60F48ULL, 4ULL);
    } else {
      if (op == 18ULL) {
        pos = jit_emit_le(out, pos, 0x008BULL, 2ULL);
      } else {
        pos = jit_emit_le(out, pos, 0x008B48ULL, 3ULL);
      }
    }
    return jit_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op <= 22ULL) {
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 1ULL, src2);
    pos = jit_emit_le(out, pos, 0xD80148ULL, 3ULL);
    if (op == 20ULL) { return jit_emit_le(out, pos, 0x0888ULL, 2ULL); }
    if (op == 21ULL) { return jit_emit_le(out, pos, 0x0889ULL, 2ULL); }
    return jit_emit_le(out, pos, 0x088948ULL, 3ULL);
  }
  if (op == 23ULL) {
    pos = jit_emit_le(out, pos, 0xE9ULL, 1ULL);
    return jit_emit_rel32(out, pos, cur, 5ULL, jmp_tgt);
  }
  if (op == 24ULL) {
    u64 d1 = jit_slot_disp_bytes(src1);
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = jit_emit_le(out, pos, 0x850F00F88348ULL, 6ULL);
    return jit_emit_rel32(out, pos, cur + 7ULL + d1, 6ULL, jmp_tgt);
  }
  if (op == 25ULL) {
    return jit_emit_call(out, pos, dst, src1, src2, call_tgt);
  }
  if (op == 26ULL) {
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    return jit_emit_le(out, pos, 0xC3ULL, 1ULL);
  }
  if (op == 27ULL) {
    u64 d1 = jit_slot_disp_bytes(src1);
    pos = jit_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = jit_emit_le(out, pos, 0xBAULL, 1ULL);
    pos = jit_emit_le(out, pos, imm, 4ULL);
    pos = jit_emit_le(out, pos, 0x820FD12948E98948ULL, 8ULL);
    pos = jit_emit_rel32(out, pos, cur + 14ULL + d1, 6ULL, 175ULL);
    pos = jit_emit_le(out, pos, 0x820FC13948ULL, 5ULL);
    return jit_emit_rel32(out, pos, cur + 23ULL + d1, 6ULL, 175ULL);
  }
  if (op == 28ULL) {
    pos = jit_emit_le(out, pos, 0x840F00FC8349ULL, 6ULL);
    return jit_emit_rel32(out, pos, cur + 4ULL, 6ULL, 175ULL);
  }
  pos = jit_emit_le(out, pos, 0xE9ULL, 1ULL);
  return jit_emit_rel32(out, pos, cur, 5ULL, 175ULL);
}

u64 jit_emit_instr(u8 *out, u64 pos, u64 w, u64 jmp_tgt, u64 call_tgt) {
  pos = jit_emit_fuel_prefix(out, pos);
  return jit_emit_op_body(out, pos, w, jmp_tgt, call_tgt);
}

u64 jit_x64_pass1(u64 *work_ptr, u64 m_cap, u64 num_fns) {
  u64 cur = 227ULL;
  u64 word_idx = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    work_ptr[2ULL * m_cap + fi] = cur;
    u64 hdr = work_ptr[word_idx];
    u64 na = hdr & 0xFFULL;
    u64 code_len = hdr >> 32ULL;
    cur = cur + 38ULL + jit_slot_disp_bytes(na);
    u64 code_start = word_idx + 1ULL;
    u64 pc = 0ULL;
    while (pc < code_len) {
      u64 wi = code_start + pc;
      work_ptr[m_cap + wi] = cur;
      u64 w = work_ptr[wi];
      u64 op = w & 0xFFULL;
      u64 dst = (w >> 8ULL) & 0xFFULL;
      u64 src1 = (w >> 16ULL) & 0xFFULL;
      u64 src2 = (w >> 24ULL) & 0xFFULL;
      cur = cur + jit_instr_bytes(op, dst, src1, src2);
      pc = pc + 1ULL;
    }
    word_idx = code_start + code_len;
    fi = fi + 1ULL;
  }
  return cur;
}

u64 jit_x64_pass2(const u64 *work_ptr, u64 m_cap, u8 *out_ptr) {
  u64 w0 = work_ptr[0];
  u64 w1 = work_ptr[1];
  u64 num_fns = w0 >> 32ULL;
  u64 out_len = w1 & 0xFFFFFFFFULL;
  u64 max_depth = w1 >> 32ULL;
  u64 pos = jit_emit_entry_stub(out_ptr, out_len, max_depth);
  u64 word_idx = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    u64 hdr = work_ptr[word_idx];
    u64 na = hdr & 0xFFULL;
    u64 nr = (hdr >> 8ULL) & 0xFFULL;
    u64 code_len = hdr >> 32ULL;
    pos = jit_emit_fn_prologue(out_ptr, pos, na, nr);
    u64 code_start = word_idx + 1ULL;
    u64 pc = 0ULL;
    while (pc < code_len) {
      u64 w = work_ptr[code_start + pc];
      u64 op = w & 0xFFULL;
      u64 imm = w >> 32ULL;
      u64 jtgt = 0ULL;
      u64 ctgt = 0ULL;
      if (op == 23ULL || op == 24ULL) {
        jtgt = work_ptr[m_cap + code_start + imm];
      }
      if (op == 25ULL) {
        ctgt = work_ptr[2ULL * m_cap + imm];
      }
      pos = jit_emit_instr(out_ptr, pos, w, jtgt, ctgt);
      pc = pc + 1ULL;
    }
    word_idx = code_start + code_len;
    fi = fi + 1ULL;
  }
  return pos;
}

u64 jit_x64_emit_lqb0(const u8 *mod_ptr, u64 mod_len, u8 *out_ptr, u64 out_cap,
                      u64 *work_ptr, u64 work_cap_bytes) {
  u64 work_words = work_cap_bytes >> 3ULL;
  u64 total_words = mod_len >> 3ULL;
  u64 st = sfi_materialize_mod(mod_ptr, mod_len, work_ptr, work_words);
  if (st == 0ULL) {
    if (work_words >= 4ULL) {
      work_ptr[0] = 0ULL;
      work_ptr[1] = 0ULL;
      work_ptr[2] = 0ULL;
      work_ptr[3] = 0ULL;
    }
    return 3ULL;
  }
  u64 m_cap = 4ULL;
  u64 req = 9ULL;
  if (st == 2ULL) {
    m_cap = 2ULL * total_words;
    req = 5ULL * total_words;
  }
  if (work_words < req) {
    if (work_words >= 4ULL) {
      work_ptr[0] = 0ULL;
      work_ptr[1] = 0ULL;
      work_ptr[2] = 0ULL;
      work_ptr[3] = 0ULL;
    }
    return 3ULL;
  }
  u64 w0 = work_ptr[0];
  u64 w1 = work_ptr[1];
  u64 num_fns = w0 >> 32ULL;
  u64 eff_out_len = w1 & 0xFFFFFFFFULL;
  u64 eff_max_depth = w1 >> 32ULL;
  u64 valid = 0ULL;
  if (st == 2ULL) { valid = 1ULL; }
  u64 total_bytes = jit_x64_pass1(work_ptr, m_cap, num_fns);
  u64 rc = 0ULL;
  if (total_bytes >= 1073741824ULL) {
    rc = 1ULL;
  } else {
    if (out_cap < total_bytes) {
      rc = 2ULL;
    } else {
      u64 emitted = jit_x64_pass2(work_ptr, m_cap, out_ptr);
      total_bytes = emitted;
    }
  }
  work_ptr[0] = total_bytes;
  work_ptr[1] = eff_out_len;
  work_ptr[2] = eff_max_depth;
  work_ptr[3] = valid;
  return rc;
}
"

/-- Composed 31-function C0 `LQBA -> x86-64` emitter function list (`15` shared `SfiWrapC0` +
`16` x86-64 backend functions). -/
@[expose] def emitC0_fns : List Fn :=
  sfiWrapC0_fns ++ jitX64Backend_fns

/-- Closed 31-function C0 `LQBA -> x86-64` emitter module (`0` externs, `0` exits). -/
@[expose] def emitC0_module : Module :=
  { fns := emitC0_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
