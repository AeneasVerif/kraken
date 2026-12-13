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
# Verified Extended C0 x86-64 `LQB0` JIT Byte Emitter (`JitX64.EmitC0Program`)

Pure architecture-free (`0` ISA imports, `0` proof/spec imports, `0` externs, `0` `stackalloc`,
acyclic callees-first, every function `<= 6` arguments) Extended C0 implementation of
`JitX64.Lower.jitCompileLqb0` / `jitCompileMod`:
- Decodes 64-bit word-aligned `LQB0` wire modules (`0x4142514C` / `"LQBA"` = `Lqb0.lqb0Magic`)
  and fails closed to `trapMod0` (`203` bytes) on malformed inputs or invalid headers.
- Enforces `ModuleOk` or applies unconditional inline SFI wrapping (`sfiWrap` / `wrapMod0`).
- Computes exact function/instruction byte offsets in Pass 1 (`jit_x64_pass1`) and emits
  exact System V AMD64 machine bytes byte-for-byte equal to `JitX64.Lower.encodeJitInstrs`
  in Pass 2 (`jit_x64_pass2`).
- Exports 6-register C ABI entrypoint
  `jit_x64_emit_lqb0(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_words)` returning
  `0` (`OK`, with emitted byte length written to `work_ptr[0]`), `1` (`CODE_TOO_LARGE >= 2^30`),
  or `2` (`BUF_TOO_SMALL`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

run_cmd elabC0Module (some `emitC0) (forceExpose := true) (emitWf := true) "
u64 jit_load_le64(const u8 *buf, u64 byte_off) {
  u64 acc = 0ULL;
  u64 i = 0ULL;
  while (i < 8ULL) {
    u64 b = (u64)buf[byte_off + i];
    acc = acc | (b << (i * 8ULL));
    i = i + 1ULL;
  }
  return acc;
}

u64 jit_emit_le(u8 *out, u64 pos, u64 val, u64 w) {
  u64 i = 0ULL;
  while (i < w) {
    u8 b = (u8)((val >> (i * 8ULL)) & 0xFFULL);
    out[pos + i] = b;
    i = i + 1ULL;
  }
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

u64 jit_emit_entry_stub(u8 *out, u64 max_depth) {
  u64 p = 0ULL;
  p = jit_emit_le(out, p, 0x5641554154415553ULL, 8ULL);
  p = jit_emit_le(out, p, 0xCD8948D389485741ULL, 8ULL);
  p = jit_emit_le(out, p, 0x41107E8D4DC6894DULL, 8ULL);
  p = jit_emit_le(out, p, 0xBCULL, 1ULL);
  p = jit_emit_le(out, p, max_depth & 0xFFFFFFFFULL, 4ULL);
  p = jit_emit_le(out, p, 0x8948DA8948E58949ULL, 8ULL);
  p = jit_emit_le(out, p, 0x17840F00F98348F1ULL, 8ULL);
  p = jit_emit_le(out, p, 0x8807B60F48000000ULL, 8ULL);
  p = jit_emit_le(out, p, 0xC2834801C7834802ULL, 8ULL);
  p = jit_emit_le(out, p, 0xFFDFE901E9834801ULL, 8ULL);
  p = jit_emit_le(out, p, 0x00000007C749FFFFULL, 8ULL);
  p = jit_emit_le(out, p, 0x7789490877894900ULL, 8ULL);
  p = jit_emit_le(out, p, 0xF08948184F894D10ULL, 8ULL);
  p = jit_emit_le(out, p, 0x4820478949C8014CULL, 8ULL);
  p = jit_emit_le(out, p, 0x578949C22948EA89ULL, 8ULL);
  p = jit_emit_le(out, p, 0xC7490000002CE828ULL, 8ULL);
  p = jit_emit_le(out, p, 0x415F410000000006ULL, 8ULL);
  p = jit_emit_le(out, p, 0xC35B5D5C415D415EULL, 8ULL);
  p = jit_emit_le(out, p, 0xB80000000106C749ULL, 8ULL);
  p = jit_emit_le(out, p, 0x41EC894C00000000ULL, 8ULL);
  p = jit_emit_le(out, p, 0x5D5C415D415E415FULL, 8ULL);
  p = jit_emit_le(out, p, 0xC35BULL, 2ULL);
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
  if (op == 0ULL) { return 8ULL + jit_slot_disp_bytes(dst); }
  if (op == 1ULL) { return 20ULL + 2ULL * jit_slot_disp_bytes(dst); }
  if (op == 2ULL) { return 6ULL + jit_slot_disp_bytes(src1) + jit_slot_disp_bytes(dst); }
  if (op <= 16ULL) { return jit_binop_bytes(op, dst, src1, src2); }
  if (op <= 19ULL) {
    u64 ldb = 3ULL;
    if (op == 17ULL) { ldb = 4ULL; }
    if (op == 18ULL) { ldb = 2ULL; }
    return 9ULL + ldb + jit_slot_disp_bytes(src1) + jit_slot_disp_bytes(dst);
  }
  if (op <= 22ULL) {
    u64 stb = 3ULL;
    if (op == 20ULL || op == 21ULL) { stb = 2ULL; }
    return 9ULL + stb + jit_slot_disp_bytes(src1) + jit_slot_disp_bytes(src2);
  }
  if (op == 23ULL) { return 5ULL; }
  if (op == 24ULL) { return 13ULL + jit_slot_disp_bytes(src1); }
  if (op == 25ULL) { return 78ULL + jit_slot_disp_bytes(src1) + jit_slot_disp_bytes(dst); }
  if (op == 26ULL) { return 4ULL + jit_slot_disp_bytes(src1); }
  if (op == 27ULL) { return 29ULL + jit_slot_disp_bytes(src1); }
  if (op == 28ULL) { return 10ULL; }
  return 5ULL;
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

u64 jit_emit_instr(u8 *out, u64 pos, u64 w, u64 jmp_tgt, u64 call_tgt) {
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
    pos = jit_emit_rel32(out, pos, cur + 14ULL + d1, 6ULL, 133ULL);
    pos = jit_emit_le(out, pos, 0x820FC13948ULL, 5ULL);
    return jit_emit_rel32(out, pos, cur + 23ULL + d1, 6ULL, 133ULL);
  }
  if (op == 28ULL) {
    pos = jit_emit_le(out, pos, 0x840F00FC8349ULL, 6ULL);
    return jit_emit_rel32(out, pos, cur + 4ULL, 6ULL, 133ULL);
  }
  pos = jit_emit_le(out, pos, 0xE9ULL, 1ULL);
  return jit_emit_rel32(out, pos, cur, 5ULL, 133ULL);
}

u64 jit_validate_header_mod(const u8 *mod_ptr, u64 mod_len) {
  if (mod_len >= 268435456ULL) { return 0ULL; }
  if ((mod_len & 7ULL) != 0ULL) { return 0ULL; }
  u64 total_words = mod_len >> 3ULL;
  if (total_words < 2ULL) { return 0ULL; }
  u64 w0 = jit_load_le64(mod_ptr, 0ULL);
  u64 w1 = jit_load_le64(mod_ptr, 8ULL);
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
    u64 hdr = jit_load_le64(mod_ptr, word_idx * 8ULL);
    u64 num_args = hdr & 0xFFULL;
    u64 num_regs = (hdr >> 8ULL) & 0xFFULL;
    u64 reserved = (hdr >> 16ULL) & 0xFFFFULL;
    u64 code_len = hdr >> 32ULL;
    if (reserved != 0ULL) { return 0ULL; }
    if (code_len > total_words - (word_idx + 1ULL)) { return 0ULL; }
    if (num_args > num_regs) { return 0ULL; }
    if (num_regs > 255ULL) { return 0ULL; }
    if (fi == 0ULL) {
      if (num_args != 6ULL || num_regs < 6ULL) { return 0ULL; }
    }
    word_idx = word_idx + 1ULL + code_len;
    fi = fi + 1ULL;
  }
  if (word_idx != total_words) { return 0ULL; }
  return 1ULL;
}

u64 jit_find_fn(const u8 *mod_ptr, u64 target_idx) {
  u64 word_idx = 2ULL;
  u64 fi = 0ULL;
  while (fi < target_idx) {
    u64 hdr = jit_load_le64(mod_ptr, word_idx * 8ULL);
    u64 code_len = hdr >> 32ULL;
    word_idx = word_idx + 1ULL + code_len;
    fi = fi + 1ULL;
  }
  return word_idx;
}

u64 jit_instr_valid_raw(const u8 *mod_ptr, u64 num_fns, u64 nr, u64 code_len, u64 w) {
  u64 op = w & 0xFFULL;
  u64 dst = (w >> 8ULL) & 0xFFULL;
  u64 src1 = (w >> 16ULL) & 0xFFULL;
  u64 src2 = (w >> 24ULL) & 0xFFULL;
  u64 imm = w >> 32ULL;
  if (op <= 1ULL) {
    if (dst < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op == 2ULL) {
    if (dst < nr && src1 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op <= 16ULL) {
    if (dst < nr && src1 < nr && src2 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op <= 19ULL) {
    if (dst < nr && src1 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op <= 22ULL) {
    if (src1 < nr && src2 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op == 23ULL) {
    if (imm < code_len) { return 1ULL; }
    return 0ULL;
  }
  if (op == 24ULL) {
    if (src1 < nr && imm < code_len) { return 1ULL; }
    return 0ULL;
  }
  if (op == 25ULL) {
    if (dst >= nr) { return 0ULL; }
    if (imm >= num_fns) { return 0ULL; }
    u64 c_off = jit_find_fn(mod_ptr, imm);
    u64 c_hdr = jit_load_le64(mod_ptr, c_off * 8ULL);
    u64 c_na = c_hdr & 0xFFULL;
    if (src2 == c_na && src1 + src2 <= nr) { return 1ULL; }
    return 0ULL;
  }
  if (op == 26ULL || op == 27ULL) {
    if (src1 < nr) { return 1ULL; }
    return 0ULL;
  }
  if (op == 28ULL || op == 29ULL) { return 1ULL; }
  return 0ULL;
}

u64 jit_is_guarded_op(u64 op) {
  if ((op >= 17ULL && op <= 22ULL) || op == 25ULL) { return 1ULL; }
  return 0ULL;
}

u64 jit_mem_width(u64 op) {
  if (op == 17ULL || op == 20ULL) { return 1ULL; }
  if (op == 18ULL || op == 21ULL) { return 4ULL; }
  if (op == 19ULL || op == 22ULL) { return 8ULL; }
  return 0ULL;
}

u64 jit_is_module_ok(const u8 *mod_ptr, u64 num_fns) {
  u64 word_idx = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    u64 hdr = jit_load_le64(mod_ptr, word_idx * 8ULL);
    u64 nr = (hdr >> 8ULL) & 0xFFULL;
    u64 code_len = hdr >> 32ULL;
    if (code_len == 0ULL) { return 0ULL; }
    u64 code_start = word_idx + 1ULL;
    u64 last_w = jit_load_le64(mod_ptr, (code_start + code_len - 1ULL) * 8ULL);
    u64 last_op = last_w & 0xFFULL;
    if (last_op != 23ULL && last_op != 26ULL && last_op != 29ULL) { return 0ULL; }
    u64 pc = 0ULL;
    while (pc < code_len) {
      u64 w = jit_load_le64(mod_ptr, (code_start + pc) * 8ULL);
      if (jit_instr_valid_raw(mod_ptr, num_fns, nr, code_len, w) == 0ULL) { return 0ULL; }
      u64 op = w & 0xFFULL;
      u64 src1 = (w >> 16ULL) & 0xFFULL;
      u64 imm = w >> 32ULL;
      if (jit_is_guarded_op(op) != 0ULL) {
        if (pc == 0ULL) { return 0ULL; }
        u64 pw = jit_load_le64(mod_ptr, (code_start + pc - 1ULL) * 8ULL);
        if (op == 25ULL) {
          if (pw != 28ULL) { return 0ULL; }
        } else {
          u64 mw = jit_mem_width(op);
          u64 exp_pw = 27ULL | (src1 << 16ULL) | (mw << 32ULL);
          if (pw != exp_pw) { return 0ULL; }
        }
      }
      if (op == 23ULL || op == 24ULL) {
        u64 tw = jit_load_le64(mod_ptr, (code_start + imm) * 8ULL);
        u64 top = tw & 0xFFULL;
        if (jit_is_guarded_op(top) != 0ULL) { return 0ULL; }
      }
      pc = pc + 1ULL;
    }
    word_idx = code_start + code_len;
    fi = fi + 1ULL;
  }
  return 1ULL;
}

u64 jit_x64_pass1(const u8 *mod_ptr, u64 total_words, u64 num_fns,
                  u64 wrap_mode, u64 *work_ptr) {
  u64 cur = 159ULL;
  u64 word_idx = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    work_ptr[1ULL + total_words + fi] = cur;
    work_ptr[1ULL + word_idx] = cur;
    u64 hdr = jit_load_le64(mod_ptr, word_idx * 8ULL);
    u64 na = hdr & 0xFFULL;
    u64 nr = (hdr >> 8ULL) & 0xFFULL;
    u64 code_len = hdr >> 32ULL;
    cur = cur + 38ULL + jit_slot_disp_bytes(na);
    u64 code_start = word_idx + 1ULL;
    u64 pc = 0ULL;
    while (pc < code_len) {
      u64 wi = code_start + pc;
      work_ptr[1ULL + wi] = cur;
      u64 w = jit_load_le64(mod_ptr, wi * 8ULL);
      u64 op = w & 0xFFULL;
      u64 dst = (w >> 8ULL) & 0xFFULL;
      u64 src1 = (w >> 16ULL) & 0xFFULL;
      u64 src2 = (w >> 24ULL) & 0xFFULL;
      if (wrap_mode == 0ULL) {
        cur = cur + jit_instr_bytes(op, dst, src1, src2);
      } else {
        if (jit_instr_valid_raw(mod_ptr, num_fns, nr, code_len, w) == 0ULL) {
          cur = cur + 5ULL;
        } else {
          if (op >= 17ULL && op <= 22ULL) {
            cur = cur + jit_instr_bytes(27ULL, 0ULL, src1, 0ULL);
            cur = cur + jit_instr_bytes(op, dst, src1, src2);
          } else {
            if (op == 25ULL) {
              cur = cur + 10ULL;
              cur = cur + jit_instr_bytes(op, dst, src1, src2);
            } else {
              cur = cur + jit_instr_bytes(op, dst, src1, src2);
            }
          }
        }
      }
      pc = pc + 1ULL;
    }
    if (wrap_mode != 0ULL) {
      cur = cur + 5ULL;
    }
    word_idx = code_start + code_len;
    fi = fi + 1ULL;
  }
  return cur;
}

u64 jit_x64_pass2(const u8 *mod_ptr, u64 total_words, u64 wrap_mode,
                  u8 *out_ptr, const u64 *work_ptr) {
  u64 w0 = jit_load_le64(mod_ptr, 0ULL);
  u64 w1 = jit_load_le64(mod_ptr, 8ULL);
  u64 num_fns = w0 >> 32ULL;
  u64 max_depth = w1 >> 32ULL;
  u64 pos = jit_emit_entry_stub(out_ptr, max_depth);
  u64 word_idx = 2ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    u64 hdr = jit_load_le64(mod_ptr, word_idx * 8ULL);
    u64 na = hdr & 0xFFULL;
    u64 nr = (hdr >> 8ULL) & 0xFFULL;
    u64 code_len = hdr >> 32ULL;
    pos = jit_emit_fn_prologue(out_ptr, pos, na, nr);
    u64 code_start = word_idx + 1ULL;
    u64 pc = 0ULL;
    while (pc < code_len) {
      u64 wi = code_start + pc;
      u64 w = jit_load_le64(mod_ptr, wi * 8ULL);
      u64 op = w & 0xFFULL;
      u64 src1 = (w >> 16ULL) & 0xFFULL;
      u64 imm = w >> 32ULL;
      if (wrap_mode == 0ULL) {
        u64 jtgt = 0ULL;
        u64 ctgt = 0ULL;
        if (op == 23ULL || op == 24ULL) {
          jtgt = work_ptr[1ULL + code_start + imm];
        }
        if (op == 25ULL) {
          ctgt = work_ptr[1ULL + total_words + imm];
        }
        pos = jit_emit_instr(out_ptr, pos, w, jtgt, ctgt);
      } else {
        if (jit_instr_valid_raw(mod_ptr, num_fns, nr, code_len, w) == 0ULL) {
          pos = jit_emit_instr(out_ptr, pos, 29ULL, 0ULL, 0ULL);
        } else {
          if (op >= 17ULL && op <= 22ULL) {
            u64 mw = jit_mem_width(op);
            u64 cm_w = 27ULL | (src1 << 16ULL) | (mw << 32ULL);
            pos = jit_emit_instr(out_ptr, pos, cm_w, 0ULL, 0ULL);
            pos = jit_emit_instr(out_ptr, pos, w, 0ULL, 0ULL);
          } else {
            if (op == 25ULL) {
              u64 ctgt = work_ptr[1ULL + total_words + imm];
              pos = jit_emit_instr(out_ptr, pos, 28ULL, 0ULL, 0ULL);
              pos = jit_emit_instr(out_ptr, pos, w, 0ULL, ctgt);
            } else {
              u64 jtgt = 0ULL;
              if (op == 23ULL || op == 24ULL) {
                jtgt = work_ptr[1ULL + code_start + imm];
              }
              pos = jit_emit_instr(out_ptr, pos, w, jtgt, 0ULL);
            }
          }
        }
      }
      pc = pc + 1ULL;
    }
    if (wrap_mode != 0ULL) {
      pos = jit_emit_instr(out_ptr, pos, 29ULL, 0ULL, 0ULL);
    }
    word_idx = code_start + code_len;
    fi = fi + 1ULL;
  }
  return pos;
}

u64 jit_x64_emit_lqb0(const u8 *mod_ptr, u64 mod_len, u8 *out_ptr, u64 out_cap,
                      u64 *work_ptr, u64 work_words) {
  if (work_words < 1ULL) { return 2ULL; }
  if (jit_validate_header_mod(mod_ptr, mod_len) == 0ULL) {
    if (out_cap < 203ULL) { return 2ULL; }
    u64 p = jit_emit_entry_stub(out_ptr, 0ULL);
    p = jit_emit_fn_prologue(out_ptr, p, 6ULL, 6ULL);
    p = jit_emit_instr(out_ptr, p, 29ULL, 0ULL, 0ULL);
    work_ptr[0] = p;
    return 0ULL;
  }
  u64 total_words = mod_len >> 3ULL;
  if (work_words < 1ULL + 2ULL * total_words) { return 2ULL; }
  u64 w0 = jit_load_le64(mod_ptr, 0ULL);
  u64 num_fns = w0 >> 32ULL;
  u64 wrap_mode = 1ULL;
  if (jit_is_module_ok(mod_ptr, num_fns) != 0ULL) {
    wrap_mode = 0ULL;
  }
  u64 total_bytes = jit_x64_pass1(mod_ptr, total_words, num_fns, wrap_mode, work_ptr);
  if (total_bytes >= 1073741824ULL) { return 1ULL; }
  if (out_cap < total_bytes) { return 2ULL; }
  u64 emitted = jit_x64_pass2(mod_ptr, total_words, wrap_mode, out_ptr, work_ptr);
  work_ptr[0] = emitted;
  return 0ULL;
}
"

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
