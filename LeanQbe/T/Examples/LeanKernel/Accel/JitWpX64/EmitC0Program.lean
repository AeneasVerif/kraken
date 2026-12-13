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
# Verified Mode-V Zero-SFI, Zero-Fuel C0 `LQBA -> x86-64` Byte Emitter (`JitWpX64.EmitC0Program`)

Pure architecture-free (`0` ISA imports, `0` `SfiWrapC0` imports, `0` externs in composed module,
`0` `stackalloc`, `<= 6` args, acyclic callees-first) Extended C0 implementation of
`JitWpX64.Lower.jitWpCompileMod`:

1. **Reuses ONLY `CoreVM.{lqb0_load_le, lqb0_store_le, lqb0_validate_mod}`** (zero `SfiWrapC0`).
2. **Strictly linear `O(total_words)` two-pass lowering**:
   - Pass 1 (`wp_x64_pass1`): fills `work[0..num_fns)` with `wpFnStartOff` and
     `work[num_fns..num_fns+total_instrs)` with `wpInstrStartOff`.
   - Pass 2 (`wp_x64_pass2`): emits exact `JitWpX64.Lower` System V AMD64 bytes (`137`-byte entry
     stub, `lowerFnPrologue`, zero-SFI/zero-fuel opcodes, `0`-byte `checkMem`/`checkDepth`/`trap`/
     `.bad`, dead-code target clamping matching `wpJmpTarget`/`wpCallTarget`).
3. **Unified 6-arg Stage-T2 C ABI entrypoint**
   `jitwpx64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`:
   - `0` (`OK`): `out[0..total_bytes)` holds exact `encodeJitInstrs (lowerWpMod m)` bytes;
     `work[0..3]` holds `[total_bytes, m.outLen, m.maxDepth, 1]`.
   - `1` (`CODE_TOO_LARGE`): `wpTotalX64Bytes m >= 2^30`; `work[0..3]` populated.
   - `2` (`OUT_TOO_SMALL`): `out_cap < total_bytes`; `work[0..3]` populated (`work[0] = needed`).
   - `3` (`WORK_TOO_SMALL`): `work_cap_bytes / 8 < max 4 (mod_len / 8)`; `work[0..3]` zeroed when
     `>= 32` B.
   - `4` (`INVALID_MOD`): `lqb0_validate_mod == 0`; `work[0..3]` zeroed when `>= 32` B.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

public section

run_cmd
  elabC0Module (some `jitWpX64Backend) (emitModule := false)
    (forceExpose := true) (emitWf := true) "
extern u64 lqb0_load_le(const u8 *buf, u64 addr, u64 w);
extern void lqb0_store_le(u8 *buf, u64 addr, u64 val, u64 w);
extern u64 lqb0_validate_mod(const u8 *mod_ptr, u64 mod_len);

u64 wp_emit_le(u8 *out, u64 pos, u64 val, u64 w) {
  lqb0_store_le(out, pos, val, w);
  return pos + w;
}

u64 wp_slot_disp_bytes(u64 r) {
  u64 idx = r & 255ULL;
  if (idx == 0ULL) { return 0ULL; }
  if (idx <= 15ULL) { return 1ULL; }
  return 4ULL;
}

u64 wp_emit_r15_op(u8 *out, u64 pos, u64 opc, u64 reg3, u64 slot) {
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
  pos = wp_emit_le(out, pos, hdr, 3ULL);
  if (db > 0ULL) {
    pos = wp_emit_le(out, pos, disp, db);
  }
  return pos;
}

u64 wp_emit_rel32(u8 *out, u64 pos, u64 from_off, u64 ins_len, u64 to_off) {
  u64 delta = to_off - (from_off + ins_len);
  return wp_emit_le(out, pos, delta & 0xFFFFFFFFULL, 4ULL);
}

u64 wp_emit_entry_stub(u8 *out, u64 out_len) {
  u64 p = 0ULL;
  p = wp_emit_le(out, p, 0x8949D38948574153ULL, 8ULL);
  p = wp_emit_le(out, p, 0x48DA8948C7894DC9ULL, 8ULL);
  p = wp_emit_le(out, p, 0x840F00F98348F189ULL, 8ULL);
  p = wp_emit_le(out, p, 0x07B60F4800000017ULL, 8ULL);
  p = wp_emit_le(out, p, 0x834801C783480288ULL, 8ULL);
  p = wp_emit_le(out, p, 0xDFE901E9834801C2ULL, 8ULL);
  p = wp_emit_le(out, p, 0x2948C9894CFFFFFFULL, 8ULL);
  p = wp_emit_le(out, p, 0x834800000000B8F1ULL, 8ULL);
  p = wp_emit_le(out, p, 0x0000000F840F00F9ULL, 8ULL);
  p = wp_emit_le(out, p, 0x834801C283480288ULL, 8ULL);
  p = wp_emit_le(out, p, 0x49FFFFFFE7E901E9ULL, 8ULL);
  p = wp_emit_le(out, p, 0x89490000000007C7ULL, 8ULL);
  p = wp_emit_le(out, p, 0x00B8107789490877ULL, 7ULL);
  p = wp_emit_le(out, p, out_len & 0xFFFFFFFFULL, 4ULL);
  p = wp_emit_le(out, p, 0x49F0014818478949ULL, 8ULL);
  p = wp_emit_le(out, p, 0x2948CA894C204789ULL, 8ULL);
  p = wp_emit_le(out, p, 0x0004E828578949C2ULL, 8ULL);
  p = wp_emit_le(out, p, 0xC35B5F410000ULL, 6ULL);
  return p;
}

u64 wp_emit_fn_prologue(u8 *out, u64 pos, u64 num_args, u64 num_regs) {
  pos = wp_emit_r15_op(out, pos, 0x8DULL, 7ULL, num_args);
  pos = wp_emit_le(out, pos, 0xB9ULL, 1ULL);
  pos = wp_emit_le(out, pos, (num_regs - num_args) & 0xFFFFFFFFULL, 4ULL);
  pos = wp_emit_le(out, pos, 0x0014840F00F98348ULL, 8ULL);
  pos = wp_emit_le(out, pos, 0x00000007C7480000ULL, 8ULL);
  pos = wp_emit_le(out, pos, 0xE9834808C7834800ULL, 8ULL);
  pos = wp_emit_le(out, pos, 0xFFFFFFE2E901ULL, 6ULL);
  return pos;
}

u64 wp_binop_bytes(u64 op, u64 dst, u64 src1, u64 src2) {
  u64 d1 = wp_slot_disp_bytes(src1);
  u64 d2 = wp_slot_disp_bytes(src2);
  u64 dd = wp_slot_disp_bytes(dst);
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

u64 wp_instr_bytes(u64 op, u64 dst, u64 src1, u64 src2) {
  if (op == 0ULL) { return 8ULL + wp_slot_disp_bytes(dst); }
  if (op == 1ULL) { return 20ULL + 2ULL * wp_slot_disp_bytes(dst); }
  if (op == 2ULL) { return 6ULL + wp_slot_disp_bytes(src1) + wp_slot_disp_bytes(dst); }
  if (op <= 16ULL) { return wp_binop_bytes(op, dst, src1, src2); }
  if (op <= 19ULL) {
    u64 ldb = 3ULL;
    if (op == 17ULL) { ldb = 4ULL; }
    if (op == 18ULL) { ldb = 2ULL; }
    return 9ULL + ldb + wp_slot_disp_bytes(src1) + wp_slot_disp_bytes(dst);
  }
  if (op <= 22ULL) {
    u64 stb = 3ULL;
    if (op == 20ULL || op == 21ULL) { stb = 2ULL; }
    return 9ULL + stb + wp_slot_disp_bytes(src1) + wp_slot_disp_bytes(src2);
  }
  if (op == 23ULL) { return 5ULL; }
  if (op == 24ULL) { return 13ULL + wp_slot_disp_bytes(src1); }
  if (op == 25ULL) { return 70ULL + wp_slot_disp_bytes(src1) + wp_slot_disp_bytes(dst); }
  if (op == 26ULL) { return 4ULL + wp_slot_disp_bytes(src1); }
  return 0ULL;
}

u64 wp_emit_binop(u8 *out, u64 pos, u64 op, u64 dst, u64 src1, u64 src2) {
  if (op == 6ULL) {
    u64 d1 = wp_slot_disp_bytes(src1);
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 1ULL, src2);
    pos = wp_emit_le(out, pos, 0xB8ULL, 5ULL);
    pos = wp_emit_le(out, pos, 0x840F00F98348ULL, 6ULL);
    pos = wp_emit_le(out, pos, 11ULL + d1, 4ULL);
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = wp_emit_le(out, pos, 0xBAULL, 5ULL);
    pos = wp_emit_le(out, pos, 0xF1F748ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  pos = wp_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
  pos = wp_emit_r15_op(out, pos, 0x8BULL, 1ULL, src2);
  if (op == 7ULL) {
    pos = wp_emit_le(out, pos, 0x00F98348C28948ULL, 7ULL);
    pos = wp_emit_le(out, pos, 0x00000008840FULL, 6ULL);
    pos = wp_emit_le(out, pos, 0xBAULL, 5ULL);
    pos = wp_emit_le(out, pos, 0xF1F748ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 2ULL, dst);
  }
  if (op == 3ULL) {
    pos = wp_emit_le(out, pos, 0xC80148ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 4ULL) {
    pos = wp_emit_le(out, pos, 0xC82948ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 5ULL) {
    pos = wp_emit_le(out, pos, 0xC1AF0F48ULL, 4ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 8ULL) {
    pos = wp_emit_le(out, pos, 0xC82148ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 9ULL) {
    pos = wp_emit_le(out, pos, 0xC80948ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 10ULL) {
    pos = wp_emit_le(out, pos, 0xC83148ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 11ULL) {
    pos = wp_emit_le(out, pos, 0xE0D348ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 12ULL) {
    pos = wp_emit_le(out, pos, 0xE8D348ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 13ULL) {
    pos = wp_emit_le(out, pos, 0xF8D348ULL, 3ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op >= 14ULL && op <= 16ULL) {
    u64 setcc = 0xC0940FULL;
    if (op == 15ULL) { setcc = 0xC0920FULL; }
    if (op == 16ULL) { setcc = 0xC09C0FULL; }
    pos = wp_emit_le(out, pos, 0xC83948ULL, 3ULL);
    pos = wp_emit_le(out, pos, setcc, 3ULL);
    pos = wp_emit_le(out, pos, 0xC0B60F48ULL, 4ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  pos = wp_emit_le(out, pos, 0xB8ULL, 5ULL);
  return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
}

u64 wp_emit_call(u8 *out, u64 pos, u64 dst, u64 src1, u64 src2, u64 call_tgt) {
  u64 cur = pos;
  u64 d1 = wp_slot_disp_bytes(src1);
  pos = wp_emit_r15_op(out, pos, 0x8DULL, 7ULL, src1);
  pos = wp_emit_le(out, pos, 0x00000800B78D49ULL, 7ULL);
  pos = wp_emit_le(out, pos, 0xB9ULL, 1ULL);
  pos = wp_emit_le(out, pos, src2 & 255ULL, 4ULL);
  pos = wp_emit_le(out, pos, 0x17840F00F98348ULL, 7ULL);
  pos = wp_emit_le(out, pos, 0x078B48000000ULL, 6ULL);
  pos = wp_emit_le(out, pos, 0x08C78348068948ULL, 7ULL);
  pos = wp_emit_le(out, pos, 0x01E9834808C68348ULL, 8ULL);
  pos = wp_emit_le(out, pos, 0xFFFFFFDFE9ULL, 5ULL);
  pos = wp_emit_le(out, pos, 0xE800000800C78149ULL, 8ULL);
  pos = wp_emit_rel32(out, pos, cur + 55ULL + d1, 5ULL, call_tgt);
  pos = wp_emit_le(out, pos, 0x00000800EF8149ULL, 7ULL);
  return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
}

u64 wp_emit_instr(u8 *out, u64 pos, u64 w, u64 jmp_tgt, u64 call_tgt) {
  u64 cur = pos;
  u64 op = w & 0xFFULL;
  u64 dst = (w >> 8ULL) & 0xFFULL;
  u64 src1 = (w >> 16ULL) & 0xFFULL;
  u64 src2 = (w >> 24ULL) & 0xFFULL;
  u64 imm = w >> 32ULL;
  if (op == 0ULL) {
    pos = wp_emit_le(out, pos, 0xB8ULL, 1ULL);
    pos = wp_emit_le(out, pos, imm, 4ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 1ULL) {
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 0ULL, dst);
    pos = wp_emit_le(out, pos, 0xBAC089ULL, 3ULL);
    pos = wp_emit_le(out, pos, imm, 4ULL);
    pos = wp_emit_le(out, pos, 0xD0094820E2C148ULL, 7ULL);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op == 2ULL) {
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op <= 16ULL) {
    return wp_emit_binop(out, pos, op, dst, src1, src2);
  }
  if (op <= 19ULL) {
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = wp_emit_le(out, pos, 0xD80148ULL, 3ULL);
    if (op == 17ULL) {
      pos = wp_emit_le(out, pos, 0x00B60F48ULL, 4ULL);
    } else {
      if (op == 18ULL) {
        pos = wp_emit_le(out, pos, 0x008BULL, 2ULL);
      } else {
        pos = wp_emit_le(out, pos, 0x008B48ULL, 3ULL);
      }
    }
    return wp_emit_r15_op(out, pos, 0x89ULL, 0ULL, dst);
  }
  if (op <= 22ULL) {
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 1ULL, src2);
    pos = wp_emit_le(out, pos, 0xD80148ULL, 3ULL);
    if (op == 20ULL) { return wp_emit_le(out, pos, 0x0888ULL, 2ULL); }
    if (op == 21ULL) { return wp_emit_le(out, pos, 0x0889ULL, 2ULL); }
    return wp_emit_le(out, pos, 0x088948ULL, 3ULL);
  }
  if (op == 23ULL) {
    pos = wp_emit_le(out, pos, 0xE9ULL, 1ULL);
    return wp_emit_rel32(out, pos, cur, 5ULL, jmp_tgt);
  }
  if (op == 24ULL) {
    u64 d1 = wp_slot_disp_bytes(src1);
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    pos = wp_emit_le(out, pos, 0x850F00F88348ULL, 6ULL);
    return wp_emit_rel32(out, pos, cur + 7ULL + d1, 6ULL, jmp_tgt);
  }
  if (op == 25ULL) {
    return wp_emit_call(out, pos, dst, src1, src2, call_tgt);
  }
  if (op == 26ULL) {
    pos = wp_emit_r15_op(out, pos, 0x8BULL, 0ULL, src1);
    return wp_emit_le(out, pos, 0xC3ULL, 1ULL);
  }
  return pos;
}

u64 wp_x64_pass1(const u8 *mod_ptr, u64 num_fns, u64 *work_ptr) {
  u64 cur = 137ULL;
  u64 word_idx = 2ULL;
  u64 instr_idx = 0ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    work_ptr[fi] = cur;
    u64 hdr = lqb0_load_le(mod_ptr, word_idx * 8ULL, 8ULL);
    u64 na = hdr & 0xFFULL;
    u64 code_len = hdr >> 32ULL;
    cur = cur + 38ULL + wp_slot_disp_bytes(na);
    u64 code_start = word_idx + 1ULL;
    u64 pc = 0ULL;
    while (pc < code_len) {
      work_ptr[num_fns + instr_idx] = cur;
      u64 w = lqb0_load_le(mod_ptr, (code_start + pc) * 8ULL, 8ULL);
      u64 op = w & 0xFFULL;
      u64 dst = (w >> 8ULL) & 0xFFULL;
      u64 src1 = (w >> 16ULL) & 0xFFULL;
      u64 src2 = (w >> 24ULL) & 0xFFULL;
      cur = cur + wp_instr_bytes(op, dst, src1, src2);
      instr_idx = instr_idx + 1ULL;
      pc = pc + 1ULL;
    }
    word_idx = code_start + code_len;
    fi = fi + 1ULL;
  }
  return cur;
}

u64 wp_x64_pass2(const u8 *mod_ptr, u64 num_fns, u8 *out_ptr, const u64 *work_ptr) {
  u64 w1 = lqb0_load_le(mod_ptr, 8ULL, 8ULL);
  u64 out_len = w1 & 0xFFFFFFFFULL;
  u64 pos = wp_emit_entry_stub(out_ptr, out_len);
  u64 word_idx = 2ULL;
  u64 instr_base = 0ULL;
  u64 fi = 0ULL;
  while (fi < num_fns) {
    u64 hdr = lqb0_load_le(mod_ptr, word_idx * 8ULL, 8ULL);
    u64 na = hdr & 0xFFULL;
    u64 nr = (hdr >> 8ULL) & 0xFFULL;
    u64 code_len = hdr >> 32ULL;
    pos = wp_emit_fn_prologue(out_ptr, pos, na, nr);
    u64 code_start = word_idx + 1ULL;
    u64 pc = 0ULL;
    while (pc < code_len) {
      u64 w = lqb0_load_le(mod_ptr, (code_start + pc) * 8ULL, 8ULL);
      u64 op = w & 0xFFULL;
      u64 imm = w >> 32ULL;
      u64 jtgt = pos;
      u64 ctgt = pos;
      if (op == 23ULL || op == 24ULL) {
        if (imm < code_len) {
          jtgt = work_ptr[num_fns + instr_base + imm];
        }
      }
      if (op == 25ULL) {
        if (imm < num_fns) {
          ctgt = work_ptr[imm];
        }
      }
      pos = wp_emit_instr(out_ptr, pos, w, jtgt, ctgt);
      pc = pc + 1ULL;
    }
    instr_base = instr_base + code_len;
    word_idx = code_start + code_len;
    fi = fi + 1ULL;
  }
  return pos;
}

u64 jitwpx64_emit(const u8 *mod_ptr, u64 mod_len, u8 *out_ptr, u64 out_cap,
                  u64 *work_ptr, u64 work_cap_bytes) {
  u64 work_words = work_cap_bytes >> 3ULL;
  if (lqb0_validate_mod(mod_ptr, mod_len) == 0ULL) {
    if (work_words >= 4ULL) {
      work_ptr[0] = 0ULL;
      work_ptr[1] = 0ULL;
      work_ptr[2] = 0ULL;
      work_ptr[3] = 0ULL;
    }
    return 4ULL;
  }
  u64 total_words = mod_len >> 3ULL;
  u64 req_words = 4ULL;
  if (total_words > 4ULL) {
    req_words = total_words;
  }
  if (work_words < req_words) {
    if (work_words >= 4ULL) {
      work_ptr[0] = 0ULL;
      work_ptr[1] = 0ULL;
      work_ptr[2] = 0ULL;
      work_ptr[3] = 0ULL;
    }
    return 3ULL;
  }
  u64 w0 = lqb0_load_le(mod_ptr, 0ULL, 8ULL);
  u64 w1 = lqb0_load_le(mod_ptr, 8ULL, 8ULL);
  u64 num_fns = w0 >> 32ULL;
  u64 out_len = w1 & 0xFFFFFFFFULL;
  u64 max_depth = w1 >> 32ULL;
  u64 total_bytes = wp_x64_pass1(mod_ptr, num_fns, work_ptr);
  u64 rc = 0ULL;
  if (total_bytes >= 1073741824ULL) {
    rc = 1ULL;
  } else {
    if (out_cap < total_bytes) {
      rc = 2ULL;
    } else {
      wp_x64_pass2(mod_ptr, num_fns, out_ptr, work_ptr);
      rc = 0ULL;
    }
  }
  work_ptr[0] = total_bytes;
  work_ptr[1] = out_len;
  work_ptr[2] = max_depth;
  work_ptr[3] = 1ULL;
  return rc;
}
"

/-- Composed 17-function Mode-V zero-SFI C0 `LQBA -> x86-64` emitter function list
(`3` reused `CoreVM` wire helpers + `14` Mode-V x86-64 backend functions). -/
@[expose] def jitWpX64Emit_fns : List Fn :=
  [CoreVM.lqb0_load_le, CoreVM.lqb0_store_le, CoreVM.lqb0_validate_mod] ++ jitWpX64Backend_fns

/-- Closed 17-function Mode-V zero-SFI C0 `LQBA -> x86-64` emitter module (`0` externs,
`0` exits, `0` `SfiWrapC0`). -/
@[expose] def jitWpX64Emit_module : Module :=
  { fns := jitWpX64Emit_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
