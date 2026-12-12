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
# Verified Extended C0 `LQB0` Bytecode Interpreter (`CoreVM.Program`)

Pure architecture-free (`0` ISA imports, `0` proof/spec imports, `0` externs, `0` exits,
`0` `stackalloc`, acyclic callees-first) Extended C0 implementation of the 30-opcode (`0..29`)
`LQB0` bytecode interpreter matching `LeanQbe.T.Examples.LeanKernel.Accel.{Lqb0,InterpSpec}`:
- Exact 64-bit word-aligned wire validation (`lqb0_validate_mod`) & function lookup
  (`lqb0_find_fn`).
- Exact 6-register ABI on entry function `0`
  `(r0=inPtr=0, r1=inLen, r2=outPtr=inLen, r3=outLen, r4=scrPtr=inLen+outLen, r5=scrLen) -> rc`
  over a contiguous `[in | out | scr]` linear arena at `work_ptr + 16`.
- Exact overflow-free SFI bounds checks (`width > arena_len || addr > arena_len - width`) and
  bounded call-frame stack (`depth < max_depth ≤ 256`, `260` `u64` slots per frame).
- 6-register C ABI entry point `lqb0_exec(mod_ptr, mod_len, in_ptr, in_len, work_ptr, cfg_ptr)`
  returning status `0` (`OK`), `1` (`STUCK`), `2` (`OUT_OF_FUEL`), or `3` (`WORK_TOO_SMALL`), and
  writing `(rc, out_len)` to `work_ptr[0..15]` and final `[in | out | scr]` bytes to
  `work_ptr[16 .. 16 + arena_len)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

open LeanQbe.T LeanQbe.T.Frontend.C0

public section

run_cmd elabC0Module (some `coreVm) (forceExpose := true) (emitWf := true) "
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

void lqb0_copy_bytes(u8 *dst, const u8 *src, u64 len) {
  u64 i = 0ULL;
  while (i < len) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
}

void lqb0_zero_bytes(u8 *dst, u64 len) {
  u64 i = 0ULL;
  while (i < len) {
    dst[i] = 0u;
    i = i + 1ULL;
  }
}

void lqb0_copy_u64s(u64 *dst, const u64 *src, u64 count) {
  u64 i = 0ULL;
  while (i < count) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
}

void lqb0_zero_u64s(u64 *dst, u64 count) {
  u64 i = 0ULL;
  while (i < count) {
    dst[i] = 0ULL;
    i = i + 1ULL;
  }
}

u64 lqb0_eval_binop(u64 op, u64 a, u64 b) {
  if (op == 3ULL) { return a + b; }
  if (op == 4ULL) { return a - b; }
  if (op == 5ULL) { return a * b; }
  if (op == 6ULL) {
    if (b == 0ULL) { return 0ULL; }
    return a / b;
  }
  if (op == 7ULL) {
    if (b == 0ULL) { return a; }
    return a % b;
  }
  if (op == 8ULL) { return a & b; }
  if (op == 9ULL) { return a | b; }
  if (op == 10ULL) { return a ^ b; }
  if (op == 11ULL) { return a << (b & 63ULL); }
  if (op == 12ULL) { return a >> (b & 63ULL); }
  if (op == 13ULL) {
    u64 sh = b & 63ULL;
    u64 lo = a >> sh;
    if (sh == 0ULL || a < 0x8000000000000000ULL) { return lo; }
    return lo | (0ULL - (1ULL << (64ULL - sh)));
  }
  if (op == 14ULL) {
    if (a == b) { return 1ULL; }
    return 0ULL;
  }
  if (op == 15ULL) {
    if (a < b) { return 1ULL; }
    return 0ULL;
  }
  if (op == 16ULL) {
    u64 sa = a ^ 0x8000000000000000ULL;
    u64 sb = b ^ 0x8000000000000000ULL;
    if (sa < sb) { return 1ULL; }
    return 0ULL;
  }
  return 0ULL;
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

u64 lqb0_step_call(const u8 *mod_ptr, u64 num_fns, u64 max_depth,
                   u64 *vm_state, u64 w) {
  u64 cur_nr = vm_state[2];
  u64 dst = (w >> 8ULL) & 0xFFULL;
  u64 src1 = (w >> 16ULL) & 0xFFULL;
  u64 src2 = (w >> 24ULL) & 0xFFULL;
  u64 imm = w >> 32ULL;
  if (dst >= cur_nr) { return 2ULL; }
  if (imm >= num_fns) { return 2ULL; }
  u64 callee_hdr_off = lqb0_find_fn(mod_ptr, imm);
  u64 callee_hdr = lqb0_load_le(mod_ptr, callee_hdr_off * 8ULL, 8ULL);
  u64 callee_na = callee_hdr & 0xFFULL;
  u64 callee_nr = (callee_hdr >> 8ULL) & 0xFFULL;
  u64 callee_cl = callee_hdr >> 32ULL;
  if (src2 != callee_na) { return 2ULL; }
  if (src1 + src2 > cur_nr) { return 2ULL; }
  u64 depth = vm_state[4];
  if (depth >= max_depth) { return 2ULL; }
  u64 cur_base = 8ULL + depth * 260ULL;
  u64 nxt_base = cur_base + 260ULL;
  vm_state[cur_base + 256ULL] = vm_state[0];
  vm_state[cur_base + 257ULL] = vm_state[1];
  vm_state[cur_base + 258ULL] = vm_state[3] + 1ULL;
  vm_state[cur_base + 259ULL] = dst | (cur_nr << 8ULL);
  lqb0_copy_u64s(vm_state + nxt_base, vm_state + cur_base + src1, src2);
  lqb0_zero_u64s(vm_state + nxt_base + callee_na, callee_nr - callee_na);
  vm_state[0] = callee_hdr_off + 1ULL;
  vm_state[1] = callee_cl;
  vm_state[2] = callee_nr;
  vm_state[3] = 0ULL;
  vm_state[4] = depth + 1ULL;
  return 0ULL;
}

u64 lqb0_step_ret(u64 *vm_state, u64 src1) {
  u64 cur_nr = vm_state[2];
  u64 depth = vm_state[4];
  if (src1 >= cur_nr) { return 2ULL; }
  u64 rbase = 8ULL + depth * 260ULL;
  u64 rv = vm_state[rbase + src1];
  if (depth == 0ULL) {
    vm_state[5] = rv;
    return 1ULL;
  }
  u64 pdepth = depth - 1ULL;
  u64 pbase = 8ULL + pdepth * 260ULL;
  u64 pmeta = vm_state[pbase + 259ULL];
  u64 pdst = pmeta & 0xFFULL;
  u64 pnr = (pmeta >> 8ULL) & 0xFFULL;
  vm_state[0] = vm_state[pbase + 256ULL];
  vm_state[1] = vm_state[pbase + 257ULL];
  vm_state[2] = pnr;
  vm_state[3] = vm_state[pbase + 258ULL];
  vm_state[4] = pdepth;
  vm_state[pbase + pdst] = rv;
  return 0ULL;
}

u64 lqb0_step(const u8 *mod_ptr, u64 num_fns, u64 max_depth,
              u8 *arena_ptr, u64 arena_len, u64 *vm_state) {
  u64 code_off = vm_state[0];
  u64 code_len = vm_state[1];
  u64 cur_nr = vm_state[2];
  u64 pc = vm_state[3];
  u64 depth = vm_state[4];
  if (pc >= code_len) { return 2ULL; }
  u64 w = lqb0_load_le(mod_ptr, (code_off + pc) * 8ULL, 8ULL);
  u64 op = w & 0xFFULL;
  u64 dst = (w >> 8ULL) & 0xFFULL;
  u64 src1 = (w >> 16ULL) & 0xFFULL;
  u64 src2 = (w >> 24ULL) & 0xFFULL;
  u64 imm = w >> 32ULL;
  u64 rbase = 8ULL + depth * 260ULL;
  if (op == 0ULL) {
    if (dst >= cur_nr) { return 2ULL; }
    vm_state[rbase + dst] = imm;
    vm_state[3] = pc + 1ULL;
    return 0ULL;
  }
  if (op == 1ULL) {
    if (dst >= cur_nr) { return 2ULL; }
    u64 lo = vm_state[rbase + dst] & 0xFFFFFFFFULL;
    vm_state[rbase + dst] = lo | (imm << 32ULL);
    vm_state[3] = pc + 1ULL;
    return 0ULL;
  }
  if (op == 2ULL) {
    if (dst >= cur_nr || src1 >= cur_nr) { return 2ULL; }
    vm_state[rbase + dst] = vm_state[rbase + src1];
    vm_state[3] = pc + 1ULL;
    return 0ULL;
  }
  if (op <= 16ULL) {
    if (dst >= cur_nr || src1 >= cur_nr || src2 >= cur_nr) { return 2ULL; }
    u64 a = vm_state[rbase + src1];
    u64 b = vm_state[rbase + src2];
    vm_state[rbase + dst] = lqb0_eval_binop(op, a, b);
    vm_state[3] = pc + 1ULL;
    return 0ULL;
  }
  if (op <= 19ULL) {
    if (dst >= cur_nr || src1 >= cur_nr) { return 2ULL; }
    u64 width = lqb0_mem_width(op);
    u64 addr = vm_state[rbase + src1];
    if (width > arena_len || addr > arena_len - width) { return 2ULL; }
    vm_state[rbase + dst] = lqb0_load_le(arena_ptr, addr, width);
    vm_state[3] = pc + 1ULL;
    return 0ULL;
  }
  if (op <= 22ULL) {
    if (src1 >= cur_nr || src2 >= cur_nr) { return 2ULL; }
    u64 width = lqb0_mem_width(op);
    u64 addr = vm_state[rbase + src1];
    u64 val = vm_state[rbase + src2];
    if (width > arena_len || addr > arena_len - width) { return 2ULL; }
    lqb0_store_le(arena_ptr, addr, val, width);
    vm_state[3] = pc + 1ULL;
    return 0ULL;
  }
  if (op == 23ULL) {
    if (imm >= code_len) { return 2ULL; }
    vm_state[3] = imm;
    return 0ULL;
  }
  if (op == 24ULL) {
    if (src1 >= cur_nr || imm >= code_len) { return 2ULL; }
    if (vm_state[rbase + src1] == 0ULL) {
      vm_state[3] = pc + 1ULL;
    } else {
      vm_state[3] = imm;
    }
    return 0ULL;
  }
  if (op == 25ULL) {
    return lqb0_step_call(mod_ptr, num_fns, max_depth, vm_state, w);
  }
  if (op == 26ULL) {
    return lqb0_step_ret(vm_state, src1);
  }
  if (op == 27ULL) {
    if (src1 >= cur_nr) { return 2ULL; }
    u64 addr = vm_state[rbase + src1];
    if (imm > arena_len || addr > arena_len - imm) { return 2ULL; }
    vm_state[3] = pc + 1ULL;
    return 0ULL;
  }
  if (op == 28ULL) {
    if (depth >= max_depth) { return 2ULL; }
    vm_state[3] = pc + 1ULL;
    return 0ULL;
  }
  return 2ULL;
}

u64 lqb0_run(const u8 *mod_ptr, u64 num_fns, u64 max_depth,
             u8 *arena_ptr, u64 arena_len, u64 *vm_state) {
  u64 rem = vm_state[6];
  while (rem > 0ULL) {
    rem = rem - 1ULL;
    u64 res = lqb0_step(mod_ptr, num_fns, max_depth, arena_ptr, arena_len, vm_state);
    if (res == 1ULL) { return 0ULL; }
    if (res != 0ULL) { return 1ULL; }
  }
  return 2ULL;
}

u64 lqb0_exec(const u8 *mod_ptr, u64 mod_len, const u8 *in_ptr, u64 in_len,
              u8 *work_ptr, const u8 *cfg_ptr) {
  if (lqb0_validate_mod(mod_ptr, mod_len) == 0ULL) { return 1ULL; }
  u64 w0 = lqb0_load_le(mod_ptr, 0ULL, 8ULL);
  u64 w1 = lqb0_load_le(mod_ptr, 8ULL, 8ULL);
  u64 num_fns = w0 >> 32ULL;
  u64 out_len = w1 & 0xFFFFFFFFULL;
  u64 max_depth = w1 >> 32ULL;
  u64 scr_len = lqb0_load_le(cfg_ptr, 0ULL, 8ULL);
  u64 fuel = lqb0_load_le(cfg_ptr, 8ULL, 8ULL);
  u64 work_len = lqb0_load_le(cfg_ptr, 16ULL, 8ULL);
  if (in_len > 134217728ULL) { return 1ULL; }
  if (scr_len > 268435456ULL) { return 1ULL; }
  u64 arena_len = in_len + out_len + scr_len;
  if (arena_len > 268435456ULL) { return 1ULL; }
  u64 arena_aligned = ((arena_len + 7ULL) >> 3ULL) << 3ULL;
  u64 need_work = 16ULL + arena_aligned + 64ULL + (max_depth + 1ULL) * 2080ULL;
  if (work_len < need_work) { return 3ULL; }
  u8 *arena_ptr = work_ptr + 16ULL;
  u64 *vm_state = (u64 *)(work_ptr + 16ULL + arena_aligned);
  lqb0_copy_bytes(arena_ptr, in_ptr, in_len);
  lqb0_zero_bytes(arena_ptr + in_len, out_len + scr_len);
  u64 hdr0 = lqb0_load_le(mod_ptr, 16ULL, 8ULL);
  u64 nr0 = (hdr0 >> 8ULL) & 0xFFULL;
  u64 cl0 = hdr0 >> 32ULL;
  vm_state[0] = 3ULL;
  vm_state[1] = cl0;
  vm_state[2] = nr0;
  vm_state[3] = 0ULL;
  vm_state[4] = 0ULL;
  vm_state[5] = 0ULL;
  vm_state[6] = fuel;
  vm_state[7] = 0ULL;
  vm_state[8] = 0ULL;
  vm_state[9] = in_len;
  vm_state[10] = in_len;
  vm_state[11] = out_len;
  vm_state[12] = in_len + out_len;
  vm_state[13] = scr_len;
  lqb0_zero_u64s(vm_state + 14ULL, nr0 - 6ULL);
  u64 st = lqb0_run(mod_ptr, num_fns, max_depth, arena_ptr, arena_len, vm_state);
  if (st == 0ULL) {
    lqb0_store_le(work_ptr, 0ULL, vm_state[5], 8ULL);
    lqb0_store_le(work_ptr, 8ULL, out_len, 8ULL);
  }
  return st;
}
"

end

end LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
