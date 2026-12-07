#!/usr/bin/env python3
"""Adversarial C/Python soundness regression tests for SOUND-P0-8 (Shard-3 FastInterp V6 & Shim)."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
ROOT_DIR = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
if str(SCRIPTS_DIR / "perf") not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR / "perf"))

import opt_pack64_c as opc  # noqa: E402


BANNED_JIT_RE = re.compile(
    r"PROT_EXEC|\bmmap\b|\bmprotect\b|MAP_JIT|__builtin___clear_cache|dlopen\b|memfd_create\b|VirtualAlloc\b|emit_x64|emit_arm64"
)

COMMON_LEAN_STUBS_C = r"""
#include <lean/lean.h>
#include <assert.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#undef assert
#define assert(cond) do { if (!(cond)) { fprintf(stderr, "ASSERT FAILED %s:%d: %s\n", __FILE__, __LINE__, #cond); abort(); } } while (0)
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static void put_word(uint8_t *w, size_t idx, uint8_t op, uint8_t b1, uint8_t b2, uint8_t b3, uint32_t imm) {
  uint8_t *p = w + idx * 8;
  p[0] = op; p[1] = b1; p[2] = b2; p[3] = b3;
  memcpy(p + 4, &imm, 4);
}

static lean_object *mk_fn_info(uint32_t ent, uint32_t clen, uint16_t ar, uint16_t rc, uint16_t ns) {
  lean_object *fn = lean_alloc_ctor(0, 0, 16);
  lean_ctor_set_uint32(fn, 0, ent);
  lean_ctor_set_uint32(fn, 4, clen);
  lean_ctor_set_uint16(fn, 8, ar);
  lean_ctor_set_uint16(fn, 10, rc);
  lean_ctor_set_uint16(fn, 12, ns);
  return fn;
}

static lean_object *mk_cold_slots3(unsigned tag, uint16_t s0, uint16_t s1, uint16_t s2) {
  lean_object *ins = lean_alloc_ctor(tag, 0, 8);
  lean_ctor_set_uint16(ins, 0, s0);
  lean_ctor_set_uint16(ins, 2, s1);
  lean_ctor_set_uint16(ins, 4, s2);
  return ins;
}

static lean_object *mk_cold_3(unsigned tag, uint64_t f0, uint16_t s0, uint16_t s1, uint16_t s2) {
  lean_object *ins = lean_alloc_ctor(tag, 0, 16);
  lean_ctor_set_uint64(ins, 0, f0);
  lean_ctor_set_uint16(ins, 8, s0);
  lean_ctor_set_uint16(ins, 10, s1);
  lean_ctor_set_uint16(ins, 12, s2);
  return ins;
}

static lean_object *mk_cold_u8_1(unsigned tag, uint64_t f0, uint16_t s0, uint16_t s1, uint16_t s2, uint8_t a1) {
  lean_object *ins = lean_alloc_ctor(tag, 0, 16);
  lean_ctor_set_uint64(ins, 0, f0);
  lean_ctor_set_uint16(ins, 8, s0);
  lean_ctor_set_uint16(ins, 10, s1);
  lean_ctor_set_uint16(ins, 12, s2);
  lean_ctor_set_uint8(ins, 14, a1);
  return ins;
}

static lean_object *mk_cold_ldx(unsigned tag, uint64_t imm, uint64_t mask, uint16_t s0, uint16_t s1, uint16_t s2) {
  lean_object *ins = lean_alloc_ctor(tag, 0, 24);
  lean_ctor_set_uint64(ins, 0, imm);
  lean_ctor_set_uint64(ins, 8, mask);
  lean_ctor_set_uint16(ins, 16, s0);
  lean_ctor_set_uint16(ins, 18, s1);
  lean_ctor_set_uint16(ins, 20, s2);
  return ins;
}

static lean_object *mk_cold_ld8d(uint64_t imm, uint64_t mask, uint16_t s0, uint16_t s1) {
  lean_object *ins = lean_alloc_ctor(64, 0, 24);
  lean_ctor_set_uint64(ins, 0, imm);
  lean_ctor_set_uint64(ins, 8, mask);
  lean_ctor_set_uint16(ins, 16, s0);
  lean_ctor_set_uint16(ins, 18, s1);
  return ins;
}

static lean_object *mk_cold_movi(uint64_t imm, uint16_t s0) {
  lean_object *ins = lean_alloc_ctor(25, 0, 16);
  lean_ctor_set_uint64(ins, 0, imm);
  lean_ctor_set_uint16(ins, 8, s0);
  return ins;
}

static lean_object *mk_cold_sdiv0(uint64_t mask, uint16_t s0, uint16_t s1, uint16_t s2, uint8_t sh) {
  return mk_cold_u8_1(41, mask, s0, s1, s2, sh);
}

static lean_object *mk_packed_prog_ex(
    lean_object *words, lean_object *consts, lean_object *cold,
    lean_object *fns, lean_object *std_arr, uint8_t dirty_ok) {
  lean_object *empty_arr = lean_alloc_array(0, 0);
  lean_object *pp = lean_alloc_ctor(0, 7, 1);
  lean_ctor_set(pp, 0, words);
  lean_ctor_set(pp, 1, consts);
  lean_ctor_set(pp, 2, cold);
  lean_ctor_set(pp, 3, fns);
  lean_ctor_set(pp, 4, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 5, empty_arr);
  if (!std_arr) { lean_inc_ref(empty_arr); std_arr = empty_arr; }
  lean_ctor_set(pp, 6, std_arr);
  lean_ctor_set_uint8(pp, sizeof(void*) * 7, dirty_ok);
  return pp;
}

static lean_object *mk_pack_env(
    lean_object *consts, lean_object *cold, lean_object *fns, lean_object *std_arr) {
  lean_object *empty_arr = lean_alloc_array(0, 0);
  lean_object *env = lean_alloc_ctor(0, 5, 0);
  lean_ctor_set(env, 0, fns);
  lean_ctor_set(env, 1, consts);
  lean_ctor_set(env, 2, cold);
  lean_ctor_set(env, 3, empty_arr);
  if (!std_arr) { lean_inc_ref(empty_arr); std_arr = empty_arr; }
  lean_ctor_set(env, 4, std_arr);
  return env;
}

static lean_object *mk_call_bank(uint16_t rc, uint8_t dirty_ok) {
  lean_object *empty_arr = lean_alloc_array(0, 0);
  lean_object *empty_ba = lean_alloc_sarray(1, 0, 0);
  lean_object *bank = lean_alloc_ctor(0, 3, sizeof(size_t) + 4);
  lean_ctor_set(bank, 0, empty_arr);
  lean_ctor_set(bank, 1, empty_ba);
  lean_ctor_set(bank, 2, lean_box(0)); /* overflow = [] */
  lean_ctor_set_usize(bank, 3, 0);     /* depth = 0 */
  lean_ctor_set_uint16(bank, sizeof(void*) * 4, rc);
  lean_ctor_set_uint8(bank, sizeof(void*) * 4 + 2, dirty_ok);
  return bank;
}

static void expect_abort(void (*fn)(void)) {
  fflush(NULL);
  pid_t pid = fork();
  assert(pid >= 0);
  if (pid == 0) {
    fn();
    _exit(0);
  }
  int st = 0;
  assert(waitpid(pid, &st, 0) == pid);
  if (!WIFSIGNALED(st) || WTERMSIG(st) != SIGABRT) {
    fprintf(stderr, "expected SIGABRT, got status=0x%x (sig=%d)\n", st, WTERMSIG(st));
    abort();
  }
}
"""


def _make_adversarial_v6_pack64_c() -> str:
    """Synthetic Pack64VM.c with inspectable fallback sentinel & customizable packStdKernelFlat."""
    opcodes = sorted(opc.KNOWN_V6_OPCODES)
    lines = [
        "#include <lean/lean.h>",
        "LEAN_EXPORT lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_packStdKernelFlat(lean_object* x) {",
        "  if (x && !lean_is_scalar(x) && x->m_tag == LeanScalarArray) {",
        "    lean_inc_ref(x);",
        "    return x;",
        "  }",
        "  return lean_alloc_sarray(1, 0, 0);",
        "}",
        "LEAN_EXPORT lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg("
        "lean_object* v_env, lean_object* v_w, size_t v_pcByte, lean_object* v_hi, "
        "lean_object* v_mem, lean_object* v_bank) {",
        "_start:",
        "{",
        "uint8_t v_op; uint8_t v_k0; uint8_t v_eq0;",
        "v_op = lean_byte_array_uget(v_w, v_pcByte);",
    ]
    # Fallback marker: return [0xFB000000ULL | (pcByte & 0xffffULL) | (dirty << 16)]
    fallback_ret = (
        "{ uint64_t _fb = 0xFB00000000000000ULL | ((uint64_t)v_pcByte & 0xffffULL); "
        "lean_object *_c = lean_alloc_ctor(1, 2, 0); "
        "lean_ctor_set(_c, 0, lean_box_uint64(_fb)); lean_ctor_set(_c, 1, lean_box(0)); "
        "lean_object *_p = lean_alloc_ctor(0, 2, 0); "
        "lean_ctor_set(_p, 0, _c); lean_ctor_set(_p, 1, v_mem); "
        "lean_dec_ref(v_hi); lean_dec(v_bank); return _p; }"
    )
    inner = fallback_ret
    for idx in range(len(opcodes) - 1, -1, -1):
        op = opcodes[idx]
        kvar = f"v_k{idx}"
        eqvar = f"v_eq{idx}"
        decl = "" if idx == 0 else f"uint8_t {kvar}; uint8_t {eqvar};\n"
        if idx == 0:
            arm = f"if (v_pcByte == (size_t)-1) {{ v_pcByte = v_pcByte + 8ULL; goto _start; }} {fallback_ret}"
        else:
            arm = fallback_ret
        inner = (
            f"{decl}{kvar} = {op};\n"
            f"{eqvar} = lean_uint8_dec_eq(v_op, {kvar});\n"
            f"if ({eqvar} == 0) {{\n{inner}\n}} else {{\n{arm}\n}}"
        )
    lines.extend([
        inner,
        "}",
        "}",
        "LEAN_EXPORT lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg("
        "lean_object* v_pp, size_t v_pc, lean_object* v_hi, lean_object* v_mem, "
        "lean_object* v_stk, uint16_t v_retCount) {",
        "_start:",
        "{",
        "  (void)v_pp; (void)v_pc; (void)v_stk; (void)v_retCount;",
        "  lean_dec_ref(v_hi);",
        "  lean_object* c = lean_alloc_ctor(1, 2, 0);",
        "  lean_ctor_set(c, 0, lean_box_uint64(0x5AFE0001ULL));",
        "  lean_ctor_set(c, 1, lean_box(0));",
        "  lean_object* p = lean_alloc_ctor(0, 2, 0);",
        "  lean_ctor_set(p, 0, c);",
        "  lean_ctor_set(p, 1, v_mem);",
        "  return p;",
        "}",
        "}",
    ])
    return "\n".join(lines) + "\n"


def _make_synthetic_threaded_c(extra_prologue: str = "", with_nested_label: bool = False) -> str:
    header = [
        "LEAN_EXPORT lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg("
        "lean_object* v_env, lean_object* v_w, size_t v_pc, lean_object* v_hi, "
        "lean_object* v_mem, lean_object* v_bank) {",
        "_start:",
        "{",
        "uint8_t v_op; uint8_t v_k0; uint8_t v_eq0;",
        extra_prologue,
        "v_op = lean_byte_array_uget(v_w, v_pc << 3);",
    ]
    inner = "goto _start;"
    for idx in range(69, -1, -1):
        kvar = f"v_k{idx}"
        eqvar = f"v_eq{idx}"
        if with_nested_label and idx == 0:
            arm = "goto v___jp_10_;"
        else:
            arm = f"v_pc = v_pc + {idx + 1}; goto _start;"
        decl = "" if idx == 0 else f"uint8_t {kvar}; uint8_t {eqvar};\n"
        inner = (
            f"{decl}{kvar} = {idx};\n"
            f"{eqvar} = lean_uint8_dec_eq(v_op, {kvar});\n"
            f"if ({eqvar} == 0) {{\n{inner}\n}} else {{\n{arm}\n}}"
        )
    tail = []
    if with_nested_label:
        tail.append(
            "v___jp_10_: {\n"
            "  if (v_pc == 0) goto inner_lbl;\n"
            "  inner_lbl: { v_pc += 1; goto _start; }\n"
            "}"
        )
    tail.append("}\n}")
    return "\n".join(header + [inner] + tail) + "\n"


V6_HARNESS_C = COMMON_LEAN_STUBS_C + r"""
LEAN_EXPORT LEAN_ATTR_MALLOC lean_object *lean_alloc_small_object_core(unsigned sz) {
  size_t asz = ((size_t)sz + 7u) & ~(size_t)7u;
  lean_object *o = (lean_object *)calloc(1, asz ? asz : 8u);
  o->m_cs_sz = (uint16_t)asz;
  return o;
}
LEAN_EXPORT lean_object *lean_alloc_object(size_t sz) { return (lean_object *)calloc(1, sz ? sz : 8u); }
LEAN_EXPORT void lean_free_object(lean_object *o) { free(o); }
LEAN_EXPORT void lean_dec_ref_cold(lean_object *o) {
  if (lean_is_scalar(o) || o->m_rc <= 0) return;
  if (--o->m_rc > 0) return;
  if (o->m_tag <= LeanMaxCtorTag) {
    for (unsigned i = 0; i < o->m_other; i++) lean_dec(lean_ctor_obj_cptr(o)[i]);
  } else if (o->m_tag == LeanArray) {
    lean_array_object *a = lean_to_array(o);
    for (size_t i = 0; i < a->m_size; i++) lean_dec(a->m_data[i]);
  }
  free(o);
}
LEAN_EXPORT void lean_internal_panic_out_of_memory(void) { abort(); }
LEAN_EXPORT void lean_internal_panic_unreachable(void) { abort(); }
LEAN_EXPORT void lean_internal_panic_rc_overflow(void) { abort(); }
LEAN_EXPORT void lean_internal_panic_overflow(void) { abort(); }
LEAN_EXPORT lean_obj_res lean_copy_sarray(lean_obj_arg a, size_t cap) {
  unsigned esz = lean_sarray_elem_size(a);
  size_t sz = lean_sarray_size(a);
  if (cap < sz) cap = sz;
  lean_obj_res r = lean_alloc_sarray(esz, sz, cap);
  if (sz) memcpy(lean_sarray_cptr(r), lean_sarray_cptr(a), sz * esz);
  lean_dec_ref(a);
  return r;
}
LEAN_EXPORT lean_obj_res lean_copy_sarray_nonlinear(lean_obj_arg a, size_t cap) {
  return lean_copy_sarray(a, cap);
}

extern lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(
    lean_object*, size_t, lean_object*, lean_object*, lean_object*, uint16_t);
extern lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg(
    lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*);

/* S3-01: Deep recursion 20,000 frames (>16384 cstack & >262144 vslots) */
static void test_s3_01_deep_recursion(void) {
  lean_object *words = lean_alloc_sarray(1, 7 * 8, 7 * 8);
  uint8_t *wb = lean_sarray_cptr(words);
  memset(wb, 0, 7 * 8);
  /* fn 0 (ent=0, len=7, ar=1, rc=1, ns=32):
   *   0: JEQI s0, 0 -> 5 (base: ret 0)
   *   1: SUBI64 s1 = s0 - 1
   *   2: CALL fn0(s1) -> s2
   *   3: ADDM64 s3 = s2 + s0
   *   4: RET s3
   *   5: MOVI32 s4 = 0
   *   6: RET s4
   */
  put_word(wb, 0, 1, 0, 0, 0, 5 * 8);         /* JEQI s0 == 0 -> pc 5 */
  put_word(wb, 1, 39, 1, 0, 0, 1);            /* SUBI64 s1 = s0 - 1 */
  put_word(wb, 2, 70, 1, 2, 0, 0);            /* CALL fn0, arg=s1, ret=s2 */
  put_word(wb, 3, 9, 3, 2, 0, 0);             /* ADDM64 s3 = s2 + s0 */
  put_word(wb, 4, 68, 3, 0, 0, 0);            /* RET s3 */
  put_word(wb, 5, 10, 4, 0, 0, 0);            /* MOVI32 s4 = 0 */
  put_word(wb, 6, 68, 4, 0, 0, 0);            /* RET s4 */

  lean_object *consts = lean_alloc_sarray(1, 8, 8);
  memset(lean_sarray_cptr(consts), 0, 8);
  lean_object *cold = lean_alloc_array(0, 0);
  lean_object *fns = lean_alloc_array(1, 1);
  lean_array_cptr(fns)[0] = mk_fn_info(0, 7, 1, 1, 32);
  lean_object *pp = mk_packed_prog_ex(words, consts, cold, fns, NULL, 1);

  lean_object *hi = lean_alloc_sarray(1, 32 * 8, 32 * 8);
  memset(lean_sarray_cptr(hi), 0, 32 * 8);
  uint64_t depth = 20000ULL;
  memcpy(lean_sarray_cptr(hi), &depth, 8);
  lean_object *mem = lean_alloc_sarray(1, 64, 64);
  memset(lean_sarray_cptr(mem), 0, 64);

  lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
  uint64_t got = lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0));
  uint64_t exp = depth * (depth + 1ULL) / 2ULL;
  assert(got == exp);
  lean_dec_ref(res);
  lean_dec_ref(pp);
}

/* S3-02 + S3-18: Narrow bitmasks on all loads (standalone + fused + high base wrap) */
static void test_s3_02_load_masks(void) {
  /* slots: s0 = 0 (base), s1 = 0 (idx), accumulate weighted results in s10 */
  /* ADDM + LD1 fused pattern test with mask=0x1f -> must NOT bypass mask! */
  /* LD8D high-base wrapping (0xfffffffffffffff8 + 8 == 0) */
  lean_object *words = lean_alloc_sarray(1, 18 * 8, 18 * 8);
  uint8_t *wb = lean_sarray_cptr(words);
  memset(wb, 0, 18 * 8);
  put_word(wb, 0, 255, 0, 0, 0, 0);
  put_word(wb, 1, 255, 0, 0, 0, 1);
  put_word(wb, 2, 255, 0, 0, 0, 2);
  put_word(wb, 3, 255, 0, 0, 0, 3);
  put_word(wb, 4, 255, 0, 0, 0, 4);
  put_word(wb, 5, 255, 0, 0, 0, 5);
  put_word(wb, 6, 9, 8, 0, 1, 0);
  put_word(wb, 7, 255, 0, 0, 0, 6);
  put_word(wb, 8, 255, 0, 0, 0, 7);
  put_word(wb, 9, 255, 0, 0, 0, 8);
  put_word(wb, 10, 9, 10, 2, 3, 0);
  put_word(wb, 11, 9, 10, 10, 4, 0);
  put_word(wb, 12, 9, 10, 10, 5, 0);
  put_word(wb, 13, 9, 10, 10, 6, 0);
  put_word(wb, 14, 9, 10, 10, 7, 0);
  put_word(wb, 15, 9, 10, 10, 9, 0);
  put_word(wb, 16, 9, 10, 10, 12, 0);
  put_word(wb, 17, 68, 10, 0, 0, 0);

  lean_object *cold = lean_alloc_array(9, 9);
  lean_array_cptr(cold)[0] = mk_cold_3(46, 0x7fULL, 2, 0, 0);
  lean_array_cptr(cold)[1] = mk_cold_3(47, 0x0fffULL, 3, 0, 0);
  lean_array_cptr(cold)[2] = mk_cold_3(48, 0x7fffffffULL, 4, 0, 0);
  lean_array_cptr(cold)[3] = mk_cold_3(49, 0x00ffffffffffffffULL, 5, 0, 0);
  lean_array_cptr(cold)[4] = mk_cold_ldx(62, 0ULL, 0x3fULL, 6, 0, 1);
  lean_array_cptr(cold)[5] = mk_cold_ldx(60, 0ULL, 0x00ffffffULL, 7, 0, 1);
  lean_array_cptr(cold)[6] = mk_cold_3(46, 0x1fULL, 9, 8, 0);
  lean_array_cptr(cold)[7] = mk_cold_movi(0xfffffffffffffff8ULL, 11);
  lean_array_cptr(cold)[8] = mk_cold_ld8d(8ULL, 0xffffULL, 12, 11);

  lean_object *consts = lean_alloc_sarray(1, 8, 8);
  memset(lean_sarray_cptr(consts), 0, 8);
  lean_object *fns = lean_alloc_array(1, 1);
  lean_array_cptr(fns)[0] = mk_fn_info(0, 18, 2, 1, 14);
  lean_object *pp = mk_packed_prog_ex(words, consts, cold, fns, NULL, 1);

  lean_object *hi = lean_alloc_sarray(1, 14 * 8, 14 * 8);
  memset(lean_sarray_cptr(hi), 0, 14 * 8);
  lean_object *mem = lean_alloc_sarray(1, 64, 64);
  memset(lean_sarray_cptr(mem), 0xff, 64);

  lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
  uint64_t got = lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0));
  uint64_t exp = 0x7fULL + 0x0fffULL + 0x7fffffffULL + 0x00ffffffffffffffULL + 0x3fULL + 0x00ffffffULL + 0x1fULL + 0xffffULL;
  assert(got == exp);
  lean_dec_ref(res);
  lean_dec_ref(pp);
}

/* S3-03: ST4I clobber where movI overwrites base register before address read */
static void test_s3_03_st4i_clobber(void) {
  lean_object *words = lean_alloc_sarray(1, 6 * 8, 6 * 8);
  uint8_t *wb = lean_sarray_cptr(words);
  memset(wb, 0, 6 * 8);
  /* s0=base=8, s1=idx=1:
   *   0: SHLI s2 = s1 << 2        (4)
   *   1: ADDM s3 = s0 + s2        (12; s3 dead after st4)
   *   2: MOVI s0 = 0x12345678     (clobbers base register s0! s0 IS live!)
   *   3: ST4  mem[s3] = s0
   *   4: LD4  s4 = mem[s0 - 0x12345678 + 12] -> instead read mem[12] via ADDI? Simply return s0 (=0x12345678) & check mem[12] in mout!
   */
  put_word(wb, 0, 29, 2, 1, 2, 0);             /* SHLI s2 = s1 << 2 */
  put_word(wb, 1, 9, 3, 0, 2, 0);              /* ADDM s3 = s0 + s2 */
  put_word(wb, 2, 10, 0, 0, 0, 0x12345678U);   /* MOVI s0 = 0x12345678 */
  put_word(wb, 3, 6, 0, 3, 0, 0);              /* ST4 s0 -> mem[s3] */
  put_word(wb, 4, 68, 0, 0, 0, 0);             /* RET s0 */
  put_word(wb, 5, 68, 0, 0, 0, 0);

  lean_object *consts = lean_alloc_sarray(1, 8, 8);
  memset(lean_sarray_cptr(consts), 0, 8);
  lean_object *cold = lean_alloc_array(0, 0);
  lean_object *fns = lean_alloc_array(1, 1);
  lean_array_cptr(fns)[0] = mk_fn_info(0, 5, 2, 1, 6);
  lean_object *pp = mk_packed_prog_ex(words, consts, cold, fns, NULL, 1);

  lean_object *hi = lean_alloc_sarray(1, 6 * 8, 6 * 8);
  memset(lean_sarray_cptr(hi), 0, 6 * 8);
  uint64_t args[2] = { 8ULL, 1ULL };
  memcpy(lean_sarray_cptr(hi), args, 16);
  lean_object *mem = lean_alloc_sarray(1, 64, 64);
  memset(lean_sarray_cptr(mem), 0, 64);

  lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
  uint64_t rv = lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0));
  uint32_t stored = 0;
  memcpy(&stored, lean_sarray_cptr(lean_ctor_get(res, 1)) + 12, 4);
  assert(rv == 0x12345678ULL);
  assert(stored == 0x12345678U);
  lean_dec_ref(res);
  lean_dec_ref(pp);
}

/* S3-04: sdiv0(INT64_MIN, -1) and sh=32 non-canonical zero divisor + fail-closed sdiv */
static lean_object *run_cold_binary_op(unsigned cold_tag, uint64_t a, uint64_t b, uint8_t sh) {
  lean_object *words = lean_alloc_sarray(1, 2 * 8, 2 * 8);
  uint8_t *wb = lean_sarray_cptr(words);
  memset(wb, 0, 2 * 8);
  put_word(wb, 0, 255, 0, 0, 0, 0);
  put_word(wb, 1, 68, 2, 0, 0, 0);
  lean_object *consts = lean_alloc_sarray(1, 8, 8);
  memset(lean_sarray_cptr(consts), 0, 8);
  lean_object *cold = lean_alloc_array(1, 1);
  lean_array_cptr(cold)[0] = mk_cold_sdiv0(~0ULL, 2, 0, 1, sh);
  if (cold_tag != 41) {
    lean_object *old = lean_array_cptr(cold)[0];
    lean_dec_ref(old);
    lean_array_cptr(cold)[0] = (cold_tag == 37 || cold_tag == 39)
        ? mk_cold_u8_1(cold_tag, ~0ULL, 2, 0, 1, sh)
        : mk_cold_slots3(cold_tag, 2, 0, 1);
  }
  lean_object *fns = lean_alloc_array(1, 1);
  lean_array_cptr(fns)[0] = mk_fn_info(0, 2, 2, 1, 4);
  lean_object *pp = mk_packed_prog_ex(words, consts, cold, fns, NULL, 1);
  lean_object *hi = lean_alloc_sarray(1, 4 * 8, 4 * 8);
  memset(lean_sarray_cptr(hi), 0, 4 * 8);
  uint64_t args[2] = { a, b };
  memcpy(lean_sarray_cptr(hi), args, 16);
  lean_object *mem = lean_alloc_sarray(1, 16, 16);
  memset(lean_sarray_cptr(mem), 0, 16);
  lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
  lean_dec_ref(pp);
  return res;
}

static void abort_sdiv_ovf(void) { (void)run_cold_binary_op(37, (uint64_t)INT64_MIN, ~0ULL, 0); }
static void abort_sdiv_zero(void) { (void)run_cold_binary_op(37, 10ULL, 0ULL, 0); }
static void abort_udiv_zero(void) { (void)run_cold_binary_op(36, 10ULL, 0ULL, 0); }

static void test_s3_04_sdiv0_and_sdiv(void) {
  lean_object *r1 = run_cold_binary_op(41, (uint64_t)INT64_MIN, ~0ULL, 0);
  assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(r1, 0), 0)) == (uint64_t)INT64_MIN);
  lean_dec_ref(r1);

  /* Non-canonical b = 0x100000000ULL with sh = 32 sign-extends to 0: must return 0 without SIGFPE */
  lean_object *r2 = run_cold_binary_op(41, 100ULL, 0x100000000ULL, 32);
  assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(r2, 0), 0)) == 0ULL);
  lean_dec_ref(r2);

  expect_abort(abort_sdiv_ovf);
  expect_abort(abort_sdiv_zero);
  expect_abort(abort_udiv_zero);
}

/* S3-05: 70-BB CFG convergence + ret_count = 6 multi-return DCE */
static void test_s3_05_liveness_and_rc6(void) {
  /* Part A: ret_count = 6 computing slots 10..15 cleanly via pure ADDI */
  {
    lean_object *words = lean_alloc_sarray(1, 7 * 8, 7 * 8);
    uint8_t *wb = lean_sarray_cptr(words);
    memset(wb, 0, 7 * 8);
    for (uint8_t k = 0; k < 6; k++) put_word(wb, k, 11, (uint8_t)(10 + k), 0, 0, (uint32_t)(k + 1));
    put_word(wb, 6, 68, 10, 0, 0, 0); /* RET s10..s15 */
    lean_object *consts = lean_alloc_sarray(1, 8, 8);
    memset(lean_sarray_cptr(consts), 0, 8);
    lean_object *fns = lean_alloc_array(1, 1);
    lean_array_cptr(fns)[0] = mk_fn_info(0, 7, 1, 6, 20);
    lean_object *pp = mk_packed_prog_ex(words, consts, lean_alloc_array(0, 0), fns, NULL, 1);
    lean_object *hi = lean_alloc_sarray(1, 20 * 8, 20 * 8);
    memset(lean_sarray_cptr(hi), 0, 20 * 8);
    uint64_t x0 = 100ULL;
    memcpy(lean_sarray_cptr(hi), &x0, 8);
    lean_object *mem = lean_alloc_sarray(1, 16, 16);
    memset(lean_sarray_cptr(mem), 0, 16);
    lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 6);
    lean_object *cur = lean_ctor_get(res, 0);
    for (uint64_t k = 0; k < 6; k++) {
      assert(!lean_is_scalar(cur));
      assert(lean_unbox_uint64(lean_ctor_get(cur, 0)) == 101ULL + k);
      cur = lean_ctor_get(cur, 1);
    }
    lean_dec_ref(res);
    lean_dec_ref(pp);
  }
  /* Part B: 70-BB chain in reverse physical layout forcing >64 forward convergence sweeps */
  {
    /* Layout: block 0 (at pc 0) jumps to block 69 (pc 138), block k defines pure s10+.. or jumps backward to k-1:
     * Simplest >64-sweep backward-ordered chain:
     *   entry BB 0 sets s2 = 42, jmps to BB 69 at pc 2.
     *   For b = 1..69 (at pc = b*2): if b == 1: MOV s3=s2; RET s3.
     *   else: JEQI s0, 999 -> pc_next_b-1; ADDI s2 = s2 + 1; JMP prev_b.
     */
    size_t nblocks = 70;
    size_t nw = nblocks * 3;
    lean_object *words = lean_alloc_sarray(1, nw * 8, nw * 8);
    uint8_t *wb = lean_sarray_cptr(words);
    memset(wb, 0, nw * 8);
    /* Block 0 (pc 0..2): MOVI s2 = 10; MOVI s9 = 0 (poison if stale); JMP block 69 */
    put_word(wb, 0, 10, 2, 0, 0, 10);
    put_word(wb, 1, 45, 0, 0, 0, (uint32_t)((nblocks - 1) * 3 * 8));
    put_word(wb, 2, 68, 2, 0, 0, 0);
    /* Block 1 (pc 3..5): ADD s2 = s2 + 1; RET s2 */
    put_word(wb, 3, 11, 2, 2, 0, 1);
    put_word(wb, 4, 68, 2, 0, 0, 0);
    put_word(wb, 5, 68, 2, 0, 0, 0);
    /* Blocks 2..69 (pc = b*3): ADDI s2 = s2 + 1; JEQI s0, 9999 -> b*3+3; JMP (b-1)*3 */
    for (size_t b = 2; b < nblocks; b++) {
      size_t pc = b * 3;
      put_word(wb, pc + 0, 11, 2, 2, 0, 1);
      put_word(wb, pc + 1, 1, 0, 0, 0, (uint32_t)((pc + 2) * 8));
      put_word(wb, pc + 2, 45, 0, 0, 0, (uint32_t)(((b - 1) * 3) * 8));
    }
    lean_object *consts = lean_alloc_sarray(1, 8, 8);
    memset(lean_sarray_cptr(consts), 0, 8);
    lean_object *fns = lean_alloc_array(1, 1);
    lean_array_cptr(fns)[0] = mk_fn_info(0, (uint32_t)nw, 1, 1, 6);
    lean_object *pp = mk_packed_prog_ex(words, consts, lean_alloc_array(0, 0), fns, NULL, 1);
    lean_object *hi = lean_alloc_sarray(1, 6 * 8, 6 * 8);
    memset(lean_sarray_cptr(hi), 0, 6 * 8);
    lean_object *mem = lean_alloc_sarray(1, 16, 16);
    memset(lean_sarray_cptr(mem), 0, 16);
    lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
    uint64_t got = lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0));
    assert(got == 10ULL + 69ULL);
    lean_dec_ref(res);
    lean_dec_ref(pp);
  }
}

/* S3-07: >4096 BB truncation + inline_fn_pass multi-RET capacity expansion */
static void test_s3_07_large_bb_and_inline_rets(void) {
  /* Part A: 4500 sequential ops in 1 BB */
  {
    size_t nw = 4502;
    lean_object *words = lean_alloc_sarray(1, nw * 8, nw * 8);
    uint8_t *wb = lean_sarray_cptr(words);
    memset(wb, 0, nw * 8);
    put_word(wb, 0, 10, 1, 0, 0, 0); /* MOVI s1 = 0 */
    for (size_t k = 1; k <= 4500; k++) put_word(wb, k, 11, 1, 1, 0, 1); /* ADDI s1 += 1 */
    put_word(wb, 4501, 68, 1, 0, 0, 0); /* RET s1 */
    lean_object *consts = lean_alloc_sarray(1, 8, 8);
    memset(lean_sarray_cptr(consts), 0, 8);
    lean_object *fns = lean_alloc_array(1, 1);
    lean_array_cptr(fns)[0] = mk_fn_info(0, (uint32_t)nw, 1, 1, 4);
    lean_object *pp = mk_packed_prog_ex(words, consts, lean_alloc_array(0, 0), fns, NULL, 1);
    lean_object *hi = lean_alloc_sarray(1, 4 * 8, 4 * 8);
    memset(lean_sarray_cptr(hi), 0, 4 * 8);
    lean_object *mem = lean_alloc_sarray(1, 16, 16);
    memset(lean_sarray_cptr(mem), 0, 16);
    lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
    assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0)) == 4500ULL);
    lean_dec_ref(res);
    lean_dec_ref(pp);
  }
  /* Part B: small callee with rc=4 and 20 RT_RET ops (+80 ops > crc*4+16) inlined into caller */
  {
    /* fn 0 (ent=0, len=3, ar=1, rc=1, ns=10): CALL fn1(s0)->s2..5; ADD s6=s2+s5; RET s6 */
    /* fn 1 (ent=3, len=40, ar=1, rc=4, ns=8): 20 pairs of (JEQI s0, i -> 2i+1; RET @even); each RET returns 10,20,30,40 */
    size_t c_len = 44;
    size_t nw = 3 + c_len;
    lean_object *words = lean_alloc_sarray(1, nw * 8, nw * 8);
    uint8_t *wb = lean_sarray_cptr(words);
    memset(wb, 0, nw * 8);
    put_word(wb, 0, 70, 0, 2, 0, 1); /* CALL fn 1 */
    put_word(wb, 1, 9, 6, 2, 5, 0);  /* ADD s6 = s2 + s5 */
    put_word(wb, 2, 68, 6, 0, 0, 0); /* RET s6 */

    /* fn1 body at 3..46: init s4=10, s5=20, s6=30, s7=40 then 20 RETs! */
    put_word(wb, 3, 10, 4, 0, 0, 10);
    put_word(wb, 4, 10, 5, 0, 0, 20);
    put_word(wb, 5, 10, 6, 0, 0, 30);
    put_word(wb, 6, 10, 7, 0, 0, 40);
    for (size_t k = 0; k < 19; k++) {
      put_word(wb, 7 + k * 2, 1, 0, 0, 0, (uint32_t)((7 + k * 2 + 2) * 8)); /* JEQI s0==0 -> next */
      put_word(wb, 7 + k * 2 + 1, 68, 4, 0, 0, 0);
    }
    put_word(wb, 45, 68, 4, 0, 0, 0);
    put_word(wb, 46, 68, 4, 0, 0, 0);

    lean_object *consts = lean_alloc_sarray(1, 8, 8);
    memset(lean_sarray_cptr(consts), 0, 8);
    lean_object *fns = lean_alloc_array(2, 2);
    lean_array_cptr(fns)[0] = mk_fn_info(0, 3, 1, 1, 10);
    lean_array_cptr(fns)[1] = mk_fn_info(3, (uint32_t)c_len, 1, 4, 8);
    lean_object *pp = mk_packed_prog_ex(words, consts, lean_alloc_array(0, 0), fns, NULL, 1);
    lean_object *hi = lean_alloc_sarray(1, 10 * 8, 10 * 8);
    memset(lean_sarray_cptr(hi), 0, 10 * 8);
    lean_object *mem = lean_alloc_sarray(1, 16, 16);
    memset(lean_sarray_cptr(mem), 0, 16);
    lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
    assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0)) == 50ULL);
    lean_dec_ref(res);
    lean_dec_ref(pp);
  }
}

/* S3-08: Overlapping forward u32 copy + scan_u8_ws EOF live c/p1 + scan_u8_dec aliasing */
static void test_s3_08_loop_matchers(void) {
  /* Part A: overlapping forward u32 copy (d0 == s0, di == si + 1): must smear v[0] across mem[1..3] */
  {
    /* Match Pattern 2 (retired) structure in 1 BB:
     *   slots: s0=idx(0), s1=lim(3), s2=dbase(4), s3=sbase(0)
     *   0: SHLI s4 = s0 << 2
     *   1: ADDM s5 = s4 + s2   (dad = 4 + 4*i)
     *   2: ADDM s6 = s4 + s3   (sad = 0 + 4*i)
     *   3: LD4  s7 = mem[s6]
     *   4: ST4  mem[s5] = s7
     *   5: ADDI s0 = s0 + 1
     *   6: JULT s0, s1 -> 0
     *   7: LD4  s8 = mem[12]
     *   8: RET  s8
     */
    lean_object *words = lean_alloc_sarray(1, 9 * 8, 9 * 8);
    uint8_t *wb = lean_sarray_cptr(words);
    memset(wb, 0, 9 * 8);
    put_word(wb, 0, 29, 4, 0, 2, 0);
    put_word(wb, 1, 9, 5, 4, 2, 0);
    put_word(wb, 2, 9, 6, 4, 3, 0);
    put_word(wb, 3, 25, 7, 6, 0, 0);
    put_word(wb, 4, 6, 7, 5, 0, 0);
    put_word(wb, 5, 11, 0, 0, 0, 1);
    put_word(wb, 6, 0, 0, 1, 0, 0);
    put_word(wb, 7, 10, 9, 0, 0, 12);
    /* use LD4X s8, s9(12), s10(0) or put 12 in s9 and LD4 */
    put_word(wb, 8, 25, 8, 9, 0, 0);
    lean_dec_ref(words);

    words = lean_alloc_sarray(1, 10 * 8, 10 * 8);
    wb = lean_sarray_cptr(words);
    memset(wb, 0, 10 * 8);
    put_word(wb, 0, 29, 4, 0, 2, 0);
    put_word(wb, 1, 9, 5, 4, 2, 0);
    put_word(wb, 2, 9, 6, 4, 3, 0);
    put_word(wb, 3, 25, 7, 6, 0, 0);
    put_word(wb, 4, 6, 7, 5, 0, 0);
    put_word(wb, 5, 11, 0, 0, 0, 1);
    put_word(wb, 6, 0, 0, 1, 0, 0);
    put_word(wb, 7, 10, 9, 0, 0, 12);
    put_word(wb, 8, 25, 8, 9, 0, 0);
    put_word(wb, 9, 68, 8, 0, 0, 0);

    lean_object *consts = lean_alloc_sarray(1, 8, 8);
    memset(lean_sarray_cptr(consts), 0, 8);
    lean_object *fns = lean_alloc_array(1, 1);
    lean_array_cptr(fns)[0] = mk_fn_info(0, 10, 4, 1, 12);
    lean_object *pp = mk_packed_prog_ex(words, consts, lean_alloc_array(0, 0), fns, NULL, 1);
    lean_object *hi = lean_alloc_sarray(1, 12 * 8, 12 * 8);
    memset(lean_sarray_cptr(hi), 0, 12 * 8);
    uint64_t args[4] = { 0ULL, 3ULL, 4ULL, 0ULL };
    memcpy(lean_sarray_cptr(hi), args, 32);
    lean_object *mem = lean_alloc_sarray(1, 32, 32);
    memset(lean_sarray_cptr(mem), 0, 32);
    uint32_t seed[4] = { 0x11223344U, 0x55667788U, 0x99aabbccU, 0xddeeff00U };
    memcpy(lean_sarray_cptr(mem), seed, 16);

    lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
    assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0)) == 0x11223344ULL);
    lean_dec_ref(res);
    lean_dec_ref(pp);
  }
  /* Part B: scan_u8_ws where `c` is DEAD at non-WS exit (st+8) and LIVE at EOF exit */
  {
    /* s0=p(0), s1=end(2), s2=c(init 99), mem=" \t"
     *  0: JEQ s0, s1 -> 11 (eof: returns c (= s2))
     *  1: LD1 s2 = mem[s0]
     *  2: ADDI s3 = s0 + 1
     *  3: CMPI s4 = (s2 == 0x20)
     *  4: SUBI s5 = s2 - 9
     *  5: CMPI s6 = (s5 < 5)
     *  6: OR s7 = s4 | s6
     *  7: JNZ s7 -> 9 (continue block: MOV s0, s3; JMP 0)
     *  8: RET s1 (non-WS exit: s2 IS DEAD here!)
     *  9: MOV s0, s3
     * 10: JMP 0
     * 11: RET s2 (EOF exit: s2 MUST be last WS char '\t' = 9!)
     */
    lean_object *words = lean_alloc_sarray(1, 12 * 8, 12 * 8);
    uint8_t *wb = lean_sarray_cptr(words);
    memset(wb, 0, 12 * 8);
    put_word(wb, 0, 35, 0, 1, 0, 11 * 8);
    put_word(wb, 1, 41, 2, 0, 0, 0);
    put_word(wb, 2, 11, 3, 0, 0, 1);
    put_word(wb, 3, 90, 4, 2, 0, 0x20);
    put_word(wb, 4, 39, 5, 2, 0, 9);
    put_word(wb, 5, 78, 6, 5, 0, 5);
    put_word(wb, 6, 32, 7, 4, 6, 0);
    put_word(wb, 7, 13, 7, 0, 0, 9 * 8);
    put_word(wb, 8, 68, 1, 0, 0, 0);
    put_word(wb, 9, 16, 0, 3, 0, 0);
    put_word(wb, 10, 45, 0, 0, 0, 0);
    put_word(wb, 11, 68, 2, 0, 0, 0);

    lean_object *consts = lean_alloc_sarray(1, 8, 8);
    memset(lean_sarray_cptr(consts), 0, 8);
    lean_object *fns = lean_alloc_array(1, 1);
    lean_array_cptr(fns)[0] = mk_fn_info(0, 12, 2, 1, 10);
    lean_object *pp = mk_packed_prog_ex(words, consts, lean_alloc_array(0, 0), fns, NULL, 1);
    lean_object *hi = lean_alloc_sarray(1, 10 * 8, 10 * 8);
    memset(lean_sarray_cptr(hi), 0, 10 * 8);
    uint64_t args[2] = { 0ULL, 2ULL };
    memcpy(lean_sarray_cptr(hi), args, 16);
    lean_object *mem = lean_alloc_sarray(1, 16, 16);
    memcpy(lean_sarray_cptr(mem), " \t              ", 16);

    lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
    assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0)) == 9ULL);
    lean_dec_ref(res);
    lean_dec_ref(pp);
  }
}

/* S3-09: Opcode 130 gated on dirty_ok=true and FI_V6_SEPLOGIC_KERNELS=1 for subop=5 */
static void test_s3_09_opcode_130_gating(void) {
  /* Build a std_arr[0] ByteArray encoding [fn_idx=0 (u32), subop=5 (.natGcd)] */
  lean_object *kba = lean_alloc_sarray(1, 5, 5);
  memset(lean_sarray_cptr(kba), 0, 5);
  lean_sarray_cptr(kba)[4] = 5; /* subop = 5 */
  lean_object *std_arr = lean_alloc_array(1, 1);
  lean_array_cptr(std_arr)[0] = kba;

  /* Bytecode: 0: op 130 (cold[0] = MOVI s0, 777), ki=0 in b2..b3; 1: RET s0 */
  lean_object *words = lean_alloc_sarray(1, 2 * 8, 2 * 8);
  uint8_t *wb = lean_sarray_cptr(words);
  memset(wb, 0, 2 * 8);
  put_word(wb, 0, 130, 0, 0, 0, 0);
  put_word(wb, 1, 68, 0, 0, 0, 0);

  lean_object *cold = lean_alloc_array(1, 1);
  lean_array_cptr(cold)[0] = mk_cold_movi(777ULL, 0);
  lean_object *consts = lean_alloc_sarray(1, 8, 8);
  memset(lean_sarray_cptr(consts), 0, 8);
  lean_object *fns = lean_alloc_array(1, 1);
  lean_array_cptr(fns)[0] = mk_fn_info(0, 2, 0, 1, 8);
  lean_object *pp = mk_packed_prog_ex(words, consts, cold, fns, std_arr, 1);

  /* Default (no FI_V6_SEPLOGIC_KERNELS): subop=5 must NOT bypass cold[0], returns 777 */
  unsetenv("FI_V6_SEPLOGIC_KERNELS");
  lean_object *hi = lean_alloc_sarray(1, 8 * 8, 8 * 8);
  memset(lean_sarray_cptr(hi), 0, 8 * 8);
  lean_object *mem = lean_alloc_sarray(1, 16, 16);
  memset(lean_sarray_cptr(mem), 0, 16);
  lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
  assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res, 0), 0)) == 777ULL);
  lean_dec_ref(res);

  /* With dirty_ok = 0 (clean CallBank), even if FI_V6_SEPLOGIC_KERNELS=1, opcode 130 skips std kernel */
  setenv("FI_V6_SEPLOGIC_KERNELS", "1", 1);
  lean_object *env = mk_pack_env(consts, cold, fns, std_arr);
  lean_inc_ref(consts); lean_inc_ref(cold); lean_inc_ref(fns); lean_inc_ref(std_arr);
  lean_object *hi2 = lean_alloc_sarray(1, 8 * 8, 8 * 8);
  memset(lean_sarray_cptr(hi2), 0, 8 * 8);
  lean_object *mem2 = lean_alloc_sarray(1, 16, 16);
  memset(lean_sarray_cptr(mem2), 0, 16);
  lean_object *res2 = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg(
      env, words, 0, hi2, mem2, mk_call_bank(1, 0));
  assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(res2, 0), 0)) == 777ULL);
  lean_dec_ref(res2);
  lean_dec_ref(env);
  unsetenv("FI_V6_SEPLOGIC_KERNELS");
  lean_dec_ref(pp);
}

/* S3-16: Weak consts cache key + mid-function & non-zero dirty !dirty_ok entry fallback */
static void test_s3_16_cache_and_entry_guards(void) {
  /* Part A: same words/fns/cold/size, different consts pointers */
  {
    lean_object *words = lean_alloc_sarray(1, 2 * 8, 2 * 8);
    uint8_t *wb = lean_sarray_cptr(words);
    memset(wb, 0, 2 * 8);
    /* opcode 87 = MOVI s0 <- consts[0] */
    put_word(wb, 0, 87, 0, 0, 0, 0);
    put_word(wb, 1, 68, 0, 0, 0, 0);

    lean_object *c1 = lean_alloc_sarray(1, 8, 8);
    uint64_t v1 = 111111ULL;
    memcpy(lean_sarray_cptr(c1), &v1, 8);
    lean_object *c2 = lean_alloc_sarray(1, 8, 8);
    uint64_t v2 = 222222ULL;
    memcpy(lean_sarray_cptr(c2), &v2, 8);

    lean_object *cold = lean_alloc_array(0, 0);
    lean_object *fns = lean_alloc_array(1, 1);
    lean_array_cptr(fns)[0] = mk_fn_info(0, 2, 0, 1, 4);

    lean_inc_ref(words); lean_inc_ref(cold); lean_inc_ref(fns);
    lean_object *pp1 = mk_packed_prog_ex(words, c1, cold, fns, NULL, 1);
    lean_object *pp2 = mk_packed_prog_ex(words, c2, cold, fns, NULL, 1);

    lean_object *hi1 = lean_alloc_sarray(1, 32, 32);
    memset(lean_sarray_cptr(hi1), 0, 32);
    lean_object *m1 = lean_alloc_sarray(1, 16, 16);
    lean_object *r1 = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp1, 0, hi1, m1, lean_box(0), 1);
    assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(r1, 0), 0)) == 111111ULL);
    lean_dec_ref(r1);

    lean_object *hi2 = lean_alloc_sarray(1, 32, 32);
    memset(lean_sarray_cptr(hi2), 0, 32);
    lean_object *m2 = lean_alloc_sarray(1, 16, 16);
    lean_object *r2 = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp2, 0, hi2, m2, lean_box(0), 1);
    assert(lean_unbox_uint64(lean_ctor_get(lean_ctor_get(r2, 0), 0)) == 222222ULL);
    lean_dec_ref(r2);
    lean_dec_ref(pp1);
    lean_dec_ref(pp2);
  }
  /* Part B: p64_v6_entry falls back to p64_v6_fallback_loop on mid-fn pc & on non-zero hi[arity..] */
  {
    lean_object *words = lean_alloc_sarray(1, 3 * 8, 3 * 8);
    uint8_t *wb = lean_sarray_cptr(words);
    memset(wb, 0, 3 * 8);
    put_word(wb, 0, 10, 1, 0, 0, 5);
    put_word(wb, 1, 11, 1, 1, 0, 7);
    put_word(wb, 2, 68, 1, 0, 0, 0);

    lean_object *consts = lean_alloc_sarray(1, 8, 8);
    memset(lean_sarray_cptr(consts), 0, 8);
    lean_object *cold = lean_alloc_array(0, 0);
    lean_object *fns = lean_alloc_array(1, 1);
    lean_array_cptr(fns)[0] = mk_fn_info(0, 3, 1, 1, 4);
    lean_object *env = mk_pack_env(consts, cold, fns, NULL);

    /* Mid-function pc = 1 (pcByte = 8) */
    lean_object *hi = lean_alloc_sarray(1, 32, 32);
    memset(lean_sarray_cptr(hi), 0, 32);
    lean_object *mem = lean_alloc_sarray(1, 16, 16);
    lean_object *r_mid = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg(
        env, words, 8, hi, mem, mk_call_bank(1, 1));
    uint64_t vmid = lean_unbox_uint64(lean_ctor_get(lean_ctor_get(r_mid, 0), 0));
    assert(vmid == 0xFB00000000000008ULL);
    lean_dec_ref(r_mid);

    /* Function entry pc = 0 with dirty_ok = 0 and non-zero hi[1] (arity=1): must fall back! */
    lean_object *hi_d = lean_alloc_sarray(1, 32, 32);
    memset(lean_sarray_cptr(hi_d), 0, 32);
    lean_sarray_cptr(hi_d)[8] = 0xAA; /* non-zero past arity*8 */
    lean_object *mem2 = lean_alloc_sarray(1, 16, 16);
    lean_object *r_dirty = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg(
        env, words, 0, hi_d, mem2, mk_call_bank(1, 0));
    uint64_t vdir = lean_unbox_uint64(lean_ctor_get(lean_ctor_get(r_dirty, 0), 0));
    assert(vdir == 0xFB00000000000000ULL);
    lean_dec_ref(r_dirty);

    lean_dec_ref(env);
    lean_dec_ref(words);
  }
}

int main(void) {
  fprintf(stderr, "S3-01\n"); test_s3_01_deep_recursion();
  fprintf(stderr, "S3-02\n"); test_s3_02_load_masks();
  fprintf(stderr, "S3-03\n"); test_s3_03_st4i_clobber();
  fprintf(stderr, "S3-04\n"); test_s3_04_sdiv0_and_sdiv();
  fprintf(stderr, "S3-05\n"); test_s3_05_liveness_and_rc6();
  fprintf(stderr, "S3-07\n"); test_s3_07_large_bb_and_inline_rets();
  fprintf(stderr, "S3-08\n"); test_s3_08_loop_matchers();
  fprintf(stderr, "S3-09\n"); test_s3_09_opcode_130_gating();
  fprintf(stderr, "S3-16\n"); test_s3_16_cache_and_entry_guards();
  puts("ALL_V6_P0_SOUNDNESS_TESTS_PASSED");
  return 0;
}
"""


SHIM_HARNESS_C = r"""
#include <lean/lean.h>
#include <assert.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#undef assert
#define assert(cond) do { if (!(cond)) { fprintf(stderr, "ASSERT FAILED %s:%d: %s\n", __FILE__, __LINE__, #cond); abort(); } } while (0)
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* Externs required by fi_pack64_rt.c */
lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros = NULL;
lean_object *fi_p64_decode_prog(lean_object *blob) { lean_dec_ref(blob); return lean_box(0); }
lean_object *lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(
    lean_object *pp, size_t pc, lean_object *hi, lean_object *mem, lean_object *stk, uint16_t rc) {
  (void)pp; (void)pc; (void)stk; (void)rc;
  lean_dec_ref(hi);
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, lean_box(0));
  lean_ctor_set(p, 1, mem);
  return p;
}

extern lean_object *lean_nat_big_add(lean_object *, lean_object *);
extern lean_object *lean_nat_big_mul(lean_object *, lean_object *);
extern lean_object *lean_nat_pow(b_lean_obj_arg, b_lean_obj_arg);
extern lean_object *lean_big_uint64_to_nat(uint64_t);

static int dummy_fn(void) { return 0; }

/* Test S3-09: 128-bit LeanMPZ overflow must panic rather than wrap mod 2^128 */
static void panic_mpz_add(void) {
  lean_object *x = lean_nat_pow(lean_box(2), lean_box(127));
  lean_object *y = lean_nat_big_add(x, x);
  (void)y;
}
static void panic_mpz_mul(void) {
  lean_object *x = lean_nat_pow(lean_box(2), lean_box(64));
  lean_object *y = lean_nat_big_mul(x, x);
  (void)y;
}
static void panic_mpz_pow(void) {
  lean_object *y = lean_nat_pow(lean_box(2), lean_box(128));
  (void)y;
}

static void expect_abort_shim(void (*fn)(void)) {
  fflush(NULL);
  pid_t pid = fork();
  assert(pid >= 0);
  if (pid == 0) {
    fn();
    _exit(0);
  }
  int st = 0;
  assert(waitpid(pid, &st, 0) == pid);
  assert(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT);
}

int main(void) {
  fi_runtime_init_once();

  /* S3-19 #2: Frame.regsZeros size MUST equal proved Frame.regsZeros_size = 2048 */
  assert(lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros != NULL);
  assert(lean_sarray_size(lp_LeanQbe_LeanQbe_T_FastInterp_Frame_regsZeros) == 2048u);

  /* S3-19 #1: LeanClosure persistence and cold decref traverse captured objects */
  lean_object *cap1 = lean_alloc_ctor(0, 0, 8);
  lean_object *cap2 = lean_alloc_ctor(0, 0, 8);
  lean_object *cl1 = lean_alloc_closure((void *)dummy_fn, 3, 2);
  lean_closure_set(cl1, 0, cap1);
  lean_closure_set(cl1, 1, cap2);
  lean_mark_persistent(cl1);
  assert(cl1->m_rc == 0 && cap1->m_rc == 0 && cap2->m_rc == 0);

  lean_object *cap3 = lean_alloc_ctor(0, 0, 8);
  lean_inc(cap3); /* rc = 2 */
  lean_object *cl2 = lean_alloc_closure((void *)dummy_fn, 2, 1);
  lean_closure_set(cl2, 0, cap3);
  lean_dec(cl2); /* must dec cap3 rc from 2 -> 1 */
  assert(cap3->m_rc == 1);
  lean_dec(cap3);

  /* S3-37: lean_inc_ref_huge_n must saturate unsigned rc without negative signed wrap */
  lean_object *big_rc = lean_alloc_ctor(0, 0, 8);
  lean_inc_ref_n(big_rc, (size_t)-5ULL);
  assert(big_rc->m_rc == 0);
  free(big_rc);

  /* S3-37: lean_byte_array_copy_slice clamps dest_off > dest_sz to append without zero-gap */
  lean_object *src = lean_alloc_sarray(1, 3, 3);
  memcpy(lean_sarray_cptr(src), "XYZ", 3);
  lean_object *dst = lean_alloc_sarray(1, 2, 2);
  memcpy(lean_sarray_cptr(dst), "AB", 2);
  lean_object *huge_off = lean_big_uint64_to_nat(UINT64_MAX);
  lean_object *out_ba = lean_byte_array_copy_slice(src, lean_box(0), dst, huge_off, lean_box(3), 1);
  assert(lean_sarray_size(out_ba) == 5u);
  assert(memcmp(lean_sarray_cptr(out_ba), "ABXYZ", 5) == 0);
  lean_dec_ref(huge_off);
  lean_dec_ref(src);
  lean_dec_ref(out_ba);

  /* S3-37: verify_kissat_sat_model overflow & out-of-range DIMACS rejection */
  {
    lean_object *kmem = lean_alloc_sarray(1, 4096, 4096);
    memset(lean_sarray_cptr(kmem), 0, 4096);
    uint8_t *mp = lean_sarray_cptr(kmem);
    uint64_t bad_mv = (uint64_t)SIZE_MAX / 2ULL + 10ULL;
    write_u64_le(mp + 2304u, bad_mv);
    write_u64_le(mp + 2368u, 2400ULL);
    const char *cnf = "1 0\n";
    assert(verify_kissat_sat_model((const uint8_t *)cnf, strlen(cnf), 0u, 0u, kmem) == 0);

    write_u64_le(mp + 2304u, 2ULL);
    write_u64_le(mp + 2368u, 2400ULL);
    mp[2400] = 1; mp[2402] = 1;
    const char *ovf_cnf = "9999999999999999999999999 0\n";
    assert(verify_kissat_sat_model((const uint8_t *)ovf_cnf, strlen(ovf_cnf), 0u, 0u, kmem) == 0);
    lean_dec_ref(kmem);
  }

  /* S3-09: 128-bit LeanMPZ arithmetic overflows panic via lean_internal_panic */
  expect_abort_shim(panic_mpz_add);
  expect_abort_shim(panic_mpz_mul);
  expect_abort_shim(panic_mpz_pow);

  puts("ALL_SHIM_P0_SOUNDNESS_TESTS_PASSED");
  return 0;
}
"""


class SoundnessP0FastInterpV6Tests(unittest.TestCase):
    def test_zero_jit_tokens_and_le_guards_and_file_limits(self) -> None:
        files = [
            SCRIPTS_DIR / "opt_pack64_c.py",
            SCRIPTS_DIR / "_opt_pack64_v6_rt.py",
            SCRIPTS_DIR / "_opt_pack64_v6_lower.py",
            SCRIPTS_DIR / "perf" / "fi_pack64_rt.c",
        ]
        for p in files:
            self.assertLessEqual(p.stat().st_size, 102400, f"{p.name} exceeds 100 KiB preflight limit")
            text = p.read_text(encoding="utf-8")
            self.assertIsNone(BANNED_JIT_RE.search(text), f"JIT token in {p.name}")
        self.assertIn("__ORDER_LITTLE_ENDIAN__", (SCRIPTS_DIR / "opt_pack64_c.py").read_text(encoding="utf-8"))
        self.assertIn("__ORDER_LITTLE_ENDIAN__", (SCRIPTS_DIR / "perf" / "fi_pack64_rt.c").read_text(encoding="utf-8"))

    def test_s3_08_unverified_memcpy_retired(self) -> None:
        low_txt = (SCRIPTS_DIR / "_opt_pack64_v6_lower.py").read_text(encoding="utf-8")
        self.assertNotIn("h_memcpy_loop", low_txt)
        self.assertNotIn("h_memcpy4_loop", low_txt)

    def test_s3_35_and_s3_54_threaded256_guards(self) -> None:
        pure_src = _make_synthetic_threaded_c()
        out, _ = opc.transform_pack64_c(pure_src, mode="threaded256")
        self.assertIn("v_op = lean_byte_array_uget(v_w, v_pc << 3); goto *_p64_jt[(uint8_t)(v_op)];", out)

        impure_src = _make_synthetic_threaded_c(extra_prologue="v_k0 = 1;")
        with self.assertRaises(ValueError):
            opc.transform_pack64_c(impure_src, mode="threaded256")

        nested_lbl_src = _make_synthetic_threaded_c(with_nested_label=True)
        out_nl, stats_nl = opc.transform_pack64_c(nested_lbl_src, mode="switch256")
        self.assertEqual(stats_nl.inlined_jps, 0)
        self.assertIn("inner_lbl:", out_nl)

    def test_s3_06_v6_acc_mode_2_abs32_invalidation_code(self) -> None:
        rt_txt = (SCRIPTS_DIR / "_opt_pack64_v6_rt.py").read_text(encoding="utf-8")
        self.assertIn("ebb_uops[k].fb_fn == h_c_abs32 && (acc0_slot == (int)ebb_uops[k].payload[2]", rt_txt)
        self.assertIn("h_c_abs32_ld1_cneg && (acc0_slot == (int)ebb_uops[k].payload[3]", rt_txt)

    def test_v6_adversarial_c_execution_with_ubsan(self) -> None:
        try:
            tc = opc.find_lean_toolchain_dir(ROOT_DIR)
        except RuntimeError:
            self.skipTest("Lean toolchain directory not available")
        clang23 = tc / "bin" / "clang"
        gcc_bin = shutil.which("gcc")
        if not clang23.is_file() or not gcc_bin:
            self.skipTest("clang23 or gcc not available")

        vm_c_src, _ = opc.transform_pack64_c(_make_adversarial_v6_pack64_c(), mode="v6-zen5")
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            vm_c = tdir / "vm.c"
            har_c = tdir / "har.c"
            vm_o = tdir / "vm.o"
            har_o = tdir / "har.o"
            exe = tdir / "v6_soundness"
            vm_c.write_text(vm_c_src, encoding="utf-8")
            har_c.write_text(V6_HARNESS_C, encoding="utf-8")

            # Compile under UBSan bounds + signed-integer-overflow + pointer-overflow trapping on error!
            ubsan_flags = [
                "-DP64_V6_NO_PRESERVE_NONE",
                "-fsanitize=bounds,signed-integer-overflow,pointer-overflow",
                "-fsanitize-undefined-trap-on-error",
                "-Werror=incompatible-pointer-types-discards-qualifiers",
            ]
            subprocess.run(
                [
                    str(clang23), "--target=x86_64-linux-gnu", "--sysroot", str(tc),
                    "-nostdinc", "-isystem", str(tc / "include/clang"),
                    "-Os", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC", *ubsan_flags,
                    "-I", str(tc / "include"), "-c", str(vm_c), "-o", str(vm_o),
                ],
                check=True,
            )
            subprocess.run(
                [
                    str(clang23), "--target=x86_64-linux-gnu",
                    "-isystem", str(tc / "include/clang"),
                    "-O2", "-DNDEBUG", "-I", str(tc / "include"), "-c", str(har_c), "-o", str(har_o),
                ],
                check=True,
            )
            subprocess.run([gcc_bin, str(vm_o), str(har_o), "-o", str(exe)], check=True)
            res = subprocess.run([str(exe)], capture_output=True, text=True)
            self.assertEqual(
                res.returncode, 0,
                f"v6_soundness failed rc={res.returncode}\nstdout={res.stdout}\nstderr={res.stderr}",
            )
            self.assertIn("ALL_V6_P0_SOUNDNESS_TESTS_PASSED", res.stdout)

    def test_shim_adversarial_c_execution(self) -> None:
        try:
            tc = opc.find_lean_toolchain_dir(ROOT_DIR)
        except RuntimeError:
            self.skipTest("Lean toolchain directory not available")
        clang23 = tc / "bin" / "clang"
        gcc_bin = shutil.which("gcc")
        if not clang23.is_file() or not gcc_bin:
            self.skipTest("clang23 or gcc not available")

        rt_c = SCRIPTS_DIR / "perf" / "fi_pack64_rt.c"
        driver_c = (
            f'#include "{rt_c}"\n'
            + "\n".join(ln for ln in SHIM_HARNESS_C.splitlines() if ln.strip() != "#include <lean/lean.h>")
            + "\n"
        )
        # Note: driver_c #includes fi_pack64_rt.c which already provides main(); replace main via -Dmain=fi_rt_cli_main!
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            src_c = tdir / "shim_test.c"
            obj = tdir / "shim_test.o"
            exe = tdir / "shim_test"
            src_c.write_text(
                "#define main fi_rt_cli_main\n"
                + rt_c.read_text(encoding="utf-8")
                + "\n#undef main\n"
                + SHIM_HARNESS_C,
                encoding="utf-8",
            )
            subprocess.run(
                [
                    str(clang23), "--target=x86_64-linux-gnu",
                    "-isystem", str(tc / "include/clang"),
                    "-O2", "-DNDEBUG", "-DLEAN_EXPORTING",
                    "-fsanitize=signed-integer-overflow", "-fsanitize-undefined-trap-on-error",
                    "-I", str(tc / "include"), "-c", str(src_c), "-o", str(obj),
                ],
                check=True,
            )
            subprocess.run([gcc_bin, str(obj), "-o", str(exe)], check=True)
            res = subprocess.run([str(exe)], capture_output=True, text=True)
            self.assertEqual(
                res.returncode, 0,
                f"shim_test failed rc={res.returncode}\nstdout={res.stdout}\nstderr={res.stderr}",
            )
            self.assertIn("ALL_SHIM_P0_SOUNDNESS_TESTS_PASSED", res.stdout)


if __name__ == "__main__":
    unittest.main()
