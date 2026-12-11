#!/usr/bin/env python3
"""Unit and codegen-audit tests for Wave-5 pure-bytecode V6 (`scripts/opt_pack64_c.py`)."""

from __future__ import annotations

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
    r"PROT_EXEC|\bmmap\b|\bmprotect\b|MAP_JIT|__builtin___clear_cache|emit_x64|emit_arm64"
)


def _make_synthetic_v6_pack64_c() -> str:
    """Build a synthetic `Pack64VM.c` with both `runPackedLoop___redArg` and `runPackedSafe___redArg`."""
    opcodes = sorted(opc.KNOWN_V6_OPCODES)
    lines = [
        "#include <lean/lean.h>",
        "LEAN_EXPORT lean_object* lp_LeanQbe_LeanQbe_T_FastInterp_packStdKernelFlat(lean_object* x) {",
        "  (void)x;",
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
    inner = "return lean_alloc_ctor(0, 2, 0);"
    for idx in range(len(opcodes) - 1, -1, -1):
        op = opcodes[idx]
        kvar = f"v_k{idx}"
        eqvar = f"v_eq{idx}"
        decl = "" if idx == 0 else f"uint8_t {kvar}; uint8_t {eqvar};\n"
        arm = f"v_pcByte = v_pcByte + {op + 8}ULL; goto _start;"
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
        "  lean_object* p = lean_alloc_ctor(0, 2, 0);",
        "  lean_ctor_set(p, 0, lean_box(0));",
        "  lean_ctor_set(p, 1, v_mem);",
        "  return p;",
        "}",
        "}",
    ])
    return "\n".join(lines) + "\n"


_LEAN_HARNESS_SHIM_C = r"""
#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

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

static void put_word5(uint8_t *w, size_t idx, uint8_t op, uint8_t b1, uint8_t b2, uint8_t b3, uint8_t b4, uint32_t imm) {
  uint8_t *p = w + idx * 8;
  p[0] = op; p[1] = b1; p[2] = b2; p[3] = b3;
  memcpy(p + 4, &imm, 4);
  if (op == 136) p[4] = b4;
}

static void put_word(uint8_t *w, size_t idx, uint8_t op, uint8_t b1, uint8_t b2, uint8_t b3, uint32_t imm) {
  put_word5(w, idx, op, b1, b2, b3, 0, imm);
}

static lean_object *mk_fn_info(uint32_t ent, uint32_t clen, uint16_t ar, uint16_t rc, uint16_t ns) {
  lean_object *fn = lean_alloc_ctor(0, 0, 16);
  lean_ctor_set_uint32(fn, 0, ent); lean_ctor_set_uint32(fn, 4, clen);
  lean_ctor_set_uint16(fn, 8, ar); lean_ctor_set_uint16(fn, 10, rc); lean_ctor_set_uint16(fn, 12, ns);
  return fn;
}
"""


class OptPack64V6Wave5Tests(unittest.TestCase):
    def test_zero_jit_tokens_across_fastinterp(self) -> None:
        targets = [
            SCRIPTS_DIR / "opt_pack64_c.py",
            *sorted(SCRIPTS_DIR.glob("_opt_pack64_v6_*.py")),
            SCRIPTS_DIR / "perf" / "fi_pack64_rt.c",
            *sorted((ROOT_DIR / "LeanQbe" / "T" / "FastInterp").rglob("*.lean")),
        ]
        hits: list[str] = []
        for path in targets:
            text = path.read_text(encoding="utf-8")
            for lineno, line in enumerate(text.splitlines(), 1):
                m = BANNED_JIT_RE.search(line)
                if m:
                    hits.append(f"{path.relative_to(ROOT_DIR)}:{lineno}: {m.group(0)}")
        self.assertEqual(hits, [], f"Forbidden JIT token(s) found: {hits}")

    def test_v6_profiles_use_acc1_and_inline96(self) -> None:
        for mode, exp_acc, exp_zen5, exp_k8 in [
            ("v6", 1, False, False),
            ("v6-zen5", 1, True, False),
            ("v6-arm64-v2", 1, False, False),
            ("v6-arm64", 1, False, False),
            ("v6-arm64-k8", 0, False, True),
        ]:
            rmode, acc, inl, _, zen5, k8 = opc._resolve_v6_profile(mode)
            self.assertEqual(rmode, mode)
            self.assertEqual(acc, exp_acc)
            self.assertEqual(inl, 96)
            self.assertEqual(zen5, exp_zen5)
            self.assertEqual(k8, exp_k8)

    def test_aarch64_ldp_payload_pipe_and_restrict_emission(self) -> None:
        src = _make_synthetic_v6_pack64_c()
        out_arm, stats_arm = opc.transform_pack64_c(src, mode="v6-arm64-v2")
        out_x64, stats_x64 = opc.transform_pack64_c(src, mode="v6-zen5")
        self.assertEqual(stats_arm.mode, "v6-arm64-v2")
        self.assertEqual(stats_x64.mode, "v6-zen5")

        self.assertIn("typedef struct Ins { Handler fn; union { uint8_t b[8]; uint64_t w; }; } Ins;", out_arm)
        self.assertIn("#if defined(__aarch64__) && !V6_ARM64_K8 && V6_ACC_MODE == 1", out_arm)
        self.assertIn("#  define V6_PW_PIPE 1", out_arm)
        self.assertIn("#  define V6_R __restrict__", out_arm)
        self.assertIn("uint64_t _nw = _nx->w;", out_arm)
        self.assertIn("#    define P_INIT8_0(p)  uint64_t _pw = r1", out_arm)
        self.assertIn("memset(&code[pos], 0, 4 * sizeof(Ins)); code[pos].fn = h_c_trap;", out_arm)

        # Zero-CSET specialized AArch64 branch handlers are emitted on arm64-v2 and omitted on x64-zen5.
        self.assertIn("h_u_LD1__a_JS8_GE0_ns0(", out_arm)
        self.assertIn("h_u_LD4__a_JBIT31_T_ns0(", out_arm)
        self.assertNotIn("h_u_LD1__a_JS8_GE0_ns0(", out_x64)

    def test_run_packed_safe_fast_entry_hook_and_rc_guard(self) -> None:
        src = _make_synthetic_v6_pack64_c()
        out_v6, _ = opc.transform_pack64_c(src, mode="v6-zen5")
        out_256, _ = opc.transform_pack64_c(src, mode="256")
        self.assertIn(
            "lean_object *_v6_fr = p64_v6_run_safe_fast(v_pp, v_pc, v_hi, v_mem, v_stk, v_retCount);",
            out_v6,
        )
        self.assertIn("pp->m_rc == 0 && g_v6_cache.fast_pp == pp", out_v6)
        self.assertNotIn("p64_v6_run_safe_fast", out_256)

    def test_static_ret012_trunc_all_ones_hot_movi64_and_peepholes(self) -> None:
        out_v6, _ = opc.transform_pack64_c(_make_synthetic_v6_pack64_c(), mode="v6-zen5")
        self.assertIn("H_HOT static lean_object* h_ret0(H_ARGS)", out_v6)
        self.assertIn("H_HOT static lean_object* h_ret(H_ARGS)", out_v6)
        self.assertIn("H_HOT static lean_object* h_ret2(H_ARGS)", out_v6)
        self.assertIn("u->fb_fn=(fn_rc==0)?h_ret0:((fn_rc==1)?h_ret:((fn_rc==2)?h_ret2:h_ret_slow));", out_v6)
        self.assertIn("r->tag == RT_TRUNC && (r->mask == ~0ULL ||", out_v6)
        self.assertIn("H_HOT  static lean_object* h_c_movI64(H_ARGS)", out_v6)
        self.assertIn("H_HOT static lean_object* h_c_abs32_ld1_cneg(H_ARGS)", out_v6)
        self.assertIn("UK_J_RANGE8", out_v6)
        self.assertIn("UK_J_WS8", out_v6)
        self.assertIn("v6_sink_local_addr(rp, bb_seq, slen);", out_v6)

    def test_zero_store_chaining_rule_swap_and_ld_disp_preserved(self) -> None:
        pruned = {
            "XOR_RR|b:AND_RR", "LD4|a:JLT_RR|LD4", "LD4|LD4|a:JLT_RR", "LEA64|JMP",
            "LD4|b:SHRAND|a:JEQ_RI8", "ST4|ST4|ADD32I", "JEQ_RI8|LD4|a:JEQ_RI8",
            "ADD64I|ADD32I", "ST4|ST4|ADD64I|a:JLT_RR", "JEQ_RI8|LD1", "ST1|JMP",
            "ST4|JEQ_RI8", "ST4|ST4|JMP", "LD4S|a:JEQ_RI8|LD4", "JEQ_RI32|SHRAND",
            "ADD64I|c:LD4", "ADD64I|b:LD8",
        }
        added = {
            "ST4|ST4|ADD64I|JLT_RR", "LD8|b:SHRAND|a:JLT_RR", "ADD64I|ST8", "LEA64|b:ST8",
            "ST8|JEQ_RI8|ADD64I", "LEA64|c:LD4|LD1|a:JS8", "LEA64|c:LD4|JLT_RR|INCJLT",
            "LD4|b:CMP_RR|b:BITR", "LD4|c:LEA32|a:JEQ_RR", "ST8|ADD32I|JMP",
            "ADD64I|JS64", "JEQ_RI8|JTST8", "LD4|ADD32I", "ADD64I|LD8D",
            "LEA64|ADD64I", "ADD64I|SHRAND", "SHRAND|JTST32",
        }
        rule_set = set(opc._V6_RULE_STRS)
        self.assertTrue(pruned.isdisjoint(rule_set), f"Dead rules still present: {pruned & rule_set}")
        self.assertTrue(added.issubset(rule_set), f"Missing Wave-5 rules: {added - rule_set}")

        out_v6, _ = opc.transform_pack64_c(_make_synthetic_v6_pack64_c(), mode="v6-zen5")
        # Section 2.5 anti-pattern guard: displacement loads MUST stay UK_LD4D/LD8D/LD1D.
        self.assertIn("u->kind=(r1->tag==RT_LD4)?UK_LD4D:((r1->tag==RT_LD8)?UK_LD8D:UK_LD1D);", out_v6)

        # Verify _ns0 handlers omit `slots[P_B(0)] = _r0;`.
        for r_str, _ in opc._V6_NOSTORE_2OP:
            hname = opc._rule_hname(opc._parse_rule(r_str)) + "_ns0"
            m = re.search(rf"H_HOT static lean_object\* {re.escape(hname)}\(H_ARGS\) \{{(.*?)\n\}}", out_v6, re.S)
            self.assertIsNotNone(m, f"Missing 0-store handler {hname}")
            first_op_line = [ln for ln in m.group(1).splitlines() if "P_INIT" in ln][0]
            self.assertNotIn("slots[P_B(0)] = _r0;", first_op_line)

    def test_whole_fn_std_kernel_coordination_hook(self) -> None:
        out_v6, _ = opc.transform_pack64_c(_make_synthetic_v6_pack64_c(), mode="v6-zen5")
        self.assertIn(
            "static inline int v6_std_is_whole_fn(uint8_t subop) { return subop == 5 || subop == 8; }",
            out_v6,
        )
        self.assertIn("if (!v6_std_is_whole_fn(kk.subop) || q == 0)", out_v6)
        self.assertIn("if (v6_std_is_whole_fn(kk.subop)) ng = 1;", out_v6)

    def test_dual_arch_vm_hot_codegen_audit(self) -> None:
        import stage_fi_8suite_static as stg

        try:
            tc = opc.find_lean_toolchain_dir(ROOT_DIR)
        except RuntimeError:
            self.skipTest("Lean toolchain directory not available")
        clang23 = tc / "bin" / "clang"
        if not clang23.is_file():
            self.skipTest("Lean toolchain clang23 not available")

        live_c = ROOT_DIR / ".lake/build/ir/LeanQbe/T/FastInterp/Pack64VM.c"
        src_path = live_c if live_c.is_file() else None
        raw_c = live_c.read_text(encoding="utf-8") if live_c.is_file() else _make_synthetic_v6_pack64_c()

        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            # 1. x86_64 v6-zen5 audit
            x64_c = tdir / "Pack64VM_x64.c"
            x64_o = tdir / "Pack64VM_x64.o"
            x64_c.write_text(
                opc.transform_pack64_c(raw_c, mode="v6-zen5", src_path=src_path)[0],
                encoding="utf-8",
            )
            subprocess.run(
                [
                    str(clang23), "--target=x86_64-linux-gnu", "--sysroot", str(tc),
                    "-nostdinc", "-isystem", str(tc / "include/clang"),
                    "-Os", "-DNDEBUG", "-DLEAN_EXPORTING",
                    "-ffunction-sections", "-fdata-sections", "-fPIC",
                    "-Wno-unused-command-line-argument", "-I", str(tc / "include"),
                    "-c", str(x64_c), "-o", str(x64_o),
                ],
                check=True,
            )
            aud_x64 = stg.audit_v6_vm_obj(x64_o, "x86_64")
            self.assertEqual(aud_x64["vm_hot_spills"], 0)
            self.assertEqual(aud_x64["vm_hot_calls"], 0)
            self.assertLessEqual(aud_x64["vm_hot_bytes"], 29184)  # <= 28.5 KiB

            # 2. aarch64 v6-arm64-v2 audit (when GRTE sysroot is present)
            sys_arm = stg.DEFAULT_GRTE_ARM_SYSROOT
            if sys_arm.is_dir():
                arm_c = tdir / "Pack64VM_arm64.c"
                arm_o = tdir / "Pack64VM_arm64.o"
                arm_c.write_text(
                    opc.transform_pack64_c(raw_c, mode="v6-arm64-v2", src_path=src_path)[0],
                    encoding="utf-8",
                )
                subprocess.run(
                    [
                        str(clang23), "--target=aarch64-linux-gnu", "--sysroot", str(sys_arm),
                        "-nostdinc", "-isystem", str(tc / "include/clang"),
                        "-isystem", str(sys_arm / "include"),
                        "-O2", "-DNDEBUG", "-DLEAN_EXPORTING",
                        "-ffunction-sections", "-fdata-sections", "-fPIC",
                        "-Wno-unused-command-line-argument", "-I", str(tc / "include"),
                        "-mcpu=neoverse-v2", "-c", str(arm_c), "-o", str(arm_o),
                    ],
                    check=True,
                )
                aud_arm = stg.audit_v6_vm_obj(arm_o, "aarch64")
                self.assertEqual(aud_arm["vm_hot_spills"], 0)
                self.assertEqual(aud_arm["vm_hot_calls"], 0)
                self.assertLessEqual(aud_arm["vm_hot_bytes"], 31232)  # <= 30.5 KiB

                crosstool_od = Path(
                    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/llvm-objdump"
                )
                od_bin = str(crosstool_od) if crosstool_od.is_file() else (shutil.which("llvm-objdump") or "objdump")
                dis = subprocess.check_output([od_bin, "-d", "-j", ".text.vm_hot", str(arm_o)], text=True)
                ldp_cnt = sum(1 for ln in dis.splitlines() if re.search(r"\bldp\s+x0,\s*x23\b", ln))
                self.assertGreaterEqual(ldp_cnt, 380)

    def _run_v6_c_harness(self, main_body_c: str) -> None:
        """Compile synthetic V6 runtime + Lean C harness and run the native test executable."""
        try:
            tc = opc.find_lean_toolchain_dir(ROOT_DIR)
        except RuntimeError:
            self.skipTest("Lean toolchain directory not available")
        clang23 = tc / "bin" / "clang"
        gcc_bin = shutil.which("gcc")
        if not clang23.is_file() or not gcc_bin:
            self.skipTest("clang23 or gcc not available")

        vm_c_src, _ = opc.transform_pack64_c(_make_synthetic_v6_pack64_c(), mode="v6-zen5")
        harness_c = _LEAN_HARNESS_SHIM_C + main_body_c
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            vm_c, vm_o = tdir / "vm.c", tdir / "vm.o"
            har_c, har_o = tdir / "harness.c", tdir / "harness.o"
            exe = tdir / "test_v6_exec"
            vm_c.write_text(vm_c_src, encoding="utf-8")
            har_c.write_text(harness_c, encoding="utf-8")
            subprocess.run(
                [
                    str(clang23), "--target=x86_64-linux-gnu", "--sysroot", str(tc),
                    "-nostdinc", "-isystem", str(tc / "include/clang"),
                    "-Os", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC",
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
            subprocess.run([str(exe)], check=True)

    def test_behavioral_execution_fast_entry_ret012_trunc_and_nostore(self) -> None:
        """Execute a compiled V6 binary testing fast-entry, h_ret0/1/2, RT_TRUNC(~0), and 0-store."""
        main_body_c = r"""
static lean_object *mk_trunc64_cold(uint16_t dst, uint16_t src) {
  /* RT_TRUNC = 31: uint64 mask @ 0, uint16 s0 @ 8, uint16 s1 @ 10 */
  lean_object *ins = lean_alloc_ctor(31, 0, 16);
  lean_ctor_set_uint64(ins, 0, ~0ULL);
  lean_ctor_set_uint16(ins, 8, dst);
  lean_ctor_set_uint16(ins, 10, src);
  return ins;
}

int main(void) {
  /* Program with 3 functions exercising:
   * fn 0 (entry=0, len=7, ar=1, rc=1, ns=10):
   *   0: call fn1 (void, writes 0x2a to mem[0])
   *   1: call fn2 (rc=2, returns (100, 200) into slots 2..3)
   *   2: cold RT_TRUNC(~0ULL) slot 4 <- slot 2
   *   3: ADDM64 slot 5 <- slot 4 + slot 3 (= 300)
   *   4: LD1 slot 6 <- mem[slot 0] (= 0x2a; slot 6 is dead after JS8!)
   *   5: JSGT8 slot 6 -> pc 6
   *   6: RET slot 5
   * fn 1 (entry=7, len=3, ar=1, rc=0, ns=4) -> h_ret0:
   *   7: MOVI32 slot 1 <- 0x2a
   *   8: ST1 mem[slot 0] <- slot 1
   *   9: RET 0
   * fn 2 (entry=10, len=3, ar=0, rc=2, ns=4) -> h_ret2:
   *  10: MOVI32 slot 0 <- 100
   *  11: MOVI32 slot 1 <- 200
   *  12: RET slot 0
   */
  lean_object *words = lean_alloc_sarray(1, 13 * 8, 13 * 8);
  uint8_t *wb = lean_sarray_cptr(words);
  memset(wb, 0, 13 * 8);
  put_word(wb, 0, 70, 0, 1, 0, 1);          /* CALL fn=1, arg=0, ret=1 */
  put_word(wb, 1, 70, 0, 2, 0, 2);          /* CALL fn=2, arg=0, ret=2 */
  put_word(wb, 2, 255, 0, 0, 0, 0);         /* COLD[0] = RT_TRUNC(~0ULL, s4, s2) */
  put_word(wb, 3, 9, 5, 4, 3, 0);           /* ADDM64 s5 = s4 + s3 */
  put_word(wb, 4, 41, 6, 0, 0, 0);          /* LD1 s6 = mem[s0] */
  put_word(wb, 5, 113, 6, 0, 0, 6 * 8);     /* JSGT8 s6 -> pc 6 (pcByte=48) */
  put_word(wb, 6, 68, 5, 0, 0, 0);          /* RET s5 */

  put_word(wb, 7, 10, 1, 0, 0, 0x2a);       /* MOVI32 s1 = 42 */
  put_word(wb, 8, 77, 1, 0, 0, 0);          /* ST1 mem[s0] = s1 */
  put_word(wb, 9, 68, 0, 0, 0, 0);          /* RET (void -> h_ret0) */

  put_word(wb, 10, 10, 0, 0, 0, 100);       /* MOVI32 s0 = 100 */
  put_word(wb, 11, 10, 1, 0, 0, 200);       /* MOVI32 s1 = 200 */
  put_word(wb, 12, 68, 0, 0, 0, 0);         /* RET s0..s1 (rc=2 -> h_ret2) */

  lean_object *consts = lean_alloc_sarray(1, 8, 8);
  memset(lean_sarray_cptr(consts), 0, 8);
  lean_object *cold = lean_alloc_array(1, 1);
  lean_array_cptr(cold)[0] = mk_trunc64_cold(4, 2);
  lean_object *fns = lean_alloc_array(3, 3);
  lean_array_cptr(fns)[0] = mk_fn_info(0, 7, 1, 1, 10);
  lean_array_cptr(fns)[1] = mk_fn_info(7, 3, 1, 0, 4);
  lean_array_cptr(fns)[2] = mk_fn_info(10, 3, 0, 2, 4);
  lean_object *empty_arr = lean_alloc_array(0, 0);

  lean_object *pp = lean_alloc_ctor(0, 8, 8);
  lean_ctor_set(pp, 0, words);
  lean_ctor_set(pp, 1, consts);
  lean_ctor_set(pp, 2, cold);
  lean_ctor_set(pp, 3, fns);
  lean_ctor_set(pp, 4, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 5, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 6, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 7, empty_arr);
  lean_ctor_set_uint64(pp, sizeof(void*) * 8, 0ULL);
  pp->m_rc = 0; /* persistent */

  for (int iter = 0; iter < 3; iter++) {
    lean_object *hi = lean_alloc_sarray(1, 80, 80);
    memset(lean_sarray_cptr(hi), 0, 80);
    lean_object *mem = lean_alloc_sarray(1, 64, 64);
    memset(lean_sarray_cptr(mem), 0, 64);
    lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
    lean_object *lst = lean_ctor_get(res, 0);
    lean_object *mout = lean_ctor_get(res, 1);
    if (lean_is_scalar(lst)) abort();
    uint64_t rv = lean_unbox_uint64(lean_ctor_get(lst, 0));
    if (rv != 300ULL || lean_sarray_cptr(mout)[0] != 0x2a) abort();
    lean_dec_ref(res);
  }

  /* Also verify non-persistent pp (m_rc == 1) executes without caching stale pointer */
  pp->m_rc = 1;
  {
    lean_object *hi = lean_alloc_sarray(1, 80, 80);
    memset(lean_sarray_cptr(hi), 0, 80);
    lean_object *mem = lean_alloc_sarray(1, 64, 64);
    memset(lean_sarray_cptr(mem), 0, 64);
    lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
    lean_object *lst = lean_ctor_get(res, 0);
    if (lean_is_scalar(lst) || lean_unbox_uint64(lean_ctor_get(lst, 0)) != 300ULL) abort();
    lean_dec_ref(res);
  }
  return 0;
}
"""
        self._run_v6_c_harness(main_body_c)

    def test_behavioral_v6_opcodes_136_to_142_and_cold_raw_tags(self) -> None:
        """Execute V6 opcodes 136..142 (fast fits_i32 + non-i32 disp fallback) and cold tags >= 66."""
        main_body_c = r"""
static lean_object *mk_cold_ld8x(uint16_t d, uint16_t b, uint16_t i, uint64_t disp, uint64_t mask) {
  lean_object *ins = lean_alloc_ctor(66, 0, 22);
  lean_ctor_set_uint64(ins, 0, disp); lean_ctor_set_uint64(ins, 8, mask);
  lean_ctor_set_uint16(ins, 16, d); lean_ctor_set_uint16(ins, 18, b); lean_ctor_set_uint16(ins, 20, i);
  return ins;
}
static lean_object *mk_cold_br2(unsigned tag, uint16_t a, uint16_t b, uint32_t tgt_pc_byte) {
  lean_object *ins = lean_alloc_ctor(tag, 0, 8);
  lean_ctor_set_uint32(ins, 0, tgt_pc_byte);
  lean_ctor_set_uint16(ins, 4, a); lean_ctor_set_uint16(ins, 6, b);
  return ins;
}

int main(void) {
  /*
   * Test both fast UK lowering (fits_i32) and cold fallback handlers for opcodes 136..142,
   * plus shifted Instr cold tags: 66 (.ld8x), 72 (.jeq), 84 (.incjlt).
   * Slots: 0: base=16, 1: idx=2, 2: const64=0x1122334455667788, 3: base_wrap=0xffffffff80000000.
   */
  lean_object *words = lean_alloc_sarray(1, 29 * 8, 29 * 8);
  uint8_t *wb = lean_sarray_cptr(words);
  memset(wb, 0, 29 * 8);
  /*  0 */ put_word5(wb, 0, 87, 2, 0, 0, 0, 0);          /* s2 = 0x1122334455667788 */
  /*  1 */ put_word5(wb, 1, 87, 3, 0, 0, 0, 1);          /* s3 = 0xffffffff80000000 */
  /*  2 */ put_word5(wb, 2, 138, 2, 0, 1, 0, 8);         /* st8x [16 + (2<<3) + 8 = 40] = s2 */
  /*  3 */ put_word5(wb, 3, 137, 5, 0, 1, 0, 8);         /* s5 = ld8x [40] */
  /*  4 */ put_word5(wb, 4, 140, 2, 0, 0, 0, 12);        /* st4d [16 + 12 = 28] = (u32)s2 */
  /*  5 */ put_word5(wb, 5, 139, 6, 0, 0, 0, 12);        /* s6 = ld4d [28] */
  /*  6 */ put_word5(wb, 6, 142, 2, 0, 0, 0, 4);         /* st1d [16 + 4 = 20] = (u8)s2 */
  /*  7 */ put_word5(wb, 7, 141, 7, 0, 0, 0, 4);         /* s7 = ld1d [20] */
  /*  8: non-i32 disp fallback paths (h_c_st8x_u, h_c_ld_gen, h_c_st4d_u, h_c_st1d_u) */
  /*  8 */ put_word5(wb, 8, 138, 2, 3, 1, 0, 0x80000008U); /* st8x [base_wrap + 16 + 0x80000008 = 24] = s2 */
  /*  9 */ put_word5(wb, 9, 137, 8, 3, 1, 0, 0x80000008U); /* s8 = ld8x [24] */
  /* 10 */ put_word5(wb, 10, 140, 2, 3, 0, 0, 0x80000050U); /* st4d [80] = (u32)s2 */
  /* 11 */ put_word5(wb, 11, 139, 9, 3, 0, 0, 0x80000050U); /* s9 = ld4d [80] */
  /* 12 */ put_word5(wb, 12, 142, 2, 3, 0, 0, 0x80000060U); /* st1d [96] = (u8)s2 */
  /* 13 */ put_word5(wb, 13, 141, 10, 3, 0, 0, 0x80000060U);/* s10 = ld1d [96] */
  /* 14 */ put_word5(wb, 14, 136, 11, 1, 5, 6, 0);          /* s11 = s1 ? s5 : s6 */
  /* 15 */ put_word5(wb, 15, 136, 12, 13, 5, 10, 0);        /* s12 = s13(=0) ? s5 : s10 */
  /* 16 */ put_word5(wb, 16, 255, 0, 0, 0, 0, 0);           /* s14 = cold ld8x(mask=0xffff) [40] */
  /* 17 */ put_word5(wb, 17, 255, 0, 0, 0, 0, 1);           /* cold incjlt(84): s15 < s1(=2) -> pc 17 */
  /* 18 */ put_word5(wb, 18, 255, 0, 0, 0, 0, 2);           /* cold jeq(72): s15 == s1 -> pc 20 */
  /* 19 */ put_word5(wb, 19, 255, 0, 0, 0, 0, 3);           /* unreachable trap(59) */
  /* 20..27: persist every loaded/selected value into mem[128..191] via st8d so C checks all 64 bits */
  /* 20 */ put_word5(wb, 20, 95, 5, 0, 0, 0, 112);
  /* 21 */ put_word5(wb, 21, 95, 6, 0, 0, 0, 120);
  /* 22 */ put_word5(wb, 22, 95, 7, 0, 0, 0, 128);
  /* 23 */ put_word5(wb, 23, 95, 8, 0, 0, 0, 136);
  /* 24 */ put_word5(wb, 24, 95, 9, 0, 0, 0, 144);
  /* 25 */ put_word5(wb, 25, 95, 10, 0, 0, 0, 152);
  /* 26 */ put_word5(wb, 26, 95, 12, 0, 0, 0, 160);
  /* 27 */ put_word5(wb, 27, 95, 14, 0, 0, 0, 168);
  /* 28 */ put_word5(wb, 28, 68, 11, 0, 0, 0, 0);

  lean_object *consts = lean_alloc_sarray(1, 16, 16);
  uint64_t c0 = 0x1122334455667788ULL, c1 = 0xffffffff80000000ULL;
  memcpy(lean_sarray_cptr(consts), &c0, 8);
  memcpy(lean_sarray_cptr(consts) + 8, &c1, 8);

  lean_object *cold = lean_alloc_array(4, 4);
  lean_array_cptr(cold)[0] = mk_cold_ld8x(14, 0, 1, 8ULL, 0xffffULL);
  lean_array_cptr(cold)[1] = mk_cold_br2(84, 15, 1, 17);     /* RT_INCJLT = 84 (word pc 17) */
  lean_array_cptr(cold)[2] = mk_cold_br2(72, 15, 1, 20);     /* RT_JEQ = 72 (word pc 20) */
  lean_array_cptr(cold)[3] = lean_alloc_ctor(59, 0, 0);      /* RT_TRAP = 59 */

  lean_object *fns = lean_alloc_array(1, 1);
  lean_array_cptr(fns)[0] = mk_fn_info(0, 29, 2, 1, 16);
  lean_object *empty_arr = lean_alloc_array(0, 0);

  lean_object *pp = lean_alloc_ctor(0, 8, 8);
  lean_ctor_set(pp, 0, words); lean_ctor_set(pp, 1, consts); lean_ctor_set(pp, 2, cold);
  lean_ctor_set(pp, 3, fns); lean_ctor_set(pp, 4, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 5, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 6, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 7, empty_arr);
  lean_ctor_set_uint64(pp, sizeof(void*) * 8, 0ULL);
  pp->m_rc = 0;

  lean_object *hi = lean_alloc_sarray(1, 128, 128);
  memset(lean_sarray_cptr(hi), 0, 128);
  uint64_t base_v = 16, idx_v = 2;
  memcpy(lean_sarray_cptr(hi), &base_v, 8);
  memcpy(lean_sarray_cptr(hi) + 8, &idx_v, 8);

  lean_object *mem = lean_alloc_sarray(1, 256, 256);
  memset(lean_sarray_cptr(mem), 0xff, 256); /* poison bytes to catch dirty zero-ext */

  lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
  lean_object *lst = lean_ctor_get(res, 0);
  lean_object *mout = lean_ctor_get(res, 1);
  if (lean_is_scalar(lst)) abort();
  if (lean_unbox_uint64(lean_ctor_get(lst, 0)) != 0x1122334455667788ULL) abort();

  const uint8_t *mp = lean_sarray_cptr(mout);
  uint64_t got[8] = {0};
  memcpy(got, mp + 128, 64);
  if (got[0] != 0x1122334455667788ULL) abort(); /* ld8x fast */
  if (got[1] != 0x55667788ULL) abort();          /* ld4d fast zero-ext */
  if (got[2] != 0x88ULL) abort();                /* ld1d fast zero-ext */
  if (got[3] != 0x1122334455667788ULL) abort(); /* ld8x fallback */
  if (got[4] != 0x55667788ULL) abort();          /* ld4d fallback zero-ext */
  if (got[5] != 0x88ULL) abort();                /* ld1d fallback zero-ext */
  if (got[6] != 0x88ULL) abort();                /* select false arm */
  if (got[7] != 0x7788ULL) abort();              /* cold ld8x partial mask */
  lean_dec_ref(res);
  return 0;
}
"""
        self._run_v6_c_harness(main_body_c)

    def test_behavioral_v6_unsuper_fixes_15_79_and_superops_143_to_155(self) -> None:
        """Execute fixed `unsuper_first_op` cases (15->11, 79->17) and superops 143..155 via V6."""
        main_body_c = r"""
int main(void) {
  lean_object *words = lean_alloc_sarray(1, 50 * 8, 50 * 8);
  uint8_t *wb = lean_sarray_cptr(words);
  memset(wb, 0, 50 * 8);

  /* 146 (st4x + st4x), 148 (st4x + addI64) */
  /*  0 */ put_word5(wb, 0, 146, 4, 1, 2, 0, 4);        /* st4x [16 + (1<<2) + 4 = 24] = s4 */
  /*  1 */ put_word5(wb, 1, 22, 7, 1, 2, 0, 8);         /* st4x [28] = s7 */
  /*  2 */ put_word5(wb, 2, 148, 4, 1, 2, 0, 12);       /* st4x [32] = s4 */
  /*  3 */ put_word5(wb, 3, 11, 8, 0, 0, 0, 9);         /* addI64 s8 = s0 + 9 */

  /* 143 (ld4x + jtstC8) */
  /*  4 */ put_word5(wb, 4, 143, 9, 1, 2, 0, 4);        /* ld4x s9 = [24] (0x11223344) */
  /*  5 */ put_word5(wb, 5, 50, 9, 0, 0, 0, 7 * 8);     /* jtstC8 s9 & consts[0](0x200000) -> 7 */
  /*  6 */ put_word5(wb, 6, 255, 0, 0, 0, 0, 0);        /* TRAP */

  /* 144 (ld4x + jtst8) */
  /*  7 */ put_word5(wb, 7, 144, 10, 1, 2, 0, 8);       /* ld4x s10 = [28] (0x55667788) */
  /*  8 */ put_word5(wb, 8, 61, 10, 8, 0, 0, 10 * 8);   /* jtst8 s10 & 8 -> 10 */
  /*  9 */ put_word5(wb, 9, 255, 0, 0, 0, 0, 0);        /* TRAP */

  /* 145 (ld1x + jntst8) */
  /* 10 */ put_word5(wb, 10, 145, 11, 1, 3, 0, 4);      /* ld1x s11 = [16 + 4 + 4 = 24] (0x44) */
  /* 11 */ put_word5(wb, 11, 72, 11, 1, 0, 0, 13 * 8); /* jntst8 (s11 & 1)==0 -> 13 */
  /* 12 */ put_word5(wb, 12, 255, 0, 0, 0, 0, 0);       /* TRAP */

  /* 147 (ld4x + jne) */
  /* 13 */ put_word5(wb, 13, 147, 12, 1, 2, 0, 12);     /* ld4x s12 = [32] (0x11223344) */
  /* 14 */ put_word5(wb, 14, 46, 12, 7, 0, 0, 16 * 8); /* jne s12 != s7 -> 16 */
  /* 15 */ put_word5(wb, 15, 255, 0, 0, 0, 0, 0);       /* TRAP */

  /* 15 (addI64 + jult), NOT 12 (lshrI); 79 (addI32 + jult), NOT 66 (ld1x) */
  /* 16 */ put_word5(wb, 16, 15, 13, 0, 0, 0, 5);       /* s13 = s0 + 5 = 0x100000005ULL */
  /* 17 */ put_word5(wb, 17, 0, 13, 6, 0, 0, 6 * 8);    /* jult s13 < s6 (false) */
  /* 18 */ put_word5(wb, 18, 79, 14, 0, 0, 0, 7);       /* s14 = (uint32_t)(s0 + 7) = 7ULL */
  /* 19 */ put_word5(wb, 19, 0, 14, 6, 0, 0, 21 * 8);   /* jult s14 < s6 (7 < 10 -> 21) */
  /* 20 */ put_word5(wb, 20, 255, 0, 0, 0, 0, 0);       /* TRAP */

  /* 149..155 (cmp* + select) */
  /* 21 */ put_word5(wb, 21, 149, 17, 5, 6, 0, 0);      /* cmpUgt: 20 > 10 = 1 */
  /* 22 */ put_word5(wb, 22, 136, 18, 17, 15, 16, 0);   /* s18 = 111 */
  /* 23 */ put_word5(wb, 23, 150, 19, 5, 6, 0, 0);      /* cmpUlt: 20 < 10 = 0 */
  /* 24 */ put_word5(wb, 24, 136, 20, 19, 15, 16, 0);   /* s20 = 222 */
  /* 25 */ put_word5(wb, 25, 151, 21, 5, 0, 0, 10);     /* cmpIne32: 20 != 10 = 1 */
  /* 26 */ put_word5(wb, 26, 136, 22, 21, 15, 16, 0);   /* s22 = 111 */
  /* 27 */ put_word5(wb, 27, 152, 23, 6, 0, 0, 10);     /* cmpIeq32: 10 == 10 = 1 */
  /* 28 */ put_word5(wb, 28, 136, 24, 23, 15, 16, 0);   /* s24 = 111 */
  /* 29 */ put_word5(wb, 29, 153, 25, 6, 5, 0, 0);      /* cmpUge: 10 >= 20 = 0 */
  /* 30 */ put_word5(wb, 30, 136, 26, 25, 15, 16, 0);   /* s26 = 222 */
  /* 31 */ put_word5(wb, 31, 154, 27, 6, 0, 0, 10);     /* cmpIuge32: 10 >= 10 = 1 */
  /* 32 */ put_word5(wb, 32, 136, 28, 27, 15, 16, 0);   /* s28 = 111 */
  /* 33 */ put_word5(wb, 33, 155, 29, 5, 5, 0, 0);      /* cmpEq: 20 == 20 = 1 */
  /* 34 */ put_word5(wb, 34, 136, 30, 29, 15, 16, 0);   /* s30 = 111 */

  const uint8_t out_slots[14] = {8, 9, 10, 11, 12, 13, 14, 18, 20, 22, 24, 26, 28, 30};
  for (size_t k = 0; k < 14; k++) {
    put_word5(wb, 35 + k, 95, out_slots[k], 1, 0, 0, (uint32_t)(112 + k * 8));
  }
  /* 49 */ put_word5(wb, 49, 68, 13, 0, 0, 0, 0);       /* RET s13 */

  lean_object *consts = lean_alloc_sarray(1, 8, 8);
  uint64_t c0 = 0x200000ULL;
  memcpy(lean_sarray_cptr(consts), &c0, 8);
  lean_object *cold = lean_alloc_array(1, 1);
  lean_array_cptr(cold)[0] = lean_alloc_ctor(59, 0, 0); /* RT_TRAP = 59 */
  lean_object *fns = lean_alloc_array(1, 1);
  lean_array_cptr(fns)[0] = mk_fn_info(0, 50, 17, 1, 32);
  lean_object *empty_arr = lean_alloc_array(0, 0);

  lean_object *pp = lean_alloc_ctor(0, 8, 8);
  lean_ctor_set(pp, 0, words); lean_ctor_set(pp, 1, consts); lean_ctor_set(pp, 2, cold);
  lean_ctor_set(pp, 3, fns); lean_ctor_set(pp, 4, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 5, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 6, empty_arr);
  lean_inc_ref(empty_arr); lean_ctor_set(pp, 7, empty_arr);
  lean_ctor_set_uint64(pp, sizeof(void*) * 8, 0ULL);
  pp->m_rc = 0;

  lean_object *hi = lean_alloc_sarray(1, 256, 256);
  memset(lean_sarray_cptr(hi), 0, 256);
  const uint64_t init_vals[17] = {
    0x100000000ULL, 16ULL, 1ULL, 4ULL, 0x11223344ULL, 20ULL, 10ULL, 0x55667788ULL,
    0, 0, 0, 0, 0, 0, 0, 111ULL, 222ULL
  };
  memcpy(lean_sarray_cptr(hi), init_vals, sizeof(init_vals));

  lean_object *mem = lean_alloc_sarray(1, 256, 256);
  memset(lean_sarray_cptr(mem), 0, 256);

  lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(pp, 0, hi, mem, lean_box(0), 1);
  lean_object *lst = lean_ctor_get(res, 0);
  lean_object *mout = lean_ctor_get(res, 1);
  if (lean_is_scalar(lst)) abort();
  if (lean_unbox_uint64(lean_ctor_get(lst, 0)) != 0x100000005ULL) abort();

  const uint8_t *mp = lean_sarray_cptr(mout);
  uint32_t st0 = 0, st1 = 0, st2 = 0;
  memcpy(&st0, mp + 24, 4); memcpy(&st1, mp + 28, 4); memcpy(&st2, mp + 32, 4);
  if (st0 != 0x11223344U || st1 != 0x55667788U || st2 != 0x11223344U) abort();

  uint64_t got[14] = {0};
  memcpy(got, mp + 128, sizeof(got));
  const uint64_t exp[14] = {
    0x100000009ULL, 0x11223344ULL, 0x55667788ULL, 0x44ULL,
    0x11223344ULL, 0x100000005ULL, 7ULL,
    111ULL, 222ULL, 111ULL, 111ULL, 222ULL, 111ULL, 111ULL
  };
  for (size_t k = 0; k < 14; k++) {
    if (got[k] != exp[k]) abort();
  }
  lean_dec_ref(res);
  return 0;
}
"""
        self._run_v6_c_harness(main_body_c)


if __name__ == "__main__":
    unittest.main()
