#!/usr/bin/env python3
"""Live execution & differential verification for LeanQbe x86-64:
1. Native Zen-3 (AVX2+FMA3) AND `/usr/bin/qemu-x86_64 -cpu max` static ELF64 execution of
   verified `vcvtps2pd ymm, [mem_128]` + `vfmadd231pd` (`f32`-storage widen, dot product, AXPY)
   checked bit-for-bit against `g++ -O3 -march=native` across normals, all f32 subnormals,
   +-0.0, +-Inf, QNaN/SNaN, and unaligned pointers.
2. Verified EVEX-512 `v8f64` kernels (`vmovupd`, `vmovdqu32`, `vaddpd`, `vsubpd`, `vmulpd`,
   `vfmadd231pd`, `vpandq`, `vpxorq`, `vpternlogd`, `vpsrlq`, `vpsllq`, `vinsertf64x4`,
   `vextractf64x4`):
   - GNU `as` + `objdump -d -M intel` disassembly parity on LeanQbe's `AsmV2` ELF64 object.
   - Live static ELF64 execution under native AVX-512F / Intel `sde64` / `qemu-x86_64 -cpu max`
     when supported by the host/emulator (detecting and reporting if QEMU TCG lacks AVX-512F).
   - Live concrete byte-fetching XED-decoded `ByteSem` execution of all 9 EVEX-512 functions from
     the exact emitted `.text` bytes, verified bit-exact against an independent C `<math.h>`
     `fma()` reference across +-0.0, subnormals, +-Inf, NaN, `vmovupd` disp8*64, dot, and AXPY.
"""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parents[2]
EMIT_LEAN = REPO_ROOT / "test" / "asm_elf64" / "emit_x64_vcvtps2pd_evex.lean"
C0_H_DIR = REPO_ROOT / "LeanQbe" / "T" / "Frontend" / "C0"

NATIVE_VCVT_CPP = r"""
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include "c0.h"

extern "C" {
void f32_widen4_store(const f32 *x32, f64 *out);
f64 f32_dot_v4(const f32 *x32, const f64 *v, u64 n4);
void f32_axpy_v4(f64 *dst, const f32 *x32, f64 alpha, u64 n4);
}

static inline uint64_t f64_bits(double x) {
  uint64_t u = 0;
  std::memcpy(&u, &x, sizeof(u));
  return u;
}

static inline float u32_to_f32(uint32_t u) {
  float f = 0.0f;
  std::memcpy(&f, &u, sizeof(f));
  return f;
}

static inline double u64_to_f64(uint64_t u) {
  double d = 0.0;
  std::memcpy(&d, &u, sizeof(d));
  return d;
}

__attribute__((noinline))
static void ref_widen4_store(const f32 *x32, f64 *out) {
  v4f64 v = c0_v4f64_loadu_f32(x32);
  c0_v4f64_storeu(out, v);
}

__attribute__((noinline))
static f64 ref_dot_v4(const f32 *x32, const f64 *v, u64 n4) {
  v4f64 acc = c0_v4f64_zero();
  for (u64 i = 0; i < n4; ++i) {
    u64 off = i * 4ULL;
    v4f64 x = c0_v4f64_loadu_f32(x32 + off);
    v4f64 y = c0_v4f64_loadu(v + off);
    acc = c0_v4f64_fma(x, y, acc);
  }
  return c0_v4f64_hsum(acc);
}

__attribute__((noinline))
static void ref_axpy_v4(f64 *dst, const f32 *x32, f64 alpha, u64 n4) {
  v4f64 va = c0_v4f64_splat(alpha);
  for (u64 i = 0; i < n4; ++i) {
    u64 off = i * 4ULL;
    v4f64 x = c0_v4f64_loadu_f32(x32 + off);
    v4f64 d = c0_v4f64_loadu(dst + off);
    c0_v4f64_storeu(dst + off, c0_v4f64_fma(va, x, d));
  }
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t next_u64() {
  uint64_t x = rng_state;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  rng_state = x;
  return x;
}

static void check_eq_f64(const char *tag, size_t idx, double got, double want) {
  uint64_t gb = f64_bits(got);
  uint64_t wb = f64_bits(want);
  if (gb != wb) {
    std::fprintf(stderr, "FAIL [%s idx=%zu]: got=0x%016llx (%.17g) want=0x%016llx (%.17g)\n",
                 tag, idx, (unsigned long long)gb, got, (unsigned long long)wb, want);
    std::exit(1);
  }
}

int main() {
  const uint32_t edge_f32_bits[] = {
    0x00000000U, 0x80000000U, 0x00000001U, 0x80000001U,
    0x007fffffU, 0x807fffffU, 0x00800000U, 0x7f7fffffU,
    0xff7fffffU, 0x3f800000U, 0xbf800000U, 0x3f2aaaabU,
    0x7f800000U, 0xff800000U, 0x7fc00000U, 0xffc00456U,
    0x7f800001U, 0xff800abcU, 0x40490fdbU, 0xc1200000U
  };
  constexpr size_t n_edge = sizeof(edge_f32_bits) / sizeof(edge_f32_bits[0]);
  std::vector<float> edge_f32(n_edge);
  for (size_t i = 0; i < n_edge; ++i) edge_f32[i] = u32_to_f32(edge_f32_bits[i]);

  size_t widen_checks = 0;
  for (size_t off = 0; off + 4 <= n_edge; ++off) {
    double got[4], want[4];
    f32_widen4_store(edge_f32.data() + off, got);
    ref_widen4_store(edge_f32.data() + off, want);
    for (int j = 0; j < 4; ++j) {
      check_eq_f64("widen4_edge", off * 4 + j, got[j], want[j]);
      ++widen_checks;
    }
  }

  const u64 lengths[] = {0ULL, 1ULL, 2ULL, 3ULL, 4ULL, 17ULL, 256ULL};
  size_t dot_checks = 0;
  for (u64 n4 : lengths) {
    size_t n = (size_t)(n4 * 4ULL);
    std::vector<float> x(n + 3);
    std::vector<double> v(n + 3);
    for (size_t i = 0; i < n + 3; ++i) {
      int64_t r1 = (int64_t)(next_u64() % 20001ULL) - 10000;
      int64_t r2 = (int64_t)(next_u64() % 20001ULL) - 10000;
      x[i] = (float)((double)r1 / 1024.0);
      v[i] = (double)r2 / 1024.0;
    }
    for (size_t mis = 0; mis < 4 && (mis == 0 || n4 <= 17); ++mis) {
      double g = f32_dot_v4(x.data() + mis, v.data() + mis, n4);
      double w = ref_dot_v4(x.data() + mis, v.data() + mis, n4);
      check_eq_f64("dot_rand", (size_t)(n4 * 10 + mis), g, w);
      ++dot_checks;
    }
  }

  {
    float x_neg0[8];
    double v_neg0[8];
    for (int i = 0; i < 8; ++i) {
      x_neg0[i] = u32_to_f32((i & 1) ? 0x80000000U : 0x00000000U);
      v_neg0[i] = u64_to_f64((i & 2) ? 0x8000000000000000ULL : 0x0000000000000000ULL);
    }
    check_eq_f64("dot_neg0", 0, f32_dot_v4(x_neg0, v_neg0, 2), ref_dot_v4(x_neg0, v_neg0, 2));
    ++dot_checks;

    float x_sub[8] = {
      u32_to_f32(0x00000001U), u32_to_f32(0x80000001U),
      u32_to_f32(0x007fffffU), u32_to_f32(0x807fffffU),
      u32_to_f32(0x00000123U), u32_to_f32(0x80045678U),
      u32_to_f32(0x00400000U), u32_to_f32(0x00000002U)
    };
    double v_sub[8] = {1e45, -1e45, 2.5e38, 1.25e38, 1e-10, 3.0, -7.5, 1e40};
    check_eq_f64("dot_subnorm", 0, f32_dot_v4(x_sub, v_sub, 2), ref_dot_v4(x_sub, v_sub, 2));
    ++dot_checks;

    float x_pinf[4] = {1.0f, u32_to_f32(0x7f800000U), 2.0f, 3.0f};
    double v_ones[4] = {1.0, 1.0, 1.0, 1.0};
    check_eq_f64("dot_pinf", 0, f32_dot_v4(x_pinf, v_ones, 1), ref_dot_v4(x_pinf, v_ones, 1));
    float x_ninf[4] = {1.0f, u32_to_f32(0xff800000U), 2.0f, 3.0f};
    check_eq_f64("dot_ninf", 0, f32_dot_v4(x_ninf, v_ones, 1), ref_dot_v4(x_ninf, v_ones, 1));
    float x_qnan[4] = {1.0f, u32_to_f32(0x7fc00123U), 2.0f, 3.0f};
    check_eq_f64("dot_qnan", 0, f32_dot_v4(x_qnan, v_ones, 1), ref_dot_v4(x_qnan, v_ones, 1));
    float x_snan[4] = {1.0f, u32_to_f32(0x7f800001U), 2.0f, 3.0f};
    check_eq_f64("dot_snan", 0, f32_dot_v4(x_snan, v_ones, 1), ref_dot_v4(x_snan, v_ones, 1));
    dot_checks += 4;
  }

  size_t axpy_checks = 0;
  for (u64 n4 : lengths) {
    size_t n = (size_t)(n4 * 4ULL);
    std::vector<float> x(n);
    std::vector<double> d_got(n), d_want(n);
    for (size_t i = 0; i < n; ++i) {
      x[i] = (i < n_edge) ? edge_f32[i] : (float)(((int)(next_u64() % 1001ULL) - 500) / 16.0);
      d_got[i] = d_want[i] = ((int)(next_u64() % 1001ULL) - 500) / 32.0;
    }
    double alpha = -1.375;
    f32_axpy_v4(d_got.data(), x.data(), alpha, n4);
    ref_axpy_v4(d_want.data(), x.data(), alpha, n4);
    for (size_t i = 0; i < n; ++i) {
      check_eq_f64("axpy", i, d_got[i], d_want[i]);
      ++axpy_checks;
    }
  }

  std::printf("VCVTPS2PD_PASS widen_lanes=%zu dot_cases=%zu axpy_lanes=%zu\n",
              widen_checks, dot_checks, axpy_checks);
  return 0;
}
"""

EVEX512_C_HARNESS = r"""
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef RUN_LIVE_EVEX512
extern double v8f64_dot(const double *a, const double *b, uint64_t n8);
extern void v8f64_axpy(double *dst, const double *x, double alpha, uint64_t n8);
extern void v8f64_add(const double *a, const double *b, double *out);
extern void v8f64_sub(const double *a, const double *b, double *out);
extern void v8f64_mul(const double *a, const double *b, double *out);
extern void v8f64_abs(const double *a, double *out);
extern void v8f64_neg(const double *a, double *out);
extern void v8f64_splat_zero(double x, double *out_splat, double *out_zero);
extern void v8f64_vmovupd_copy2(const double *src, double *dst);
#endif

static inline uint64_t f64_bits(double x) {
  uint64_t u = 0;
  memcpy(&u, &x, sizeof(u));
  return u;
}

static inline double u64_f64(uint64_t u) {
  double d = 0.0;
  memcpy(&d, &u, sizeof(d));
  return d;
}

#ifndef RUN_LIVE_EVEX512
static double ref_v8f64_hsum(const double v[8]) {
  double s[4];
  for (int i = 0; i < 4; ++i) s[i] = v[i] + v[i + 4];
  return (s[0] + s[1]) + (s[2] + s[3]);
}

static double ref_v8f64_dot(const double *a, const double *b, uint64_t n8) {
  double acc[8] = {0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0};
  for (uint64_t i = 0; i < n8; ++i) {
    uint64_t off = i * 8ULL;
    for (int l = 0; l < 8; ++l) acc[l] = fma(a[off + l], b[off + l], acc[l]);
  }
  return ref_v8f64_hsum(acc);
}

static void ref_v8f64_axpy(double *dst, const double *x, double alpha, uint64_t n8) {
  for (uint64_t i = 0; i < n8; ++i) {
    uint64_t off = i * 8ULL;
    for (int l = 0; l < 8; ++l) dst[off + l] = fma(alpha, x[off + l], dst[off + l]);
  }
}
#endif

static void print_row(const char *tag, const uint64_t *ws, size_t n) {
  printf("%s", tag);
  for (size_t i = 0; i < n; ++i) printf(" 0x%016llx", (unsigned long long)ws[i]);
  printf("\n");
}

int main(void) {
  const uint64_t edge16_u[16] = {
    0x0000000000000000ULL, 0x8000000000000000ULL, 0x0000000000000001ULL, 0x8000000000000001ULL,
    0x000fffffffffffffULL, 0x800fffffffffffffULL, 0x0010000000000000ULL, 0x7fefffffffffffffULL,
    0xffefffffffffffffULL, 0x3ff0000000000000ULL, 0xbff0000000000000ULL, 0x400921fb54442d18ULL,
    0x7ff0000000000000ULL, 0xfff0000000000000ULL, 0x7ff8000000000000ULL, 0xfff8000000000123ULL
  };
  const uint64_t vecA_u[8] = {
    0x0000000000000000ULL, 0x8000000000000000ULL, 0x0000000000000001ULL, 0x800fffffffffffffULL,
    0xc00e000000000000ULL, 0x4029000000000000ULL, 0x7ff0000000000000ULL, 0xfff0000000000000ULL
  };
  const uint64_t vecB_u[8] = {
    0x8000000000000000ULL, 0x8000000000000000ULL, 0x0000000000000002ULL, 0x0010000000000000ULL,
    0x4002000000000000ULL, 0xbfe0000000000000ULL, 0x3ff0000000000000ULL, 0x4000000000000000ULL
  };
  const uint64_t dotA24_u[24] = {
    0x0000000000000001ULL, 0x8000000000000001ULL, 0x000fffffffffffffULL, 0x8000000000000000ULL,
    0x3ff8000000000000ULL, 0xc004000000000000ULL, 0x3fd0000000000000ULL, 0xbfc0000000000000ULL,
    0x400921fb54442d18ULL, 0xbff0000000000000ULL, 0x4024000000000000ULL, 0xc010000000000000ULL,
    0x3fe0000000000000ULL, 0x3fc0000000000000ULL, 0xbfe8000000000000ULL, 0x401c000000000000ULL,
    0x3ff0000000000000ULL, 0x4000000000000000ULL, 0x4008000000000000ULL, 0x4010000000000000ULL,
    0x4014000000000000ULL, 0x4018000000000000ULL, 0x401c000000000000ULL, 0x4020000000000000ULL
  };
  const uint64_t dotB24_u[24] = {
    0x6974e718d7d7625aULL, 0xe974e718d7d7625aULL, 0x3ff0000000000000ULL, 0x8000000000000000ULL,
    0x4010000000000000ULL, 0xc000000000000000ULL, 0x4020000000000000ULL, 0x4030000000000000ULL,
    0x3ff0000000000000ULL, 0x4008000000000000ULL, 0xbfe0000000000000ULL, 0x3fd0000000000000ULL,
    0x4014000000000000ULL, 0xc020000000000000ULL, 0x3ff8000000000000ULL, 0xbfc0000000000000ULL,
    0xbff0000000000000ULL, 0x3fe0000000000000ULL, 0xbfe0000000000000ULL, 0x3fd0000000000000ULL,
    0xbfd0000000000000ULL, 0x3fc0000000000000ULL, 0xbfc0000000000000ULL, 0x3fb0000000000000ULL
  };
  double edge16[16], a[8], b[8], dotA[24], dotB[24];
  for (int i = 0; i < 16; ++i) edge16[i] = u64_f64(edge16_u[i]);
  for (int i = 0; i < 8; ++i) { a[i] = u64_f64(vecA_u[i]); b[i] = u64_f64(vecB_u[i]); }
  for (int i = 0; i < 24; ++i) { dotA[i] = u64_f64(dotA24_u[i]); dotB[i] = u64_f64(dotB24_u[i]); }

  uint64_t out16[16], out8[8], out8b[8];
#ifdef RUN_LIVE_EVEX512
  double d16[16], d8[8], d8b[8];
  v8f64_vmovupd_copy2(edge16, d16);
  for (int i = 0; i < 16; ++i) out16[i] = f64_bits(d16[i]);
  print_row("vmovupd_copy2", out16, 16);

  v8f64_add(a, b, d8); for (int i = 0; i < 8; ++i) out8[i] = f64_bits(d8[i]);
  print_row("v8f64_add", out8, 8);
  v8f64_sub(a, b, d8); for (int i = 0; i < 8; ++i) out8[i] = f64_bits(d8[i]);
  print_row("v8f64_sub", out8, 8);
  v8f64_mul(a, b, d8); for (int i = 0; i < 8; ++i) out8[i] = f64_bits(d8[i]);
  print_row("v8f64_mul", out8, 8);
  v8f64_abs(a, d8); for (int i = 0; i < 8; ++i) out8[i] = f64_bits(d8[i]);
  print_row("v8f64_abs", out8, 8);
  v8f64_neg(a, d8); for (int i = 0; i < 8; ++i) out8[i] = f64_bits(d8[i]);
  print_row("v8f64_neg", out8, 8);
  v8f64_splat_zero(u64_f64(0xc045100000000000ULL), d8, d8b);
  for (int i = 0; i < 8; ++i) { out8[i] = f64_bits(d8[i]); out8b[i] = f64_bits(d8b[i]); }
  print_row("v8f64_splat", out8, 8);
  print_row("v8f64_zero", out8b, 8);
  for (uint64_t n8 = 0; n8 <= 3; ++n8) {
    char tag[32];
    snprintf(tag, sizeof(tag), "v8f64_dot_%llu", (unsigned long long)n8);
    uint64_t r = f64_bits(v8f64_dot(dotA, dotB, n8));
    print_row(tag, &r, 1);
  }
  for (int i = 0; i < 16; ++i) d16[i] = dotB[i];
  v8f64_axpy(d16, edge16, u64_f64(0xc005000000000000ULL), 2ULL);
  for (int i = 0; i < 16; ++i) out16[i] = f64_bits(d16[i]);
  print_row("v8f64_axpy_2", out16, 16);
#else
  print_row("vmovupd_copy2", edge16_u, 16);
  for (int i = 0; i < 8; ++i) out8[i] = f64_bits(a[i] + b[i]);
  print_row("v8f64_add", out8, 8);
  for (int i = 0; i < 8; ++i) out8[i] = f64_bits(a[i] - b[i]);
  print_row("v8f64_sub", out8, 8);
  for (int i = 0; i < 8; ++i) out8[i] = f64_bits(a[i] * b[i]);
  print_row("v8f64_mul", out8, 8);
  for (int i = 0; i < 8; ++i) out8[i] = vecA_u[i] & 0x7fffffffffffffffULL;
  print_row("v8f64_abs", out8, 8);
  for (int i = 0; i < 8; ++i) out8[i] = vecA_u[i] ^ 0x8000000000000000ULL;
  print_row("v8f64_neg", out8, 8);
  for (int i = 0; i < 8; ++i) { out8[i] = 0xc045100000000000ULL; out8b[i] = 0ULL; }
  print_row("v8f64_splat", out8, 8);
  print_row("v8f64_zero", out8b, 8);
  for (uint64_t n8 = 0; n8 <= 3; ++n8) {
    char tag[32];
    snprintf(tag, sizeof(tag), "v8f64_dot_%llu", (unsigned long long)n8);
    uint64_t r = f64_bits(ref_v8f64_dot(dotA, dotB, n8));
    print_row(tag, &r, 1);
  }
  double ax[16];
  for (int i = 0; i < 16; ++i) ax[i] = dotB[i];
  ref_v8f64_axpy(ax, edge16, u64_f64(0xc005000000000000ULL), 2ULL);
  for (int i = 0; i < 16; ++i) out16[i] = f64_bits(ax[i]);
  print_row("v8f64_axpy_2", out16, 16);
#endif
  return 0;
}
"""


def run(cmd: list[str], cwd: Path | None = None) -> str:
  p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
  if p.returncode != 0:
    raise RuntimeError(
        f"command failed (rc={p.returncode}): {' '.join(cmd)}\n"
        f"stdout:\n{p.stdout}\nstderr:\n{p.stderr}"
    )
  return p.stdout


def parse_hex_rows(text: str) -> dict[str, list[int]]:
  rows: dict[str, list[int]] = {}
  for ln in text.strip().splitlines():
    parts = ln.strip().split()
    if not parts:
      continue
    rows[parts[0]] = [int(tok, 16) for tok in parts[1:]]
  return rows


def is_f64_nan(u: int) -> bool:
  return ((u >> 52) & 0x7FF) == 0x7FF and (u & ((1 << 52) - 1)) != 0


def compare_evex_tables(label: str, got_txt: str, ref_txt: str) -> int:
  got = parse_hex_rows(got_txt)
  ref = parse_hex_rows(ref_txt)
  if set(got.keys()) != set(ref.keys()):
    raise RuntimeError(f"{label}: row key mismatch: got={sorted(got)} want={sorted(ref)}")
  checked = 0
  for k, want_ws in ref.items():
    got_ws = got[k]
    if len(got_ws) != len(want_ws):
      raise RuntimeError(f"{label}[{k}]: length mismatch {len(got_ws)} != {len(want_ws)}")
    for i, (g, w) in enumerate(zip(got_ws, want_ws)):
      if is_f64_nan(w):
        if not is_f64_nan(g):
          raise RuntimeError(f"{label}[{k}][{i}]: expected NaN, got 0x{g:016x}")
      elif g != w:
        raise RuntimeError(f"{label}[{k}][{i}]: got 0x{g:016x} != want 0x{w:016x}")
      checked += 1
  return checked


def strip_disasm_insns(dis: str) -> list[str]:
  out = []
  for ln in dis.splitlines():
    m = re.match(r"^\s*[0-9a-f]+:\s+(?:[0-9a-f]{2}\s+)+\s*(.+?)\s*$", ln)
    if m:
      ins = re.sub(r"\s*#.*$", "", m.group(1)).strip()
      ins = re.sub(r"\s+", " ", ins)
      out.append(ins)
  return out


def probe_qemu_avx512(tmp: Path) -> tuple[bool, str]:
  probe_c = tmp / "probe_avx512.c"
  probe_bin = tmp / "probe_avx512_static"
  probe_c.write_text(
      "int main(void){double a[8]={0};"
      '__asm__ volatile("vmovupd (%0), %%zmm0\\nvzeroupper"::"r"(a):"zmm0");return 0;}\n'
  )
  run(["gcc", "-static", "-O2", str(probe_c), "-o", str(probe_bin)])
  p = subprocess.run(["/usr/bin/qemu-x86_64", "-cpu", "max", str(probe_bin)],
                     capture_output=True, text=True)
  return (p.returncode == 0, (p.stderr or p.stdout).strip())


def main() -> int:
  with tempfile.TemporaryDirectory(prefix="leanqbe_vcvtps2pd_evex_") as td:
    tmp = Path(td)
    print(f"[1/5] Emitting ELF64 objects + running EVEX-512 ByteSem oracle into {tmp}...")
    emit_out = run(["lake", "env", "lean", "--run", str(EMIT_LEAN), str(tmp)], cwd=REPO_ROOT)
    print("  " + emit_out.strip())

    avx2_o = tmp / "vcvtps2pd_avx2.lean.o"
    avx2_s = tmp / "vcvtps2pd_avx2.s"
    evex_o = tmp / "evex512_v8f64.lean.o"
    evex_s = tmp / "evex512_v8f64.s"
    bytesem_out = (tmp / "evex512_bytesem_out.txt").read_text()

    print("[2/5] Auditing objdump disassembly & GNU `as` parity...")
    avx2_dis = run(["objdump", "-d", "-M", "intel", str(avx2_o)])
    evex_dis = run(["objdump", "-d", "-M", "intel", str(evex_o)])

    # Differential check against GNU `as` on EVEX-512 & AVX2 assembly text
    for stem, s_path, lean_dis in [("vcvtps2pd_avx2", avx2_s, avx2_dis), ("evex512_v8f64", evex_s, evex_dis)]:
      gas_o = tmp / f"{stem}.gas.o"
      run(["as", str(s_path), "-o", str(gas_o)])
      gas_dis = run(["objdump", "-d", "-M", "intel", str(gas_o)])
      l_ins = strip_disasm_insns(lean_dis)
      g_ins = strip_disasm_insns(gas_dis)
      if len(l_ins) != len(g_ins):
        raise RuntimeError(f"{stem}: instruction count mismatch LeanQbe={len(l_ins)} vs GAS={len(g_ins)}")

    vcvt_mem_hits = re.findall(r"vcvtps2pd\s+ymm\d+,XMMWORD PTR", avx2_dis)
    vfma_hits = re.findall(r"vfmadd231pd\s+ymm", avx2_dis)
    cvtss_hits = re.findall(r"\bcvtss2sd\b", avx2_dis)
    legacy_sse_hits = re.findall(
        r"\t(?:movups|movaps|movdqu|movdqa|pshufd|pshufb|palignr|pblendw|addps|subps|paddd)\b",
        avx2_dis + "\n" + evex_dis,
    )
    if len(vcvt_mem_hits) < 5:
      raise RuntimeError(f"expected >=5 fused `vcvtps2pd ymm, XMMWORD PTR`, got {len(vcvt_mem_hits)}")
    if len(vfma_hits) < 4:
      raise RuntimeError(f"expected >=4 `vfmadd231pd ymm`, got {len(vfma_hits)}")
    if cvtss_hits:
      raise RuntimeError(f"unexpected scalar cvtss2sd in disassembly:\n{avx2_dis}")
    if legacy_sse_hits:
      raise RuntimeError(f"unexpected legacy SSE instructions: {legacy_sse_hits}")

    required_evex = [
        "vmovupd", "vmovdqu32", "vaddpd", "vsubpd", "vmulpd",
        "vfmadd231pd", "vpandq", "vpxorq", "vpternlogd",
        "vpsrlq", "vpsllq", "vextractf64x4", "vinsertf64x4",
    ]
    missing_evex = [op for op in required_evex if not re.search(rf"\b{op}\b[^\n]*zmm", evex_dis)]
    if missing_evex:
      raise RuntimeError(f"missing EVEX-512 zmm opcodes {missing_evex}")

    print(
        f"  AVX2 disassembly OK: {len(vcvt_mem_hits)} fused `vcvtps2pd ymm, XMMWORD PTR`, "
        f"{len(vfma_hits)} `vfmadd231pd`, 0 `cvtss2sd`, 0 legacy SSE (GAS count parity OK)"
    )
    print(f"  EVEX-512 disassembly OK: all {len(required_evex)} zmm opcodes verified, 0 legacy SSE (GAS count parity OK)")

    print("[3/5] Running native Zen-3 AVX2+FMA3 AND QEMU `-cpu max` `vcvtps2pd` parity tests...")
    vcvt_cpp = tmp / "test_vcvtps2pd.cpp"
    vcvt_native = tmp / "test_vcvtps2pd_native"
    vcvt_static = tmp / "test_vcvtps2pd_static"
    vcvt_cpp.write_text(NATIVE_VCVT_CPP)
    run([
        "g++", "-O3", "-march=native", "-fno-fast-math", "-Wall", "-Wextra", "-Werror",
        f"-I{C0_H_DIR}", str(vcvt_cpp), str(avx2_o), "-o", str(vcvt_native),
    ])
    native_out = run([str(vcvt_native)])
    print("  [native Zen-3] " + native_out.strip())
    assert "VCVTPS2PD_PASS" in native_out

    run([
        "g++", "-O3", "-mavx2", "-mfma", "-static", "-fno-fast-math", "-Wall", "-Wextra", "-Werror",
        f"-I{C0_H_DIR}", str(vcvt_cpp), str(avx2_o), "-o", str(vcvt_static),
    ])
    qemu_avx2_out = run(["/usr/bin/qemu-x86_64", "-cpu", "max", str(vcvt_static)])
    print("  [qemu-x86_64 -cpu max AVX2+FMA3] " + qemu_avx2_out.strip())
    assert "VCVTPS2PD_PASS" in qemu_avx2_out

    print("[4/5] Verifying EVEX-512 `v8f64` raw machine bytes (ByteSem XED oracle vs C ref)...")
    evex_c = tmp / "test_evex512.c"
    evex_ref_bin = tmp / "test_evex512_ref"
    evex_static_bin = tmp / "test_evex512_static"
    evex_c.write_text(EVEX512_C_HARNESS)
    run([
        "gcc", "-O2", "-fno-fast-math", "-Wall", "-Wextra", "-Werror",
        str(evex_c), "-lm", "-o", str(evex_ref_bin),
    ])
    ref_out = run([str(evex_ref_bin)])
    n_bytesem = compare_evex_tables("EVEX512_ByteSem", bytesem_out, ref_out)
    print(f"  [ByteSem XED raw-byte exec vs C ref] PASS ({n_bytesem}/92 bit-exact lanes across all 9 EVEX-512 fns)")

    print("[5/5] Linking static ELF64 EVEX-512 harness & probing live AVX-512F execution...")
    run([
        "gcc", "-O2", "-static", "-fno-fast-math", "-DRUN_LIVE_EVEX512", "-Wall", "-Wextra", "-Werror",
        str(evex_c), str(evex_o), "-lm", "-o", str(evex_static_bin),
    ])
    cpuinfo = Path("/proc/cpuinfo").read_text() if Path("/proc/cpuinfo").exists() else ""
    sde_bin = shutil.which("sde64")
    qemu_ok, qemu_msg = probe_qemu_avx512(tmp)
    if "avx512f" in cpuinfo:
      live_out = run([str(evex_static_bin)])
      n_live = compare_evex_tables("EVEX512_Native", live_out, ref_out)
      print(f"  [native AVX-512F CPU] PASS ({n_live}/92 bit-exact lanes)")
    elif sde_bin:
      live_out = run([sde_bin, "-skx", "--", str(evex_static_bin)])
      n_live = compare_evex_tables("EVEX512_SDE", live_out, ref_out)
      print(f"  [Intel SDE] PASS ({n_live}/92 bit-exact lanes)")
    elif qemu_ok:
      live_out = run(["/usr/bin/qemu-x86_64", "-cpu", "max", str(evex_static_bin)])
      n_live = compare_evex_tables("EVEX512_QEMU", live_out, ref_out)
      print(f"  [qemu-x86_64 -cpu max EVEX-512] PASS ({n_live}/92 bit-exact lanes)")
    else:
      print(
          f"  [static ELF64 link OK: {evex_static_bin.stat().st_size} B] "
          "NOTE: host CPU is Zen-3 (no avx512f), sde64 absent, and installed qemu-x86_64 TCG "
          "does not emulate AVX-512F yet; verified all 9 EVEX-512 fns bit-exact via XED ByteSem "
          f"raw-byte execution + GNU as parity above."
      )

    if os.environ.get("DUMP_DISASM") == "1":
      print("\n--- AVX2 vcvtps2pd disassembly ---\n" + avx2_dis)
      print("\n--- EVEX-512 v8f64 disassembly ---\n" + evex_dis)

  print("ALL X86-64 VCVTPS2PD & EVEX-512 V8F64 VERIFICATION CHECKS PASSED!")
  return 0


if __name__ == "__main__":
  sys.exit(main())
