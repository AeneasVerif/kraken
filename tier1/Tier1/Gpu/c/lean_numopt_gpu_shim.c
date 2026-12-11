/*
 * lean_numopt_gpu_shim.c - Lean 4 FFI C shim for Tier1.Gpu.NumOptGpu.
 *
 * Exposes:
 *   - lean_numopt_gpu_probe_available : IO Bool
 *   - lean_numopt_gpu_solve_stage1    : IO (Option (ByteArray × ByteArray))
 *
 * Zero-TCB: untrusted Stage-1 proposal only; caller always verifies via CPU
 * Stage-2 (`bwenVerifiedSolverProc`).
 */

#include <lean/lean.h>
#include "numopt_gpu_abi.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static uint64_t shim_rd_u64_le(const uint8_t *p, size_t off) {
  uint64_t v = 0;
  memcpy(&v, p + off, sizeof(v));
  return v;
}

static double shim_bits_to_f64(uint64_t bits) {
  double d = 0.0;
  memcpy(&d, &bits, sizeof(d));
  return d;
}

LEAN_EXPORT lean_obj_res lean_numopt_gpu_probe_available(lean_obj_arg world) {
  (void)world;
  NumOptGpuCaps caps;
  int ok = numopt_gpu_probe_caps(&caps);
  return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
}

LEAN_EXPORT lean_obj_res lean_numopt_gpu_solve_stage1(
    b_lean_obj_arg prob_buf,
    uint64_t tol_bits,
    uint64_t max_outer_epochs,
    uint32_t ws_topk,
    uint32_t flags,
    lean_obj_arg world) {
  (void)world;

  size_t plen = lean_sarray_size(prob_buf);
  const uint8_t *pptr = lean_sarray_cptr(prob_buf);

  if (plen < 64u || pptr == NULL) {
    return lean_io_result_mk_ok(lean_box(0)); /* Option.none */
  }

  uint64_t magic = shim_rd_u64_le(pptr, 0u);
  uint64_t version = shim_rd_u64_le(pptr, 8u);
  uint64_t n = shim_rd_u64_le(pptr, 16u);
  uint64_t p = shim_rd_u64_le(pptr, 24u);
  if (magic != 0x314E5742ULL || version != 1ULL || n == 0ULL || p == 0ULL ||
      n > 1048576ULL || p > 1048576ULL) {
    return lean_io_result_mk_ok(lean_box(0));
  }

  size_t beta_bytes = (size_t)p * sizeof(double);
  size_t theta_bytes = (size_t)n * sizeof(double);

  double *beta = (double *)calloc((size_t)p, sizeof(double));
  double *theta = (double *)calloc((size_t)n, sizeof(double));
  if (beta == NULL || theta == NULL) {
    free(beta);
    free(theta);
    return lean_io_result_mk_ok(lean_box(0));
  }

  NumOptGpuCfg cfg;
  memset(&cfg, 0, sizeof(cfg));
  cfg.tol = shim_bits_to_f64(tol_bits);
  cfg.max_outer_epochs = max_outer_epochs;
  cfg.ws_topk = ws_topk;
  cfg.batch_k = 1u;
  cfg.flags = flags;

  int ok = numopt_gpu_solve_stage1_bwn1(pptr, plen, &cfg, beta, (size_t)p, theta, (size_t)n);
  if (!ok) {
    free(beta);
    free(theta);
    return lean_io_result_mk_ok(lean_box(0)); /* Option.none */
  }

  lean_object *beta_ba = lean_alloc_sarray(1, beta_bytes, beta_bytes);
  lean_object *theta_ba = lean_alloc_sarray(1, theta_bytes, theta_bytes);
  memcpy(lean_sarray_cptr(beta_ba), beta, beta_bytes);
  memcpy(lean_sarray_cptr(theta_ba), theta, theta_bytes);
  free(beta);
  free(theta);

  /* Prod.mk beta_ba theta_ba */
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, beta_ba);
  lean_ctor_set(pair, 1, theta_ba);

  /* Option.some pair */
  lean_object *some_res = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some_res, 0, pair);

  return lean_io_result_mk_ok(some_res);
}
