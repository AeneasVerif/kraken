#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "../../test/guarded_buf.h"

/* Standalone C-ABI ASan/UBSan + 4-mmap determinism + guard-page harness
 * directly exercising verified-assembler `bv_solve_bytes` in `kissat_solver.o`
 * (zero C FFI shim files; Lean-side decoding is tested in `FfiTest.lean`). */

#define LEANQBE_BV_TRIVIAL_SAT_MAGIC 0x4256545249565341ULL
#define LEANQBE_M6_EXT_BYTES 2304u
#define LEANQBE_M6_HDR_TOTAL_BYTES 3456u
#define LEANQBE_M6_HDR_MAGIC 0x4D36484452455831ULL

extern uint64_t bv_solve_bytes(const uint8_t *prog_ptr, uint64_t prog_len,
                               uint8_t *work_ptr, uint64_t work_cap,
                               uint64_t fuel);

typedef struct {
  void *base;
  size_t total;
  uint8_t *ptr;
  size_t len;
} guarded_region_t;

static guarded_region_t alloc_guarded_region_at(uintptr_t hint_addr,
                                                const uint8_t *init,
                                                size_t len,
                                                int writable,
                                                uint8_t fill) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t alloc_len = (len > 0) ? len : 64u;
  size_t data_pages = (alloc_len + 64u + pg - 1) / pg;
  size_t total = (data_pages + 2) * pg;

  void *hint = hint_addr ? (void *)hint_addr : NULL;
  uint8_t *base = (uint8_t *)mmap(hint, total, PROT_NONE,
                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  assert(base != MAP_FAILED);

  uint8_t *mid = base + pg;
  int r = mprotect(mid, data_pages * pg, PROT_READ | PROT_WRITE);
  assert(r == 0);

  /* Place buffer so [ptr, ptr + len) is 64-byte aligned and sits near trailing guard page. */
  uintptr_t end_addr = (uintptr_t)(mid + data_pages * pg);
  uintptr_t ptr_addr = (end_addr - alloc_len) & ~(uintptr_t)63u;
  assert(ptr_addr >= (uintptr_t)mid);
  uint8_t *ptr = (uint8_t *)ptr_addr;
  if (init && len > 0) {
    memcpy(ptr, init, len);
  } else if (len > 0) {
    memset(ptr, fill, len);
  }

  if (!writable) {
    r = mprotect(mid, data_pages * pg, PROT_READ);
    assert(r == 0);
  }

  guarded_region_t gr = { base, total, ptr, len };
  return gr;
}

static void free_guarded_region(guarded_region_t gr) {
  int rc = munmap(gr.base, gr.total);
  assert(rc == 0);
}

typedef struct {
  uint64_t rc;
  size_t model_len;
  uint8_t *model;
} raw_res_t;

static raw_res_t run_bv_raw(const uint8_t *prog, size_t prog_len,
                            uint8_t *work, size_t work_cap,
                            uint64_t fuel) {
  if (work_cap >= LEANQBE_M6_HDR_TOTAL_BYTES) {
    memset(work, 0, LEANQBE_M6_HDR_TOTAL_BYTES);
  } else if (work_cap > 0) {
    memset(work, 0, work_cap);
  }
  uint64_t rc = bv_solve_bytes(prog, (uint64_t)prog_len, work, (uint64_t)work_cap, fuel);
  raw_res_t out = { rc, 0, NULL };
  if (rc == 10ULL && work_cap >= LEANQBE_M6_HDR_TOTAL_BYTES) {
    const uint64_t *ext = (const uint64_t *)work;
    if (ext[0] == LEANQBE_BV_TRIVIAL_SAT_MAGIC) {
      return out;
    }
    assert(ext[0] == LEANQBE_M6_HDR_MAGIC);
    const uint64_t *hdr = (const uint64_t *)(work + LEANQBE_M6_EXT_BYTES);
    uint64_t mv = hdr[0];
    uintptr_t vals_ptr = (uintptr_t)hdr[8];
    uintptr_t ws_lo = (uintptr_t)work + (uintptr_t)LEANQBE_M6_HDR_TOTAL_BYTES;
    uintptr_t ws_hi = (uintptr_t)work + (uintptr_t)work_cap;
    assert(vals_ptr >= ws_lo && vals_ptr <= ws_hi);
    assert(mv <= (uint64_t)(ws_hi - vals_ptr) / 2ULL);
    out.model_len = (size_t)mv;
    if (out.model_len > 0) {
      out.model = (uint8_t *)malloc(out.model_len);
      assert(out.model != NULL);
      const int8_t *vals = (const int8_t *)vals_ptr;
      for (size_t i = 0; i < out.model_len; i++) {
        out.model[i] = (vals[2 * i] > 0) ? 1u : 0u;
      }
    }
  }
  return out;
}

static size_t pack_words_le(uint8_t *dst, const uint32_t *ws, size_t nw) {
  for (size_t i = 0; i < nw; i++) {
    uint32_t w = ws[i];
    dst[4 * i + 0] = (uint8_t)(w & 0xFFu);
    dst[4 * i + 1] = (uint8_t)((w >> 8) & 0xFFu);
    dst[4 * i + 2] = (uint8_t)((w >> 16) & 0xFFu);
    dst[4 * i + 3] = (uint8_t)((w >> 24) & 0xFFu);
  }
  return nw * 4u;
}

static void verify_4_mmap_determinism(const char *name,
                                      const uint8_t *prog_bytes,
                                      size_t prog_len,
                                      size_t wsize,
                                      uint64_t fuel,
                                      uint64_t expected_rc,
                                      int check_min_mv,
                                      size_t expected_mv) {
  static const uintptr_t kBases[4] = {
    0x510000000000ULL,
    0x560000000000ULL,
    0x610000000000ULL,
    0x660000000000ULL,
  };
  uintptr_t seen_bases[4] = {0};
  raw_res_t ref = {0, 0, NULL};
  int have_ref = 0;

  for (int b = 0; b < 4; b++) {
    for (int run = 0; run < 2; run++) {
      guarded_region_t g_prog = alloc_guarded_region_at(
          kBases[b] + 0x100000ULL, prog_bytes, prog_len, 0, 0);
      guarded_region_t g_work = alloc_guarded_region_at(
          kBases[b] + 0x400000ULL, NULL, wsize, 1, 0xA5u);

      if (run == 0) {
        seen_bases[b] = (uintptr_t)g_work.base;
        for (int prev = 0; prev < b; prev++) {
          assert(seen_bases[b] != seen_bases[prev]);
        }
      }

      raw_res_t cur = run_bv_raw(g_prog.ptr, g_prog.len, g_work.ptr, g_work.len, fuel);
      assert(cur.rc == expected_rc);
      if (expected_rc == 10ULL && check_min_mv) {
        assert(cur.model_len >= expected_mv);
      } else if (expected_rc == 10ULL) {
        assert(cur.model_len == expected_mv);
      }

      if (!have_ref) {
        ref = cur;
        have_ref = 1;
      } else {
        assert(cur.rc == ref.rc);
        assert(cur.model_len == ref.model_len);
        if (cur.model_len > 0) {
          assert(memcmp(cur.model, ref.model, cur.model_len) == 0);
        }
        free(cur.model);
      }

      free_guarded_region(g_work);
      free_guarded_region(g_prog);
    }
  }

  free(ref.model);
  printf("  [OK] %-22s 4-mmap x 2 runs bit-identical (rc=%llu)\n",
         name, (unsigned long long)expected_rc);
}

static void verify_direct_guarded_buf(const uint8_t *prog_bytes, size_t prog_len,
                                      uint64_t expected_rc) {
  size_t work_len = 262144;
  for (int i = 0; i < 4; i++) {
    guarded_buf_t prog = alloc_guarded(prog_bytes, prog_len, 0);
    guarded_buf_t work = alloc_guarded(NULL, work_len, 1);
    uint64_t rc = bv_solve_bytes(prog.ptr, prog.len, work.ptr, work.len, 100000000ULL);
    assert(rc == expected_rc);
    free_guarded(work);
    free_guarded(prog);
  }
}

int main(void) {
  static const uint32_t w_triv_unsat[] = {
    0x31505642u, 1u, 0u, 1u, 0u, 0u, 0u, 0u,
    25u, 1u, 0u, 0u, 0u
  };
  static const uint32_t w_triv_sat[] = {
    0x31505642u, 1u, 0u, 1u, 0u, 0u, 0u, 0u,
    25u, 1u, 1u, 0u, 0u
  };
  static const uint32_t w_xor_self_unsat[] = {
    0x31505642u, 1u, 1u, 5u, 1u, 4u, 0u, 0u,
    0u, 2u,
    0u,
    0u, 2u, 0u, 0u, 0u,
    5u, 2u, 0u, 0u, 0u,
    1u, 2u, 0u, 0u, 0u,
    22u, 1u, 1u, 2u, 0u,
    26u, 1u, 3u, 0u, 0u
  };
  /* !( ((x & y) | (x & ~y)) == x ) on BitVec 8: requires Kissat CDCL (non-AIG-trivial) */
  static const uint32_t w_dist8_unsat[] = {
    0x31505642u, 1u, 2u, 8u, 0u, 7u, 0u, 0u,
    0u, 8u, 1u, 8u,
    0u, 8u, 0u, 0u, 0u,
    0u, 8u, 1u, 0u, 0u,
    3u, 8u, 0u, 1u, 0u,
    10u, 8u, 1u, 0u, 0u,
    3u, 8u, 0u, 3u, 0u,
    4u, 8u, 2u, 4u, 0u,
    22u, 1u, 5u, 0u, 0u,
    26u, 1u, 6u, 0u, 0u
  };
  static const uint32_t w_sat_add1[] = {
    0x31505642u, 1u, 1u, 5u, 2u, 4u, 0u, 0u,
    0u, 4u,
    1u, 0u,
    0u, 4u, 0u, 0u, 0u,
    1u, 4u, 0u, 0u, 0u,
    6u, 4u, 0u, 1u, 0u,
    1u, 4u, 1u, 0u, 0u,
    22u, 1u, 2u, 3u, 0u
  };
  static const uint32_t w_bad_magic[] = {
    0xDEADBEEFu, 1u, 0u, 1u, 0u, 0u, 0u, 0u,
    25u, 1u, 0u, 0u, 0u
  };
  static const uint32_t w_bad_opcode[] = {
    0x31505642u, 1u, 0u, 1u, 0u, 0u, 0u, 0u,
    999u, 1u, 0u, 0u, 0u
  };

  uint8_t p_triv_unsat[sizeof(w_triv_unsat)];
  uint8_t p_triv_sat[sizeof(w_triv_sat)];
  uint8_t p_xor_self[sizeof(w_xor_self_unsat)];
  uint8_t p_dist8[sizeof(w_dist8_unsat)];
  uint8_t p_sat_add1[sizeof(w_sat_add1)];
  uint8_t p_bad_magic[sizeof(w_bad_magic)];
  uint8_t p_bad_opcode[sizeof(w_bad_opcode)];

  size_t l_triv_unsat = pack_words_le(p_triv_unsat, w_triv_unsat, sizeof(w_triv_unsat) / 4u);
  size_t l_triv_sat = pack_words_le(p_triv_sat, w_triv_sat, sizeof(w_triv_sat) / 4u);
  size_t l_xor_self = pack_words_le(p_xor_self, w_xor_self_unsat, sizeof(w_xor_self_unsat) / 4u);
  size_t l_dist8 = pack_words_le(p_dist8, w_dist8_unsat, sizeof(w_dist8_unsat) / 4u);
  size_t l_sat_add1 = pack_words_le(p_sat_add1, w_sat_add1, sizeof(w_sat_add1) / 4u);
  size_t l_bad_magic = pack_words_le(p_bad_magic, w_bad_magic, sizeof(w_bad_magic) / 4u);
  size_t l_bad_opcode = pack_words_le(p_bad_opcode, w_bad_opcode, sizeof(w_bad_opcode) / 4u);

  printf("== c_det_test: standalone C-ABI ASan/UBSan + 4-mmap determinism + bv_solve_bytes ==\n");

  verify_4_mmap_determinism("bv_triv_unsat", p_triv_unsat, l_triv_unsat,
                            262144, 100000000ULL, 20ULL, 0, 0);
  verify_4_mmap_determinism("bv_triv_sat", p_triv_sat, l_triv_sat,
                            262144, 100000000ULL, 10ULL, 0, 0);
  verify_4_mmap_determinism("bv_xor_self_unsat", p_xor_self, l_xor_self,
                            262144, 100000000ULL, 20ULL, 0, 0);
  verify_4_mmap_determinism("bv_dist8_unsat", p_dist8, l_dist8,
                            262144, 100000000ULL, 20ULL, 0, 0);
  verify_4_mmap_determinism("bv_sat_add1", p_sat_add1, l_sat_add1,
                            262144, 100000000ULL, 10ULL, 1, 5);

  /* Verify decoded SAT model for (x + 1#4 == 0#4) sets bits 1..4 = 1 (x = 15). */
  {
    guarded_region_t g_prog = alloc_guarded_region_at(0, p_sat_add1, l_sat_add1, 0, 0);
    guarded_region_t g_work = alloc_guarded_region_at(0, NULL, 262144, 1, 0xA5u);
    raw_res_t r = run_bv_raw(g_prog.ptr, g_prog.len, g_work.ptr, g_work.len, 100000000ULL);
    assert(r.rc == 10ULL);
    assert(r.model_len >= 5);
    for (int j = 0; j < 4; j++) {
      assert(r.model[1 + j] == 1u);
    }
    free(r.model);
    free_guarded_region(g_work);
    free_guarded_region(g_prog);
    printf("  [OK] %-22s x + 1#4 == 0#4 decoded x = 15#4\n", "bv_sat_add1_val");
  }

  /* Tight OOM, timeout, and invalid BVP1 all return rc = 0 cleanly with zero OOB accesses. */
  verify_4_mmap_determinism("too_small_4096", p_dist8, l_dist8, 4096, 100000000ULL, 0ULL, 0, 0);
  verify_4_mmap_determinism("too_small_8192", p_dist8, l_dist8, 8192, 100000000ULL, 0ULL, 0, 0);
  verify_4_mmap_determinism("timeout_fuel1", p_dist8, l_dist8, 262144, 1ULL, 0ULL, 0, 0);
  verify_4_mmap_determinism("invalid_magic", p_bad_magic, l_bad_magic,
                            262144, 100000000ULL, 0ULL, 0, 0);
  verify_4_mmap_determinism("invalid_opcode", p_bad_opcode, l_bad_opcode,
                            262144, 100000000ULL, 0ULL, 0, 0);

  /* Direct dirty-workspace determinism check across 0x00 / 0xA5 / 0xFF fills. */
  {
    static const uint8_t kFills[3] = { 0x00u, 0xA5u, 0xFFu };
    struct {
      const char *name;
      const uint8_t *prog;
      size_t len;
      uint64_t rc;
    } cases[] = {
      { "bv_triv_unsat", p_triv_unsat, l_triv_unsat, 20ULL },
      { "bv_triv_sat", p_triv_sat, l_triv_sat, 10ULL },
      { "bv_xor_self_unsat", p_xor_self, l_xor_self, 20ULL },
      { "bv_dist8_unsat", p_dist8, l_dist8, 20ULL },
      { "bv_sat_add1", p_sat_add1, l_sat_add1, 10ULL },
    };
    for (size_t c = 0; c < sizeof(cases) / sizeof(cases[0]); c++) {
      raw_res_t base_r = {0, 0, NULL};
      for (int f = 0; f < 3; f++) {
        guarded_region_t g_prog = alloc_guarded_region_at(
            0, cases[c].prog, cases[c].len, 0, 0);
        guarded_region_t g_work = alloc_guarded_region_at(
            0, NULL, 262144, 1, kFills[f]);
        raw_res_t cur = run_bv_raw(g_prog.ptr, g_prog.len, g_work.ptr, g_work.len, 100000000ULL);
        assert(cur.rc == cases[c].rc);
        if (f == 0) {
          base_r = cur;
        } else {
          assert(cur.rc == base_r.rc);
          assert(cur.model_len == base_r.model_len);
          if (cur.model_len > 0) {
            assert(memcmp(cur.model, base_r.model, cur.model_len) == 0);
          }
          free(cur.model);
        }
        free_guarded_region(g_work);
        free_guarded_region(g_prog);
      }
      free(base_r.model);
    }
    printf("  [OK] %-22s 0x00/0xA5/0xFF dirty-buffer determinism bit-identical\n",
           "dirty_fill_det");
  }

  /* Direct test/guarded_buf.h guard-page verification on bv_solve_bytes */
  verify_direct_guarded_buf(p_triv_unsat, l_triv_unsat, 20ULL);
  verify_direct_guarded_buf(p_dist8, l_dist8, 20ULL);
  verify_direct_guarded_buf(p_sat_add1, l_sat_add1, 10ULL);
  printf("  [OK] %-22s test/guarded_buf.h direct bv_solve_bytes calls passed\n", "guarded_buf");

  printf("c_det_test: ALL PASSED\n");
  return 0;
}
