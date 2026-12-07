/* vibebv_bvp1_cli.c: Native CLI & shared-library runner for LeanQbe BVP1.
 *
 * Links against certified machine-code objects emitted by LeanQbe's verified
 * ELF64 assembler (`AsmV2.ElfLower` + `AsmV2.emitElf64`):
 *   - `bv_solve_bytes` (`Bitblast + Kissat`, `KLinked.kbCert`)
 *   - `bv_solve_bytes_arisca` (`Bitblast + WasmFull ARiSCA`, `ALinked.baCert`
 *     + `GuestEmit`) unless compiled with `-DVIBEBV_NO_ARISCA`.
 *
 * Buffers are mapped between `PROT_NONE` guard pages.
 *
 * Exit codes (CLI mode):
 *   10 = SAT (`s SATISFIABLE`)
 *   20 = UNSAT (`s UNSATISFIABLE`)
 *    0 = UNKNOWN / timeout / budget exhausted (`s UNKNOWN`)
 *    1 = CLI usage, I/O, RLIMIT_STACK, or mmap error
 */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

extern uint64_t bv_solve_bytes(const uint8_t *prog_ptr, uint64_t prog_len,
                               uint8_t *work_ptr, uint64_t work_cap,
                               uint64_t fuel);

#ifndef VIBEBV_NO_ARISCA
extern uint64_t bv_solve_bytes_arisca(uint64_t prog_ptr, uint64_t prog_len,
                                      uint64_t vm_ctx, uint64_t fuel,
                                      uint64_t work_ptr, uint64_t work_cap);
#endif

#define BVP1_MAGIC            0x31505642u
#define BVP1_VERSION          1u
#define BV_HDR_BYTES          128ULL
#define BV_TRIVIAL_SAT_MAGIC  0x4256545249565341ULL
#define BV_DIMACS_BOUND       268435456ULL
#define M6_EXT_BYTES          2304ULL
#define M6_HDR_TOTAL_BYTES    3456ULL
#define M6_HDR_MAGIC          0x4D36484452455831ULL

#define BV_OP_MUL             7u
#define BV_OP_EQ              22u
#define BV_OP_BNOT            26u

#define VIBEBV_MODE_AUTO      0
#define VIBEBV_MODE_KISSAT    1
#define VIBEBV_MODE_ARISCA    2

#define VIBEBV_ENGINE_NONE    0
#define VIBEBV_ENGINE_KISSAT  1
#define VIBEBV_ENGINE_ARISCA  2

#define VIBEBV_RES_UNKNOWN       0
#define VIBEBV_RES_SAT           10
#define VIBEBV_RES_UNSAT         20
#define VIBEBV_RES_WORK_SMALL    30
#define VIBEBV_RES_TIMEOUT       40

#define DEFAULT_FUEL_PER_SEC  15000000ULL
#define MIN_WORK_BYTES        (256ULL * 1024ULL)
#define DEFAULT_MAX_WORK_MB   1024ULL
#define WASM_LOW_RESET_BYTES  0x110000ULL
#define MIN_WASM_MEM_BYTES    0x120000ULL
#define MAX_WASM_MEM_CAP      0xFFFF0000ULL

typedef struct {
  int verdict;          /* 10 = SAT, 20 = UNSAT, 0 = UNKNOWN */
  int engine;           /* 1 = kissat, 2 = arisca, 0 = none */
  int timed_out;        /* 1 if fuel budget exhausted */
  uint64_t work_bytes;  /* final workspace bytes used */
  uint32_t attempts;    /* workspace/tier attempts */
  uint64_t elapsed_ns;  /* solver kernel wall-clock time in ns */
  uint32_t model_bits;  /* number of valid entries written to model_out */
} vibebv_stats_t;

static size_t host_page_size(void) {
  long ps = sysconf(_SC_PAGESIZE);
  return (ps > 0) ? (size_t)ps : 4096u;
}

static uint32_t rd32_le(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
         ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t rd64_le(const uint8_t *p) {
  uint64_t lo = (uint64_t)rd32_le(p);
  uint64_t hi = (uint64_t)rd32_le(p + 4);
  return lo | (hi << 32);
}

static uint8_t *map_guarded_rw(size_t len, int align_lo,
                               uint8_t **base_out, size_t *total_out,
                               size_t *aligned_out) {
  size_t pg = host_page_size();
  size_t n = len ? len : 1u;
  size_t rem = n % pg;
  if (rem != 0 && n > SIZE_MAX - (pg - rem)) {
    errno = ENOMEM;
    return NULL;
  }
  size_t aligned = rem ? (n + (pg - rem)) : n;
  if (aligned > SIZE_MAX - 2u * pg) {
    errno = ENOMEM;
    return NULL;
  }
  size_t total = aligned + 2u * pg;
  void *raw = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (raw == MAP_FAILED) {
    return NULL;
  }
  uint8_t *base = (uint8_t *)raw;
  if (mprotect(base + pg, aligned, PROT_READ | PROT_WRITE) != 0) {
    int err = errno;
    munmap(base, total);
    errno = err;
    return NULL;
  }
  *base_out = base;
  *total_out = total;
  if (aligned_out) {
    *aligned_out = aligned;
  }
  if (align_lo || len == 0) {
    return base + pg;
  }
  return base + pg + aligned - len;
}

static int seal_readonly(uint8_t *base, size_t total) {
  size_t pg = host_page_size();
  return mprotect(base + pg, total - 2u * pg, PROT_READ) == 0;
}

/* Pure C mirror of `BvDecideQbe.FFI.isBvInitOom`. */
static int is_bv_init_oom(const uint8_t *prog, size_t prog_len, size_t avail) {
  if (prog_len < 32u || (prog_len & 3u) != 0u) {
    return 0;
  }
  if (rd32_le(prog + 0) != BVP1_MAGIC || rd32_le(prog + 4) != BVP1_VERSION) {
    return 0;
  }
  uint64_t n_vars = rd32_le(prog + 8);
  uint64_t n_nodes = rd32_le(prog + 12);
  uint64_t n_cwords = rd32_le(prog + 16);
  uint64_t root = rd32_le(prog + 20);
  if (n_nodes == 0u || root >= n_nodes) {
    return 0;
  }
  uint64_t total_words = 8ULL + n_vars * 2ULL + n_cwords + n_nodes * 5ULL;
  if (total_words * 4ULL != (uint64_t)prog_len) {
    return 0;
  }
  uint64_t atom_end = 1ULL;
  for (uint64_t k = 0; k < n_vars; k++) {
    uint64_t vw = rd32_le(prog + (size_t)((8ULL + k * 2ULL + 1ULL) * 4ULL));
    if (vw >= BV_DIMACS_BOUND || atom_end > BV_DIMACS_BOUND - 1ULL - vw) {
      return 0;
    }
    atom_end += vw;
  }
  uint64_t num_atoms = atom_end - 1ULL;
  uint64_t atom_bytes = (n_vars * 4ULL + 7ULL) & ~7ULL;
  uint64_t slice_bytes = (n_nodes * 4ULL + 7ULL) & ~7ULL;
  uint64_t fixed_bytes = BV_HDR_BYTES + atom_bytes + slice_bytes;
  if ((uint64_t)avail <= fixed_bytes || (uint64_t)avail - fixed_bytes < 64ULL) {
    return 1;
  }
  uint64_t rem = (uint64_t)avail - fixed_bytes;
  uint64_t acap = rem >> 5;
  if (acap >= BV_DIMACS_BOUND) {
    acap = BV_DIMACS_BOUND - 1ULL;
  }
  if (num_atoms >= acap) {
    return 1;
  }
  uint64_t aig_bytes = acap * 8ULL;
  uint64_t ht_budget = rem >> 1;
  uint64_t ht_slots = 1ULL;
  while (ht_slots * 8ULL <= ht_budget && ht_slots < 0x40000000ULL) {
    ht_slots *= 2ULL;
  }
  uint64_t ht_bytes = ht_slots * 4ULL;
  return rem < aig_bytes + ht_bytes;
}

/* Estimate initial workspace bytes from BVP1 header/nodes (`BvDecideQbe.Encode`). */
static uint64_t estimate_bvp1_work_bytes(const uint8_t *prog, size_t prog_len,
                                         int *is_miter_out, int *has_mul_out,
                                         int *has_div_out) {
  if (is_miter_out) *is_miter_out = 0;
  if (has_mul_out) *has_mul_out = 0;
  if (has_div_out) *has_div_out = 0;
  if (prog_len < 32u || (prog_len & 3u) != 0u) {
    return MIN_WORK_BYTES;
  }
  if (rd32_le(prog + 0) != BVP1_MAGIC || rd32_le(prog + 4) != BVP1_VERSION) {
    return MIN_WORK_BYTES;
  }
  uint64_t n_vars = rd32_le(prog + 8);
  uint64_t n_nodes = rd32_le(prog + 12);
  uint64_t n_cwords = rd32_le(prog + 16);
  uint64_t root = rd32_le(prog + 20);
  uint64_t total_words = 8ULL + n_vars * 2ULL + n_cwords + n_nodes * 5ULL;
  if (n_nodes == 0u || root >= n_nodes || total_words * 4ULL != (uint64_t)prog_len) {
    return MIN_WORK_BYTES;
  }
  uint64_t atom_bits = 0ULL;
  uint64_t max_w = 0ULL;
  for (uint64_t k = 0; k < n_vars; k++) {
    uint64_t vw = rd32_le(prog + (size_t)((8ULL + k * 2ULL + 1ULL) * 4ULL));
    atom_bits += vw;
    if (vw > max_w) max_w = vw;
  }
  uint64_t nodes_off = 8ULL + n_vars * 2ULL + n_cwords;
  uint64_t est_gates = 0ULL;
  int has_mul = 0;
  int has_div = 0;
  for (uint64_t i = 0; i < n_nodes; i++) {
    const uint8_t *np = prog + (size_t)((nodes_off + i * 5ULL) * 4ULL);
    uint32_t op = rd32_le(np + 0);
    uint32_t w = rd32_le(np + 4);
    if (w > max_w) max_w = w;
    if (op == BV_OP_MUL) {
      has_mul = 1;
      est_gates += 4ULL * (uint64_t)w * (uint64_t)w;
    } else if (op == 8u || op == 9u) {
      has_div = 1;
      est_gates += 4ULL * (uint64_t)w * (uint64_t)w;
    } else if (op == 16u) {
      est_gates += 2ULL * (uint64_t)w * (uint64_t)w;
    } else if (op == 19u || op == 20u || op == 21u) {
      est_gates += 32ULL * (uint64_t)w;
    } else if (op == 6u || op == 22u || op == 23u) {
      est_gates += 6ULL * max_w;
    } else {
      est_gates += 3ULL * (uint64_t)w + 4ULL;
    }
  }
  if (has_mul_out) *has_mul_out = has_mul;
  if (has_div_out) *has_div_out = has_div;

  const uint8_t *rp = prog + (size_t)((nodes_off + root * 5ULL) * 4ULL);
  if (rd32_le(rp + 0) == BV_OP_BNOT) {
    uint32_t eq_idx = rd32_le(rp + 8);
    if ((uint64_t)eq_idx < n_nodes) {
      const uint8_t *ep = prog + (size_t)((nodes_off + (uint64_t)eq_idx * 5ULL) * 4ULL);
      if (rd32_le(ep + 0) == BV_OP_EQ) {
        uint32_t lhs_idx = rd32_le(ep + 8);
        if ((uint64_t)lhs_idx < n_nodes) {
          const uint8_t *lp =
              prog + (size_t)((nodes_off + (uint64_t)lhs_idx * 5ULL) * 4ULL);
          uint32_t ew = rd32_le(lp + 4);
          if (ew >= 1u && ew <= 128u && is_miter_out) {
            *is_miter_out = 1;
          }
        }
      }
    }
  }

  uint64_t est_aig = atom_bits + est_gates + 1ULL;
  uint64_t est_clauses = 3ULL * est_gates + 1ULL;
  uint64_t ht_slots = 1024ULL;
  while (ht_slots < 2ULL * est_aig && ht_slots < 0x40000000ULL) {
    ht_slots <<= 1;
  }
  uint64_t fixed_b = 208ULL + 4ULL * n_vars + 4ULL * n_nodes;
  uint64_t cap_a = 32ULL * est_aig;
  uint64_t cap_h = 16ULL * ht_slots;
  uint64_t rem_b = (cap_a > cap_h ? cap_a : cap_h) +
                   4ULL * (atom_bits + est_gates + 8ULL * max_w) +
                   32ULL * est_clauses;
  uint64_t extra_v = est_aig / 2ULL + 16ULL;
  if (extra_v > 4096ULL) extra_v = 4096ULL;
  uint64_t k_fixed = 4096ULL + 384ULL * (est_aig + extra_v);
  uint64_t k_clauses = 192ULL * est_clauses;
  uint64_t raw = fixed_b + rem_b + k_fixed + k_clauses;
  uint64_t p2 = MIN_WORK_BYTES;
  while (p2 < raw && p2 < (512ULL << 20)) {
    p2 <<= 1;
  }
  return p2;
}

/* Decode `bv_solve_bytes` result (`BvDecideQbe.FFI.decodeBvWorkResult`). */
static int decode_bv_work_result(const uint8_t *prog, size_t prog_len,
                                 const uint8_t *work_ptr, size_t work_cap,
                                 uint64_t rc, uint8_t *model_out,
                                 size_t model_cap, uint32_t *model_bits_out) {
  if (model_bits_out) *model_bits_out = 0u;
  if (work_cap < M6_HDR_TOTAL_BYTES) {
    return VIBEBV_RES_WORK_SMALL;
  }
  if (rc == 20ULL) {
    return VIBEBV_RES_UNSAT;
  }
  uint64_t ext0 = rd64_le(work_ptr);
  uintptr_t work_addr = (uintptr_t)work_ptr;
  if (rc == 10ULL) {
    if (ext0 == BV_TRIVIAL_SAT_MAGIC) {
      return VIBEBV_RES_SAT;
    }
    if (ext0 != M6_HDR_MAGIC) {
      return VIBEBV_RES_UNKNOWN;
    }
    const uint8_t *hdr = work_ptr + M6_EXT_BYTES;
    uint64_t mv = rd64_le(hdr + 0);
    uint64_t vals_ptr = rd64_le(hdr + 64);
    uint64_t ws_lo = (uint64_t)work_addr + M6_HDR_TOTAL_BYTES;
    uint64_t ws_hi = (uint64_t)work_addr + (uint64_t)work_cap;
    if (vals_ptr < ws_lo || vals_ptr > ws_hi || mv > (ws_hi - vals_ptr) / 2ULL) {
      return VIBEBV_RES_UNKNOWN;
    }
    const uint8_t *vals = (const uint8_t *)(uintptr_t)vals_ptr;
    size_t copy_n = (mv < (uint64_t)model_cap) ? (size_t)mv : model_cap;
    if (model_out && copy_n > 0u) {
      for (size_t i = 0; i < copy_n; i++) {
        uint8_t b = vals[2u * i];
        model_out[i] = (b > 0u && b < 128u) ? 1u : 0u;
      }
    }
    if (model_bits_out) {
      *model_bits_out = (mv > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : (uint32_t)mv;
    }
    return VIBEBV_RES_SAT;
  }
  if (rc == 0ULL) {
    if (ext0 == M6_HDR_MAGIC) {
      const uint8_t *hdr = work_ptr + M6_EXT_BYTES;
      uint64_t p_oom = rd64_le(hdr + 95u * 8u);
      uint64_t p_fuel = rd64_le(hdr + 21u * 8u);
      uint64_t p_end = rd64_le(hdr + 2u * 8u);
      uint64_t p_arena_cap = rd64_le(hdr + 4u * 8u);
      uint64_t p_wcap = rd64_le(hdr + 5u * 8u);
      uint64_t p_arena_len = rd64_le(hdr + 6u * 8u);
      uint64_t p_wlen = rd64_le(hdr + 7u * 8u);
      uint64_t p_tmp_len = rd64_le(hdr + 24u * 8u);
      if (p_oom != 0ULL) {
        return VIBEBV_RES_WORK_SMALL;
      }
      if (p_fuel == 0ULL) {
        return VIBEBV_RES_TIMEOUT;
      }
      if (p_end != (uint64_t)work_addr + (uint64_t)work_cap ||
          p_arena_len >= p_arena_cap ||
          p_tmp_len > p_arena_cap - p_arena_len ||
          (p_arena_cap - p_arena_len) - p_tmp_len <= 16ULL ||
          p_wlen >= p_wcap ||
          p_wcap - p_wlen <= p_wlen + 32ULL) {
        return VIBEBV_RES_WORK_SMALL;
      }
      return VIBEBV_RES_UNKNOWN;
    } else {
      uint32_t hdr32_30 = rd32_le(work_ptr + 30u * 4u);
      uint32_t hdr32_31 = rd32_le(work_ptr + 31u * 4u);
      uint64_t ext1 = rd64_le(work_ptr + 8u);
      uint64_t ext8 = rd64_le(work_ptr + 64u);
      if (hdr32_31 != 0u || hdr32_30 != 0u ||
          (ext1 != 0ULL && ext8 != 0ULL) ||
          (ext1 == 0ULL && is_bv_init_oom(prog, prog_len, work_cap))) {
        return VIBEBV_RES_WORK_SMALL;
      }
      return VIBEBV_RES_UNKNOWN;
    }
  }
  return VIBEBV_RES_UNKNOWN;
}

static uint64_t diff_ns(struct timespec t0, struct timespec t1) {
  uint64_t s = (uint64_t)(t1.tv_sec - t0.tv_sec);
  int64_t ns = (int64_t)t1.tv_nsec - (int64_t)t0.tv_nsec;
  return (uint64_t)((int64_t)(s * 1000000000ULL) + ns);
}

#ifndef VIBEBV_NO_ARISCA
typedef struct {
  uint64_t mem_init;
  uint64_t mem_cap;
  uint64_t work_bytes;
  uint64_t fuel;
} arisca_tier_t;

static int try_solve_arisca(const uint8_t *prog, size_t prog_len,
                            uint64_t max_work_bytes, int max_tiers,
                            vibebv_stats_t *st) {
  static const arisca_tier_t k_tiers[3] = {
    { 32ULL << 20,  64ULL << 20,   16ULL << 20,  2000000000ULL },
    { 256ULL << 20, 512ULL << 20,  512ULL << 20, 4000000000ULL },
    { 512ULL << 20, 1024ULL << 20, 1024ULL << 20, 16000000000ULL }
  };
  uint64_t cap = max_work_bytes < MAX_WASM_MEM_CAP ? max_work_bytes : MAX_WASM_MEM_CAP;
  int n_tiers = (max_tiers > 0 && max_tiers < 3) ? max_tiers : 3;
  uint64_t prev_cap = 0ULL, prev_work = 0ULL;

  for (int i = 0; i < n_tiers; i++) {
    uint64_t eff_cap = k_tiers[i].mem_cap < cap ? k_tiers[i].mem_cap : cap;
    uint64_t eff_work = k_tiers[i].work_bytes < max_work_bytes
                            ? k_tiers[i].work_bytes : max_work_bytes;
    uint64_t eff_init = (k_tiers[i].mem_init < eff_cap ? k_tiers[i].mem_init : eff_cap)
                        & ~65535ULL;
    if (eff_cap < MIN_WASM_MEM_BYTES || eff_init < MIN_WASM_MEM_BYTES ||
        eff_work < 16384ULL) {
      continue;
    }
    if (eff_cap == prev_cap && eff_work == prev_work) {
      continue;
    }
    prev_cap = eff_cap;
    prev_work = eff_work;

    uint8_t *wmem_base = NULL, *work_base = NULL;
    size_t wmem_tot = 0u, work_tot = 0u, wmem_al = 0u, work_al = 0u;
    uint8_t *wmem = map_guarded_rw((size_t)eff_cap, 1, &wmem_base, &wmem_tot, &wmem_al);
    if (!wmem) {
      return 0;
    }
    uint8_t *work = map_guarded_rw((size_t)eff_work, 1, &work_base, &work_tot, &work_al);
    if (!work) {
      munmap(wmem_base, wmem_tot);
      return 0;
    }
    memset(wmem, 0, (size_t)WASM_LOW_RESET_BYTES);
    uint64_t vm_ctx[3];
    vm_ctx[0] = (uint64_t)(uintptr_t)wmem;
    vm_ctx[1] = eff_init;
    vm_ctx[2] = eff_cap;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t rc = bv_solve_bytes_arisca((uint64_t)(uintptr_t)prog,
                                        (uint64_t)prog_len,
                                        (uint64_t)(uintptr_t)vm_ctx,
                                        k_tiers[i].fuel,
                                        (uint64_t)(uintptr_t)work,
                                        (uint64_t)work_al);
    clock_gettime(CLOCK_MONOTONIC, &t1);

    st->elapsed_ns += diff_ns(t0, t1);
    st->attempts += 1u;
    st->work_bytes = (uint64_t)work_al;

    munmap(work_base, work_tot);
    munmap(wmem_base, wmem_tot);

    if (rc == 20ULL) {
      st->verdict = VIBEBV_RES_UNSAT;
      st->engine = VIBEBV_ENGINE_ARISCA;
      return 1;
    }
  }
  return 0;
}
#endif

/* Exported C API for ctypes & CLI: solves a BVP1 byte buffer in guarded memory. */
int vibebv_solve_bvp1(const uint8_t *prog_in, size_t prog_len,
                      int mode, uint64_t init_work_bytes,
                      uint64_t max_work_bytes, uint64_t fuel,
                      uint8_t *model_out, size_t model_cap,
                      vibebv_stats_t *stats_out) {
  vibebv_stats_t st;
  memset(&st, 0, sizeof(st));
  if (!prog_in || prog_len < 32u || (prog_len & 3u) != 0u) {
    if (stats_out) *stats_out = st;
    return VIBEBV_RES_UNKNOWN;
  }

  uint8_t *pbase = NULL;
  size_t ptot = 0u;
  uint8_t *prog = map_guarded_rw(prog_len, 0, &pbase, &ptot, NULL);
  if (!prog) {
    if (stats_out) *stats_out = st;
    return -1;
  }
  memcpy(prog, prog_in, prog_len);
  if (!seal_readonly(pbase, ptot)) {
    munmap(pbase, ptot);
    if (stats_out) *stats_out = st;
    return -1;
  }

  int is_miter = 0, has_mul = 0, has_div = 0;
  uint64_t est_work =
      estimate_bvp1_work_bytes(prog, prog_len, &is_miter, &has_mul, &has_div);
  if (max_work_bytes < MIN_WORK_BYTES) {
    max_work_bytes = DEFAULT_MAX_WORK_MB << 20;
  }
  uint64_t cur_work = (init_work_bytes >= MIN_WORK_BYTES) ? init_work_bytes : est_work;
  if (cur_work > max_work_bytes) {
    cur_work = max_work_bytes;
  }

#ifndef VIBEBV_NO_ARISCA
  if (mode == VIBEBV_MODE_ARISCA) {
    (void)try_solve_arisca(prog, prog_len, max_work_bytes, 3, &st);
    munmap(pbase, ptot);
    if (stats_out) *stats_out = st;
    return st.verdict;
  }
  if (mode == VIBEBV_MODE_AUTO && is_miter && has_mul && !has_div) {
    if (try_solve_arisca(prog, prog_len, max_work_bytes, 2, &st)) {
      munmap(pbase, ptot);
      if (stats_out) *stats_out = st;
      return st.verdict;
    }
  }
#else
  if (mode == VIBEBV_MODE_ARISCA) {
    munmap(pbase, ptot);
    if (stats_out) *stats_out = st;
    return VIBEBV_RES_UNKNOWN;
  }
#endif

  if (fuel == 0ULL) {
    st.timed_out = 1;
    munmap(pbase, ptot);
    if (stats_out) *stats_out = st;
    return VIBEBV_RES_UNKNOWN;
  }

  for (;;) {
    uint8_t *wbase = NULL;
    size_t wtot = 0u, wal = 0u;
    uint8_t *work = map_guarded_rw((size_t)cur_work, 1, &wbase, &wtot, &wal);
    if (!work) {
      munmap(pbase, ptot);
      if (stats_out) *stats_out = st;
      return -1;
    }
    size_t zero_n = wal < (size_t)M6_HDR_TOTAL_BYTES ? wal : (size_t)M6_HDR_TOTAL_BYTES;
    memset(work, 0, zero_n);

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t rc = bv_solve_bytes(prog, (uint64_t)prog_len, work, (uint64_t)wal, fuel);
    clock_gettime(CLOCK_MONOTONIC, &t1);

    st.elapsed_ns += diff_ns(t0, t1);
    st.attempts += 1u;
    st.work_bytes = (uint64_t)wal;

    uint32_t mbits = 0u;
    int dec = decode_bv_work_result(prog, prog_len, work, wal, rc,
                                    model_out, model_cap, &mbits);
    munmap(wbase, wtot);

    if (dec == VIBEBV_RES_UNSAT) {
      st.verdict = VIBEBV_RES_UNSAT;
      st.engine = VIBEBV_ENGINE_KISSAT;
      break;
    }
    if (dec == VIBEBV_RES_SAT) {
      st.verdict = VIBEBV_RES_SAT;
      st.engine = VIBEBV_ENGINE_KISSAT;
      st.model_bits = mbits;
      break;
    }
    if (dec == VIBEBV_RES_TIMEOUT) {
      st.verdict = VIBEBV_RES_UNKNOWN;
      st.timed_out = 1;
      break;
    }
    if (dec == VIBEBV_RES_WORK_SMALL && cur_work < max_work_bytes) {
      if (cur_work > (max_work_bytes >> 1)) {
        cur_work = max_work_bytes;
      } else {
        cur_work <<= 1;
      }
      continue;
    }
    st.verdict = VIBEBV_RES_UNKNOWN;
    break;
  }

  munmap(pbase, ptot);
  if (stats_out) *stats_out = st;
  return st.verdict;
}

int vibebv_has_arisca(void) {
#ifdef VIBEBV_NO_ARISCA
  return 0;
#else
  return 1;
#endif
}

#ifndef VIBEBV_SHARED_LIB
static int parse_u64(const char *s, uint64_t *out) {
  char *end = NULL;
  if (!s || !*s || *s == '-') return 0;
  errno = 0;
  unsigned long long v = strtoull(s, &end, 10);
  if (errno || end == s || *end) return 0;
  *out = (uint64_t)v;
  return 1;
}

static int read_all(FILE *f, uint8_t **buf_out, size_t *len_out) {
  size_t cap = 65536u, n = 0u;
  uint8_t *buf = (uint8_t *)malloc(cap);
  if (!buf) return 0;
  for (;;) {
    size_t got = fread(buf + n, 1u, cap - n, f);
    n += got;
    if (got == 0u) break;
    if (n == cap) {
      if (cap > SIZE_MAX / 2u) { free(buf); return 0; }
      cap *= 2u;
      uint8_t *nb = (uint8_t *)realloc(buf, cap);
      if (!nb) { free(buf); return 0; }
      buf = nb;
    }
  }
  if (ferror(f)) { free(buf); return 0; }
  *buf_out = buf;
  *len_out = n;
  return 1;
}

static int check_stack_headroom(uint64_t min_bytes) {
  struct rlimit rl;
  if (getrlimit(RLIMIT_STACK, &rl) != 0) return -1;
  if (rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur < min_bytes) {
    fprintf(stderr, "vibebv_bvp1_cli: insufficient RLIMIT_STACK (< %llu B)\n",
            (unsigned long long)min_bytes);
    return -1;
  }
  return 0;
}

static int usage(const char *msg) {
  if (msg) fprintf(stderr, "vibebv_bvp1_cli: %s\n", msg);
  fprintf(stderr,
          "usage: vibebv_bvp1_cli <problem.bvp1 | -> [--mode auto|kissat|arisca]\n"
          "                       [--work-mb N] [--max-work-mb N]\n"
          "                       [--timeout SEC] [--fuel N]\n"
          "                       [--dump-model] [-q|--quiet]\n");
  return 1;
}

int main(int argc, char **argv) {
  const char *prob_path = NULL;
  int mode = VIBEBV_MODE_AUTO;
  uint64_t work_mb = 0ULL;
  uint64_t max_work_mb = DEFAULT_MAX_WORK_MB;
  uint64_t timeout_sec = 10ULL;
  uint64_t fuel_override = 0ULL;
  int has_fuel = 0;
  int dump_model = 0;
  int quiet = 0;

  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) {
      usage(NULL);
      return 0;
    } else if (!strcmp(argv[i], "-q") || !strcmp(argv[i], "--quiet")) {
      quiet = 1;
    } else if (!strcmp(argv[i], "--dump-model")) {
      dump_model = 1;
    } else if (!strcmp(argv[i], "--mode")) {
      if (++i >= argc) return usage("--mode requires auto|kissat|arisca");
      if (!strcmp(argv[i], "auto")) mode = VIBEBV_MODE_AUTO;
      else if (!strcmp(argv[i], "kissat")) mode = VIBEBV_MODE_KISSAT;
      else if (!strcmp(argv[i], "arisca")) mode = VIBEBV_MODE_ARISCA;
      else return usage("unknown --mode (expected auto|kissat|arisca)");
    } else if (!strcmp(argv[i], "--work-mb")) {
      if (++i >= argc || !parse_u64(argv[i], &work_mb) || work_mb == 0ULL) {
        return usage("--work-mb expects a positive integer");
      }
    } else if (!strcmp(argv[i], "--max-work-mb")) {
      if (++i >= argc || !parse_u64(argv[i], &max_work_mb) || max_work_mb == 0ULL) {
        return usage("--max-work-mb expects a positive integer");
      }
    } else if (!strcmp(argv[i], "--timeout")) {
      if (++i >= argc || !parse_u64(argv[i], &timeout_sec)) {
        return usage("--timeout expects a non-negative integer");
      }
    } else if (!strcmp(argv[i], "--fuel")) {
      if (++i >= argc || !parse_u64(argv[i], &fuel_override)) {
        return usage("--fuel expects a non-negative integer");
      }
      has_fuel = 1;
    } else if (argv[i][0] == '-' && argv[i][1] != '\0') {
      return usage("unknown option");
    } else if (!prob_path) {
      prob_path = argv[i];
    } else {
      return usage("unexpected extra positional argument");
    }
  }
  if (!prob_path) return usage("missing <problem.bvp1>");
  if (check_stack_headroom(65536ULL) != 0) return 1;

  FILE *f = (!strcmp(prob_path, "-")) ? stdin : fopen(prob_path, "rb");
  if (!f) {
    fprintf(stderr, "vibebv_bvp1_cli: cannot open %s: %s\n",
            prob_path, strerror(errno));
    return 1;
  }
  uint8_t *raw_prog = NULL;
  size_t prog_len = 0u;
  int ok = read_all(f, &raw_prog, &prog_len);
  if (f != stdin) fclose(f);
  if (!ok) {
    fprintf(stderr, "vibebv_bvp1_cli: failed reading %s\n", prob_path);
    return 1;
  }

  size_t atom_cap = 1024u;
  if (prog_len >= 32u && (prog_len & 3u) == 0u &&
      rd32_le(raw_prog) == BVP1_MAGIC && rd32_le(raw_prog + 4) == BVP1_VERSION) {
    uint64_t nv = rd32_le(raw_prog + 8);
    if (8ULL + nv * 2ULL <= prog_len / 4ULL) {
      uint64_t bits = 2u;
      for (uint64_t k = 0; k < nv; k++) {
        bits += rd32_le(raw_prog + (size_t)((8ULL + k * 2ULL + 1ULL) * 4ULL));
      }
      if (bits < (64ULL << 20)) atom_cap = (size_t)bits + 16u;
    }
  }
  uint8_t *model_buf = dump_model ? (uint8_t *)calloc(atom_cap, 1u) : NULL;

  uint64_t fuel = has_fuel ? fuel_override : timeout_sec * DEFAULT_FUEL_PER_SEC;
  uint64_t init_work = work_mb ? (work_mb << 20) : 0ULL;
  uint64_t max_work = max_work_mb << 20;
  vibebv_stats_t st;
  int rc = vibebv_solve_bvp1(raw_prog, prog_len, mode, init_work, max_work,
                             fuel, model_buf, model_buf ? atom_cap : 0u, &st);
  free(raw_prog);
  if (rc < 0) {
    free(model_buf);
    fprintf(stderr, "vibebv_bvp1_cli: mmap failed\n");
    return 1;
  }

  if (rc == VIBEBV_RES_SAT) {
    puts("s SATISFIABLE");
    if (dump_model && model_buf) {
      printf("v");
      size_t lim = st.model_bits < atom_cap ? st.model_bits : atom_cap;
      for (size_t i = 1; i < lim; i++) {
        printf(" %s%zu", model_buf[i] ? "" : "-", i);
      }
      printf(" 0\n");
    }
  } else if (rc == VIBEBV_RES_UNSAT) {
    puts("s UNSATISFIABLE");
  } else {
    puts("s UNKNOWN");
  }

  if (!quiet) {
    const char *eng = (st.engine == VIBEBV_ENGINE_ARISCA) ? "arisca"
                    : (st.engine == VIBEBV_ENGINE_KISSAT) ? "kissat" : "none";
    fprintf(stderr,
            "c vibebv_bvp1_cli: engine=%s time_ms=%.3f work_kib=%llu attempts=%u\n",
            eng, (double)st.elapsed_ns / 1e6,
            (unsigned long long)(st.work_bytes >> 10), st.attempts);
  }
  free(model_buf);
  return rc;
}
#endif
