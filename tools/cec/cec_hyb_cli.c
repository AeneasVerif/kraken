/* cec_hyb_cli: command-line front end for the verified LeanQbe hybrid CEC v2 kernel.
 *
 * Links against machine code emitted by LeanQbe.T for `cec_check_bytes_hybrid`
 * (host wrapper + verified ARiSCA checker + Wasm32 guest `arisca_wasm_solve_aig`).
 * Problem and hints buffers are mapped read-only between PROT_NONE guard pages,
 * while `work`, `ar_work`, and `wasm_mem` are mapped read-write between PROT_NONE
 * guard pages.
 *
 * Exit codes:
 *   20 = UNSAT / proved combinational equivalence (`MiterEquiv`)
 *   10 = SAT / counterexample verified (`MiterNonEquiv`)
 *    0 = UNKNOWN (malformed input/hints, arena too small, or solver/ARiSCA budget)
 *    1 = CLI usage, RLIMIT_STACK, I/O, or mmap failure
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

typedef struct {
  uint64_t work_ptr;
  uint64_t work_cap;
  uint64_t ar_work_ptr;
  uint64_t ar_work_cap;
  uint64_t wasm_fuel;
  uint64_t reserved;
} CecHybDesc;

_Static_assert(sizeof(CecHybDesc) == 48, "CecHybDesc must be 48 bytes");

typedef struct {
  uint64_t mem_base;
  uint64_t mem_len;
  uint64_t mem_cap;
} WasmVmCtx;

_Static_assert(sizeof(WasmVmCtx) == 24, "WasmVmCtx must be 24 bytes");

extern uint64_t cec_check_bytes_hybrid(const uint8_t *prob_ptr, uint64_t prob_len,
                                       const uint8_t *hints_ptr, uint64_t hints_len,
                                       const WasmVmCtx *vm_ctx, const CecHybDesc *hd);

static int usage(const char *msg) {
  if (msg) {
    fprintf(stderr, "cec_hyb_cli: %s\n", msg);
  }
  fprintf(stderr,
          "usage: cec_hyb_cli <problem.cec2> [<hints.bin> | -] "
          "[--work-mb N] [--ar-work-mb N] [--wasm-mb N] [--wasm-fuel N] [-q|--quiet]\n");
  return 1;
}

static int parse_u64(const char *s, uint64_t *out) {
  char *end = NULL;
  if (!s || !*s || *s == '-') {
    return 0;
  }
  errno = 0;
  unsigned long long v = strtoull(s, &end, 10);
  if (errno || *end) {
    return 0;
  }
  *out = (uint64_t)v;
  return 1;
}

static uint32_t rd32_le(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
         ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint8_t *map_guarded_rw_mode(size_t len, int align_lo,
                                    uint8_t **base_out, size_t *total_out) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t aligned = ((len ? len : 1) + pg - 1) / pg * pg;
  if (aligned > SIZE_MAX - 2 * pg) {
    return NULL;
  }
  size_t total = aligned + 2 * pg;
  uint8_t *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (base == MAP_FAILED) {
    return NULL;
  }
  if (mprotect(base + pg, aligned, PROT_READ | PROT_WRITE) != 0) {
    munmap(base, total);
    return NULL;
  }
  *base_out = base;
  *total_out = total;
  if (align_lo || len == 0) {
    return base + pg;
  }
  return base + pg + aligned - len;
}

static int seal_readonly(uint8_t *base, size_t total) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  return mprotect(base + pg, total - 2 * pg, PROT_READ) == 0;
}

static int read_stream_all(FILE *f, uint8_t **out_buf, size_t *out_len) {
  size_t cap = 1 << 16;
  size_t n = 0;
  uint8_t *buf = malloc(cap);
  if (!buf) {
    return 0;
  }
  for (;;) {
    size_t got = fread(buf + n, 1, cap - n, f);
    n += got;
    if (got == 0) {
      break;
    }
    if (n == cap) {
      if (cap > SIZE_MAX / 2) {
        free(buf);
        return 0;
      }
      cap *= 2;
      uint8_t *nb = realloc(buf, cap);
      if (!nb) {
        free(buf);
        return 0;
      }
      buf = nb;
    }
  }
  if (ferror(f)) {
    free(buf);
    return 0;
  }
  *out_buf = buf;
  *out_len = n;
  return 1;
}

static uint8_t *load_guarded_file(const char *path, size_t *len_out,
                                  uint8_t **base_out, size_t *total_out) {
  FILE *f = strcmp(path, "-") ? fopen(path, "rb") : stdin;
  if (!f) {
    fprintf(stderr, "cec_hyb_cli: cannot open %s: %s\n", path, strerror(errno));
    return NULL;
  }
  struct stat st;
  uint8_t *ptr = NULL;
  size_t len = 0;
  if (f != stdin && fstat(fileno(f), &st) == 0 && S_ISREG(st.st_mode)) {
    if (st.st_size < 0) {
      fclose(f);
      return NULL;
    }
    len = (size_t)st.st_size;
    ptr = map_guarded_rw_mode(len, 0, base_out, total_out);
    if (!ptr) {
      fclose(f);
      fprintf(stderr, "cec_hyb_cli: mmap failed for %s (%zu bytes)\n", path, len);
      return NULL;
    }
    size_t off = 0;
    while (off < len) {
      size_t got = fread(ptr + off, 1, len - off, f);
      if (got == 0) {
        fprintf(stderr, "cec_hyb_cli: short read on %s\n", path);
        munmap(*base_out, *total_out);
        fclose(f);
        return NULL;
      }
      off += got;
    }
    fclose(f);
  } else {
    uint8_t *tmp = NULL;
    int ok = read_stream_all(f, &tmp, &len);
    if (f != stdin) {
      fclose(f);
    }
    if (!ok) {
      fprintf(stderr, "cec_hyb_cli: read failed for %s\n", path);
      return NULL;
    }
    ptr = map_guarded_rw_mode(len, 0, base_out, total_out);
    if (!ptr) {
      free(tmp);
      fprintf(stderr, "cec_hyb_cli: mmap failed for %s (%zu bytes)\n", path, len);
      return NULL;
    }
    if (len > 0) {
      memcpy(ptr, tmp, len);
    }
    free(tmp);
  }
  if (!seal_readonly(*base_out, *total_out)) {
    munmap(*base_out, *total_out);
    return NULL;
  }
  *len_out = len;
  return ptr;
}

static uint64_t estimate_work_mb(const uint8_t *prob, size_t prob_len) {
  if (prob_len < 20) {
    return 64ULL;
  }
  uint32_t magic = rd32_le(prob + 0);
  uint32_t ver = rd32_le(prob + 4);
  uint32_t n_pi = rd32_le(prob + 8);
  uint32_t n_gates = rd32_le(prob + 12);
  uint32_t n_out = rd32_le(prob + 16);
  if (magic != 0x32434543u || ver != 2u || n_out == 0u || n_out > 1048576u) {
    return 64ULL;
  }
  uint64_t orig_len = (uint64_t)n_pi + 1ULL + (uint64_t)n_gates;
  if (orig_len >= 0x04000000ULL) {
    return 64ULL;
  }
  uint64_t new_cap = (orig_len + 4ULL * (uint64_t)n_out + 1ULL) & ~1ULL;
  uint64_t ht_cap = 16ULL;
  while (ht_cap < 2ULL * new_cap && ht_cap < 0x10000000ULL) {
    ht_cap *= 2ULL;
  }
  uint64_t need = 240ULL + orig_len * 8ULL + new_cap * 8ULL +
                  ((orig_len * 4ULL + 7ULL) & ~7ULL) +
                  ((ht_cap * 4ULL + 7ULL) & ~7ULL) +
                  (uint64_t)n_out * 8ULL + new_cap * 12ULL + 256ULL;
  uint64_t dim = 128ULL * new_cap + 128ULL;
  if (dim > 268435456ULL) {
    dim = 268435456ULL;
  }
  uint64_t total = need + dim + (16ULL << 20);
  uint64_t mb = (total + (1ULL << 20) - 1ULL) >> 20;
  return mb < 64ULL ? 64ULL : mb;
}

int main(int argc, char **argv) {
  const char *prob_path = NULL;
  const char *hints_path = NULL;
  uint64_t work_mb = 0;
  uint64_t ar_work_mb = 64ULL;
  uint64_t wasm_mb = 256ULL;
  uint64_t wasm_fuel = 10000000000ULL;
  int quiet = 0;

  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) {
      usage(NULL);
      return 0;
    } else if (!strcmp(argv[i], "-q") || !strcmp(argv[i], "--quiet")) {
      quiet = 1;
    } else if (!strcmp(argv[i], "--work-mb")) {
      if (++i >= argc || !parse_u64(argv[i], &work_mb) ||
          work_mb == 0 || work_mb > (1ULL << 20)) {
        return usage("--work-mb expects an integer in [1, 1048576]");
      }
    } else if (!strcmp(argv[i], "--ar-work-mb")) {
      if (++i >= argc || !parse_u64(argv[i], &ar_work_mb) ||
          ar_work_mb == 0 || ar_work_mb > 65536ULL) {
        return usage("--ar-work-mb expects an integer in [1, 65536]");
      }
    } else if (!strcmp(argv[i], "--wasm-mb")) {
      if (++i >= argc || !parse_u64(argv[i], &wasm_mb) ||
          wasm_mb < 2ULL || wasm_mb > 4095ULL) {
        return usage("--wasm-mb expects an integer in [2, 4095]");
      }
    } else if (!strcmp(argv[i], "--wasm-fuel")) {
      if (++i >= argc || !parse_u64(argv[i], &wasm_fuel) || wasm_fuel == 0) {
        return usage("--wasm-fuel expects a positive integer");
      }
    } else if (argv[i][0] == '-' && argv[i][1] != '\0') {
      return usage("unknown option");
    } else if (!prob_path) {
      prob_path = argv[i];
    } else if (!hints_path) {
      hints_path = argv[i];
    } else {
      return usage("unexpected extra positional argument");
    }
  }
  if (!prob_path) {
    return usage("missing <problem.cec2>");
  }

  struct rlimit rl;
  if (getrlimit(RLIMIT_STACK, &rl) != 0 ||
      (rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur < 262144)) {
    fprintf(stderr, "cec_hyb_cli: insufficient RLIMIT_STACK (< 262144 B)\n");
    return 1;
  }

  size_t prob_len = 0, prob_total = 0;
  uint8_t *prob_base = NULL;
  uint8_t *prob = load_guarded_file(prob_path, &prob_len, &prob_base, &prob_total);
  if (!prob) {
    return 1;
  }

  uint8_t *hints = NULL;
  uint8_t *hints_base = NULL;
  size_t hints_len = 0, hints_total = 0;
  if (hints_path && strcmp(hints_path, "-") != 0) {
    hints = load_guarded_file(hints_path, &hints_len, &hints_base, &hints_total);
    if (!hints) {
      munmap(prob_base, prob_total);
      return 1;
    }
    if (hints_len == 0) {
      munmap(hints_base, hints_total);
      hints_base = NULL;
      hints = NULL;
    }
  }

  if (work_mb == 0) {
    work_mb = estimate_work_mb(prob, prob_len);
  }
  if (work_mb > (uint64_t)(SIZE_MAX >> 20) ||
      ar_work_mb > (uint64_t)(SIZE_MAX >> 20) ||
      wasm_mb > (uint64_t)(SIZE_MAX >> 20)) {
    fprintf(stderr, "cec_hyb_cli: arena size exceeds address space\n");
    if (hints_base) munmap(hints_base, hints_total);
    munmap(prob_base, prob_total);
    return 1;
  }

  size_t work_len = (size_t)work_mb << 20;
  uint8_t *work_base = NULL;
  size_t work_total = 0;
  uint8_t *work = map_guarded_rw_mode(work_len, 1, &work_base, &work_total);

  size_t ar_work_len = (size_t)ar_work_mb << 20;
  uint8_t *ar_work_base = NULL;
  size_t ar_work_total = 0;
  uint8_t *ar_work = map_guarded_rw_mode(ar_work_len, 1, &ar_work_base, &ar_work_total);

  size_t wasm_len = (size_t)wasm_mb << 20;
  uint8_t *wasm_base = NULL;
  size_t wasm_total = 0;
  uint8_t *wasm_mem = map_guarded_rw_mode(wasm_len, 1, &wasm_base, &wasm_total);

  if (!work || !ar_work || !wasm_mem) {
    fprintf(stderr, "cec_hyb_cli: out of memory allocating hybrid arenas\n");
    if (wasm_base) munmap(wasm_base, wasm_total);
    if (ar_work_base) munmap(ar_work_base, ar_work_total);
    if (work_base) munmap(work_base, work_total);
    if (hints_base) munmap(hints_base, hints_total);
    munmap(prob_base, prob_total);
    return 1;
  }

  WasmVmCtx vm_ctx;
  vm_ctx.mem_base = (uint64_t)(uintptr_t)wasm_mem;
  vm_ctx.mem_len = (uint64_t)wasm_len;
  vm_ctx.mem_cap = (uint64_t)wasm_len;

  CecHybDesc hd;
  hd.work_ptr = (uint64_t)(uintptr_t)work;
  hd.work_cap = (uint64_t)work_len;
  hd.ar_work_ptr = (uint64_t)(uintptr_t)ar_work;
  hd.ar_work_cap = (uint64_t)ar_work_len;
  hd.wasm_fuel = wasm_fuel;
  hd.reserved = 0ULL;

  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  uint64_t rc = cec_check_bytes_hybrid(prob, (uint64_t)prob_len,
                                       hints, (uint64_t)hints_len,
                                       &vm_ctx, &hd);
  clock_gettime(CLOCK_MONOTONIC, &t1);

  double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
              (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
  struct rusage ru;
  long rss_kib = (getrusage(RUSAGE_SELF, &ru) == 0) ? ru.ru_maxrss : -1;

  if (rc == 20ULL) {
    puts("s EQUIVALENT");
  } else if (rc == 10ULL) {
    puts("s COUNTEREXAMPLE");
  } else {
    puts("s UNKNOWN");
  }
  if (!quiet) {
    fprintf(stderr,
            "c cec_hyb_cli: rc=%llu time_ms=%.3f rss_kib=%ld work_mb=%llu "
            "ar_work_mb=%llu wasm_mb=%llu prob_bytes=%zu hints_bytes=%zu\n",
            (unsigned long long)rc, ms, rss_kib, (unsigned long long)work_mb,
            (unsigned long long)ar_work_mb, (unsigned long long)wasm_mb,
            prob_len, hints_len);
  }

  munmap(wasm_base, wasm_total);
  munmap(ar_work_base, ar_work_total);
  munmap(work_base, work_total);
  if (hints_base) munmap(hints_base, hints_total);
  munmap(prob_base, prob_total);

  if (rc == 20ULL) return 20;
  if (rc == 10ULL) return 10;
  return 0;
}
