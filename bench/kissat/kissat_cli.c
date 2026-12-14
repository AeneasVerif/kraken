/* kissat-leanqbe: command-line front end for the verified LeanQbe Kissat solver.
 *
 * Links against the machine code that LeanQbe.T emits for `kissat_solve_bytes` (see
 * bench/kissat/build_solver.sh). The input is mapped read-only and the workspace read-write,
 * each between PROT_NONE guard pages. Exit codes follow the SAT competition convention:
 * 20 = UNSATISFIABLE, 0 = UNKNOWN (malformed input, out of fuel or memory, or uncertified SAT
 * under -DKISSAT_UNSAT_ONLY=1), 10 = SATISFIABLE (certified SAT+UNSAT builds; prints DIMACS
 * `v ... 0` model unless `-n`/`--no-model` is passed), 1 = usage, RLIMIT_STACK, or I/O error. */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>

#include "work_sizing.h"

#define KISSAT_CFG_ID_DEFAULT 0ULL
#define KISSAT_CFG_ID_PLAIN   1ULL

extern uint64_t kissat_solve_bytes(const uint8_t *cnf_ptr, uint64_t cnf_len,
                                   uint8_t *work_ptr, uint64_t work_len, uint64_t fuel);
#if defined(__GNUC__) || defined(__clang__)
__attribute__((weak))
#endif
extern uint64_t kissat_solve_bytes_cfg(const uint8_t *cnf_ptr, uint64_t cnf_len,
                                       uint8_t *work_ptr, uint64_t work_len, uint64_t fuel,
                                       uint64_t cfg_id);

static int usage(const char *msg) {
  if (msg) fprintf(stderr, "kissat-leanqbe: %s\n", msg);
  fprintf(stderr,
          "usage: kissat-leanqbe [--plain|--default] [--work-mb <MB>] [--fuel <N>]"
          " [-n|--no-model] [--stats] <input.cnf | ->\n");
  return 1;
}

static int parse_u64(const char *s, uint64_t *out) {
  char *end = NULL;
  if (!s || !*s || *s == '-') return 0;
  errno = 0;
  unsigned long long v = strtoull(s, &end, 10);
  if (errno || *end) return 0;
  *out = (uint64_t)v;
  return 1;
}

typedef struct {
  uint8_t *base;
  size_t total;
  uint8_t *ptr;
  size_t len;
} guarded_map_t;

static void unmap_guarded(guarded_map_t *m) {
  if (m && m->base && m->total) {
    munmap(m->base, m->total);
    m->base = NULL;
    m->total = 0;
    m->ptr = NULL;
    m->len = 0;
  }
}

/* Maps `len` bytes (copied from `init` if non-NULL) between two PROT_NONE guard pages, ending
 * at the upper guard page (or at `base + pg` when `len == 0` so no PROT_NONE pointer is formed).
 * Applies MADV_NOHUGEPAGE only below 64 MiB via `kissat_apply_work_thp_policy` so small
 * workspaces avoid 2 MiB THP page-zeroing latency while >=64 MiB workspaces keep default THP.
 * Returns a zeroed `guarded_map_t` on failure. */
static guarded_map_t map_guarded(const uint8_t *init, size_t len, int writable) {
  guarded_map_t m = {NULL, 0u, NULL, 0u};
  long pg_l = sysconf(_SC_PAGESIZE);
  if (pg_l <= 0) return m;
  size_t pg = (size_t)pg_l;
  size_t req = len ? len : 1u;
  if (req > ((size_t)-1) - 3u * pg) return m;
  size_t data = ((req + pg - 1u) / pg) * pg;
  size_t total = data + 2u * pg;
  uint8_t *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (base == MAP_FAILED) return m;
  (void)kissat_apply_work_thp_policy(base + pg, data, len);
  if (mprotect(base + pg, data, PROT_READ | PROT_WRITE) != 0) {
    munmap(base, total);
    return m;
  }
  uint8_t *ptr = len ? (base + pg + data - len) : (base + pg);
  if (init && len) memcpy(ptr, init, len);
  if (!writable && mprotect(base + pg, data, PROT_READ) != 0) {
    munmap(base, total);
    return m;
  }
  m.base = base;
  m.total = total;
  m.ptr = ptr;
  m.len = len;
  return m;
}

static uint8_t *read_all(FILE *f, size_t *len) {
  size_t cap = 1 << 16, n = 0, got;
  uint8_t *buf = malloc(cap);
  while (buf && (got = fread(buf + n, 1, cap - n, f)) > 0) {
    n += got;
    if (n == cap) {
      uint8_t *nb = realloc(buf, cap *= 2);
      if (!nb) free(buf);
      buf = nb;
    }
  }
  if (!buf || ferror(f)) { free(buf); return NULL; }
  *len = n;
  return buf;
}

#if !defined(KISSAT_UNSAT_ONLY) || !KISSAT_UNSAT_ONLY
static void print_dimacs_model(const int8_t *vals, uint64_t mv) {
  size_t col = 0;
  for (uint64_t v = 1ULL; v <= mv; v++) {
    int8_t b = vals[2ULL * (v - 1ULL)];
    char buf[32];
    int n = snprintf(buf, sizeof(buf), "%s%llu", (b > 0) ? "" : "-", (unsigned long long)v);
    if (n <= 0) continue;
    if (col == 0) {
      fputs("v ", stdout);
      col = 2;
    } else if (col + 1 + (size_t)n > 78) {
      fputs("\nv ", stdout);
      col = 2;
    } else {
      putchar(' ');
      col++;
    }
    fputs(buf, stdout);
    col += (size_t)n;
  }
  if (col == 0) {
    puts("v 0");
  } else if (col + 2 > 78) {
    puts("\nv 0");
  } else {
    puts(" 0");
  }
}
#endif

static void emit_cli_stats(
    const guarded_map_t *work, size_t work_init_bytes, uint64_t oom_retries) {
  uint64_t oom = 0ULL, ext_cap = 0ULL, scr_cap = 0ULL, wcap = 0ULL, arena_cap = 0ULL;
  uint64_t bigbig = 0ULL, decisions = 0ULL, conflicts = 0ULL, search_ticks = 0ULL;
  if (work && work->ptr) {
    uintptr_t wp = (uintptr_t)work->ptr;
    size_t pad = (wp & 7u) ? (size_t)(8u - (wp & 7u)) : 0u;
    if (work->len >= pad) {
      const uint8_t *p = work->ptr + pad;
      size_t avail = work->len - pad;
      if (avail >= 288u * 8u && kissat_read_hdr_u64(p, 0u) == KISSAT_M6_HDR_MAGIC) {
        decisions = kissat_read_hdr_u64(p, 1u) & UINT64_C(0x00FFFFFFFFFFFFFF);
        bigbig = ((kissat_read_hdr_u64(p, 25u) >> 32) >> 1) & 1ULL;
        p += 288u * 8u;
        avail -= 288u * 8u;
      }
      if (avail >= 6u * 8u) {
        arena_cap = kissat_read_hdr_u64(p, 4u);
        wcap = kissat_read_hdr_u64(p, 5u);
      }
      if (avail >= 43u * 8u) conflicts = kissat_read_hdr_u64(p, 42u);
      if (avail >= 76u * 8u) search_ticks = kissat_read_hdr_u64(p, 75u);
      if (avail >= 96u * 8u) oom = kissat_read_hdr_u64(p, 95u);
      if (avail >= 117u * 8u) {
        ext_cap = kissat_read_hdr_u64(p, 113u);
        scr_cap = kissat_read_hdr_u64(p, 116u);
      }
    }
  }
  fprintf(stderr,
          "c leanqbe_stats work_init=%llu work_final=%llu oom_retries=%llu oom=%llu "
          "ext_cap=%llu scr_cap=%llu wcap=%llu arena_cap=%llu bigbig=%llu "
          "decisions=%llu conflicts=%llu search_ticks=%llu\n",
          (unsigned long long)work_init_bytes,
          (unsigned long long)(work ? work->len : 0u),
          (unsigned long long)oom_retries,
          (unsigned long long)oom,
          (unsigned long long)ext_cap,
          (unsigned long long)scr_cap,
          (unsigned long long)wcap,
          (unsigned long long)arena_cap,
          (unsigned long long)bigbig,
          (unsigned long long)decisions,
          (unsigned long long)conflicts,
          (unsigned long long)search_ticks);
}

int main(int argc, char **argv) {
  uint64_t work_mb = KISSAT_WORK_DEFAULT_MB, fuel = 1000000000000000ULL;
#if defined(KISSAT_CLI_DEFAULT_PLAIN) && KISSAT_CLI_DEFAULT_PLAIN
  uint64_t cfg_id = KISSAT_CFG_ID_PLAIN;
#else
  uint64_t cfg_id = KISSAT_CFG_ID_DEFAULT;
#endif
  int no_model = 0;
  int print_stats = 0;
  const char *path = NULL;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) { usage(NULL); return 0; }
    if (!strcmp(argv[i], "-n") || !strcmp(argv[i], "--no-model")) {
      no_model = 1;
    } else if (!strcmp(argv[i], "--plain")) {
      cfg_id = KISSAT_CFG_ID_PLAIN;
    } else if (!strcmp(argv[i], "--default")) {
      cfg_id = KISSAT_CFG_ID_DEFAULT;
    } else if (!strcmp(argv[i], "--stats")) {
      print_stats = 1;
    } else if (!strcmp(argv[i], "--work-mb")) {
      if (++i >= argc || !parse_u64(argv[i], &work_mb) || !work_mb || work_mb > (1u << 20))
        return usage("--work-mb expects an integer in [1, 1048576]");
    } else if (!strcmp(argv[i], "--fuel")) {
      if (++i >= argc || !parse_u64(argv[i], &fuel)) return usage("--fuel expects an integer");
    } else if (argv[i][0] == '-' && argv[i][1] != '\0') {
      return usage("unknown option");
    } else if (path) {
      return usage("exactly one input file expected");
    } else {
      path = argv[i];
    }
  }
  if (!path) return usage("missing input file");
  if (work_mb > (uint64_t)(((size_t)-1) >> 20))
    return usage("--work-mb exceeds addressable memory");
  struct rlimit rl;
  if (getrlimit(RLIMIT_STACK, &rl) != 0 ||
      (rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur < 65536)) {
    fprintf(stderr, "kissat-leanqbe: insufficient RLIMIT_STACK (< 65536 B)\n");
    return 1;
  }
  if (cfg_id != KISSAT_CFG_ID_DEFAULT && !kissat_solve_bytes_cfg) {
    fprintf(stderr, "kissat-leanqbe: --plain requires kissat_solve_bytes_cfg in solver image\n");
    return 1;
  }
  FILE *f = strcmp(path, "-") ? fopen(path, "rb") : stdin;
  if (!f) { fprintf(stderr, "kissat-leanqbe: cannot open %s\n", path); return 1; }
  size_t cnf_len = 0;
  uint8_t *raw = read_all(f, &cnf_len);
  if (f != stdin) fclose(f);
  if (!raw) { fprintf(stderr, "kissat-leanqbe: cannot read %s\n", path); return 1; }
  guarded_map_t cnf = map_guarded(raw, cnf_len, 0);
  free(raw);
  if (!cnf.ptr) { fprintf(stderr, "kissat-leanqbe: out of memory\n"); return 1; }

  size_t max_work_len = (size_t)work_mb << 20;
  size_t work_len = kissat_initial_work_bytes(cnf_len, max_work_len);
  size_t work_init_bytes = work_len;
  uint64_t oom_retries = 0ULL;
  guarded_map_t work = {NULL, 0u, NULL, 0u};
  uint64_t r = 0ULL;
  for (;;) {
    work = map_guarded(NULL, work_len, 1);
    if (!work.ptr) {
      unmap_guarded(&cnf);
      fprintf(stderr, "kissat-leanqbe: out of memory\n");
      return 1;
    }
    if (cfg_id == KISSAT_CFG_ID_DEFAULT) {
      r = kissat_solve_bytes(cnf.ptr, cnf_len, work.ptr, work_len, fuel);
    } else {
      r = kissat_solve_bytes_cfg(cnf.ptr, cnf_len, work.ptr, work_len, fuel, cfg_id);
    }
    if (!kissat_work_failed_oom(work.ptr, work_len, r)) break;
    size_t next_len = kissat_next_work_bytes(work_len, max_work_len);
    if (next_len == 0u) break;
    unmap_guarded(&work);
    work_len = next_len;
    oom_retries++;
  }
  if (r == 20) {
    if (print_stats) emit_cli_stats(&work, work_init_bytes, oom_retries);
    unmap_guarded(&work);
    unmap_guarded(&cnf);
    puts("s UNSATISFIABLE");
    return 20;
  }
#if defined(KISSAT_UNSAT_ONLY) && KISSAT_UNSAT_ONLY
  /* SAT (r == 10) is intentionally uncertified for UNSAT-only inprocessing solvers. */
  (void)no_model;
  if (r == 10) {
    if (print_stats) emit_cli_stats(&work, work_init_bytes, oom_retries);
    unmap_guarded(&work);
    unmap_guarded(&cnf);
    puts("s UNKNOWN");
    return 0;
  }
#else
  if (r == 10) {
    if (no_model) {
      if (print_stats) emit_cli_stats(&work, work_init_bytes, oom_retries);
      unmap_guarded(&work);
      unmap_guarded(&cnf);
      puts("s SATISFIABLE");
      return 10;
    }
    uintptr_t wp = (uintptr_t)work.ptr;
    uintptr_t pad = (wp & 7u) ? (8u - (wp & 7u)) : 0u;
    if (work_len < pad) {
      unmap_guarded(&work);
      unmap_guarded(&cnf);
      fprintf(stderr, "kissat-leanqbe: invalid workspace alignment\n");
      return 1;
    }
    const uint64_t *hdr = (const uint64_t *)(work.ptr + pad);
    if (work_len - pad >= 8ULL && hdr[0] == 0x4D36484452455831ULL) {
      /* FullM6Hdr ("M6HDREX1"): FullHdr starts at word 288 (2304 bytes). */
      if (work_len - pad < 288ULL * 8ULL) {
        unmap_guarded(&work);
        unmap_guarded(&cnf);
        fprintf(stderr, "kissat-leanqbe: truncated M6 header\n");
        return 1;
      }
      pad += 288ULL * 8ULL;
      hdr += 288;
    }
    if (work_len - pad < 72ULL) {
      unmap_guarded(&work);
      unmap_guarded(&cnf);
      fprintf(stderr, "kissat-leanqbe: truncated SAT header\n");
      return 1;
    }
    uint64_t mv = hdr[0];
    uintptr_t vals_ptr = (uintptr_t)hdr[8];
    uintptr_t ws_lo = (uintptr_t)hdr + 72ULL;
    uintptr_t ws_hi = (uintptr_t)work.ptr + work_len;
    if (vals_ptr < ws_lo || vals_ptr > ws_hi || mv > (uint64_t)(ws_hi - vals_ptr) / 2ULL) {
      unmap_guarded(&work);
      unmap_guarded(&cnf);
      fprintf(stderr, "kissat-leanqbe: invalid SAT model pointer\n");
      return 1;
    }
    puts("s SATISFIABLE");
    print_dimacs_model((const int8_t *)vals_ptr, mv);
    if (print_stats) emit_cli_stats(&work, work_init_bytes, oom_retries);
    unmap_guarded(&work);
    unmap_guarded(&cnf);
    return 10;
  }
#endif
  if (print_stats) emit_cli_stats(&work, work_init_bytes, oom_retries);
  unmap_guarded(&work);
  unmap_guarded(&cnf);
  puts("s UNKNOWN");
  return 0;
}
