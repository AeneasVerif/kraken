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
#include "cec_cli_common.h"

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
      if (++i >= argc || !cec_parse_u64(argv[i], &work_mb) ||
          work_mb == 0 || work_mb > (1ULL << 20)) {
        return usage("--work-mb expects an integer in [1, 1048576]");
      }
    } else if (!strcmp(argv[i], "--ar-work-mb")) {
      if (++i >= argc || !cec_parse_u64(argv[i], &ar_work_mb) ||
          ar_work_mb == 0 || ar_work_mb > 65536ULL) {
        return usage("--ar-work-mb expects an integer in [1, 65536]");
      }
    } else if (!strcmp(argv[i], "--wasm-mb")) {
      if (++i >= argc || !cec_parse_u64(argv[i], &wasm_mb) ||
          wasm_mb < 2ULL || wasm_mb > 4095ULL) {
        return usage("--wasm-mb expects an integer in [2, 4095]");
      }
    } else if (!strcmp(argv[i], "--wasm-fuel")) {
      if (++i >= argc || !cec_parse_u64(argv[i], &wasm_fuel) || wasm_fuel == 0) {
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

  if (cec_check_stack_headroom("cec_hyb_cli", 262144ULL, 1) != 0) {
    return 1;
  }

  size_t prob_len = 0, prob_total = 0;
  uint8_t *prob_base = NULL;
  uint8_t *prob = cec_load_guarded_file("cec_hyb_cli", prob_path, 1,
                                        &prob_len, &prob_base, &prob_total);
  if (!prob) {
    return 1;
  }

  uint8_t *hints = NULL;
  uint8_t *hints_base = NULL;
  size_t hints_len = 0, hints_total = 0;
  if (hints_path && strcmp(hints_path, "-") != 0) {
    hints = cec_load_guarded_file("cec_hyb_cli", hints_path, 1,
                                  &hints_len, &hints_base, &hints_total);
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
    work_mb = cec_estimate_cec2_work_mb(prob, prob_len, 1048576u);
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
  uint8_t *work = cec_map_guarded_rw_mode(work_len, 1, &work_base, &work_total, NULL);

  size_t ar_work_len = (size_t)ar_work_mb << 20;
  uint8_t *ar_work_base = NULL;
  size_t ar_work_total = 0;
  uint8_t *ar_work = cec_map_guarded_rw_mode(ar_work_len, 1, &ar_work_base, &ar_work_total, NULL);

  size_t wasm_len = (size_t)wasm_mb << 20;
  uint8_t *wasm_base = NULL;
  size_t wasm_total = 0;
  uint8_t *wasm_mem = cec_map_guarded_rw_mode(wasm_len, 1, &wasm_base, &wasm_total, NULL);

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

  double ms = cec_elapsed_ms(t0, t1);
  long rss_kib = cec_max_rss_kib();
  int exit_code = cec_print_verdict(rc);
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
  return exit_code;
}
