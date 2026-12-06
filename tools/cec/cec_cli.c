/* cec_cli: command-line front end for the verified LeanQbe CEC v2 kernel.
 *
 * Links against machine code emitted by LeanQbe.T for `cec_check_bytes`.
 * Problem and hints buffers are mapped read-only between PROT_NONE guard pages,
 * and the working arena is mapped read-write between PROT_NONE guard pages
 * (supporting >1 GiB arenas via --work-mb).
 *
 * Exit codes:
 *   20 = UNSAT / proved combinational equivalence (`MiterEquiv`)
 *   10 = SAT / counterexample verified (`MiterNonEquiv`)
 *    0 = UNKNOWN (malformed input/hints, arena too small, or solver budget)
 *    1 = CLI usage, RLIMIT_STACK, I/O, or mmap failure
 */
#define _POSIX_C_SOURCE 200809L
#include "cec_cli_common.h"

extern uint64_t cec_check_bytes(const uint8_t *prob_ptr, uint64_t prob_len,
                                const uint8_t *hints_ptr, uint64_t hints_len,
                                uint8_t *work_ptr, uint64_t work_cap);

static int usage(const char *msg) {
  if (msg) {
    fprintf(stderr, "cec_cli: %s\n", msg);
  }
  fprintf(stderr,
          "usage: cec_cli <problem.cec2> [<hints.bin> | -] [--work-mb N] [-q|--quiet]\n");
  return 1;
}

int main(int argc, char **argv) {
  const char *prob_path = NULL;
  const char *hints_path = NULL;
  uint64_t work_mb = 0;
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

  if (cec_check_stack_headroom("cec_cli", 65536ULL, 1) != 0) {
    return 1;
  }

  size_t prob_len = 0, prob_total = 0;
  uint8_t *prob_base = NULL;
  uint8_t *prob = cec_load_guarded_file("cec_cli", prob_path, 1,
                                        &prob_len, &prob_base, &prob_total);
  if (!prob) {
    return 1;
  }

  uint8_t *hints = NULL;
  uint8_t *hints_base = NULL;
  size_t hints_len = 0, hints_total = 0;
  if (hints_path && strcmp(hints_path, "-") != 0) {
    hints = cec_load_guarded_file("cec_cli", hints_path, 1,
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
    work_mb = cec_estimate_cec2_work_mb(prob, prob_len, 65536u);
  }
  if (work_mb > (uint64_t)(SIZE_MAX >> 20)) {
    fprintf(stderr, "cec_cli: --work-mb exceeds address space\n");
    if (hints_base) munmap(hints_base, hints_total);
    munmap(prob_base, prob_total);
    return 1;
  }
  size_t work_len = (size_t)work_mb << 20;
  uint8_t *work_base = NULL;
  size_t work_total = 0;
  uint8_t *work = cec_map_guarded_rw_mode(work_len, 0, &work_base, &work_total, NULL);
  if (!work) {
    fprintf(stderr, "cec_cli: out of memory allocating %llu MiB arena\n",
            (unsigned long long)work_mb);
    if (hints_base) munmap(hints_base, hints_total);
    munmap(prob_base, prob_total);
    return 1;
  }

  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  uint64_t rc = cec_check_bytes(prob, (uint64_t)prob_len,
                                hints, (uint64_t)hints_len,
                                work, (uint64_t)work_len);
  clock_gettime(CLOCK_MONOTONIC, &t1);

  double ms = cec_elapsed_ms(t0, t1);
  long rss_kib = cec_max_rss_kib();
  int exit_code = cec_print_verdict(rc);
  if (!quiet) {
    fprintf(stderr,
            "c cec_cli: rc=%llu time_ms=%.3f rss_kib=%ld work_mb=%llu "
            "prob_bytes=%zu hints_bytes=%zu\n",
            (unsigned long long)rc, ms, rss_kib, (unsigned long long)work_mb,
            prob_len, hints_len);
  }

  munmap(work_base, work_total);
  if (hints_base) munmap(hints_base, hints_total);
  munmap(prob_base, prob_total);
  return exit_code;
}
