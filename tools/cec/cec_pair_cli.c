#define _DEFAULT_SOURCE
#include <inttypes.h>
#include "cec_cli_common.h"

typedef struct CecPairDesc {
  uint64_t aig0_ptr;
  uint64_t aig0_len;
  uint64_t aig1_ptr;
  uint64_t aig1_len;
  uint64_t rmap_ptr;
  uint64_t rmap_len;
  uint64_t work_ptr;
  uint64_t work_cap;
} CecPairDesc;

extern uint64_t cec_check_aiger_pair(const CecPairDesc *desc,
                                     const uint8_t *hints_ptr,
                                     uint64_t hints_len);

static uint64_t estimate_work_mb(size_t aig0_len, size_t aig1_len) {
  size_t sum = aig0_len + (aig1_len <= SIZE_MAX - aig0_len ? aig1_len : 0U);
  uint64_t mb = (uint64_t)((sum * 32U) >> 20) + 16ULL;
  if (mb < 16ULL) mb = 16ULL;
  if (mb > 2048ULL) mb = 2048ULL;
  return mb;
}

static void print_usage(FILE *out) {
  fprintf(out,
          "Usage: cec_pair_cli <gold.aig> <impl.aig> [<rmap.bin> | -] "
          "[<hints.ceh2> | -] [--work-mb N] [-q | --quiet]\n");
}

int main(int argc, char **argv) {
  const char *pos[4] = {NULL, NULL, NULL, NULL};
  int npos = 0;
  uint64_t work_mb = 0;
  int quiet = 0;

  for (int i = 1; i < argc; i++) {
    const char *arg = argv[i];
    if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
      print_usage(stdout);
      return 0;
    }
    if (strcmp(arg, "-q") == 0 || strcmp(arg, "--quiet") == 0) {
      quiet = 1;
      continue;
    }
    if (strcmp(arg, "--work-mb") == 0) {
      if (i + 1 >= argc) {
        fprintf(stderr, "cec_pair_cli: --work-mb requires an argument\n");
        return 1;
      }
      if (!cec_parse_u64(argv[++i], &work_mb) || work_mb == 0ULL) {
        fprintf(stderr, "cec_pair_cli: invalid --work-mb '%s'\n", argv[i]);
        return 1;
      }
      continue;
    }
    if (arg[0] == '-' && arg[1] != '\0') {
      fprintf(stderr, "cec_pair_cli: unknown option '%s'\n", arg);
      return 1;
    }
    if (npos >= 4) {
      fprintf(stderr, "cec_pair_cli: too many positional arguments\n");
      print_usage(stderr);
      return 1;
    }
    pos[npos++] = arg;
  }

  if (npos < 2) {
    print_usage(stderr);
    return 1;
  }
  if (cec_check_stack_headroom("cec_pair_cli", 65536ULL, 0) != 0) {
    return 1;
  }

  const char *aig0_path = pos[0];
  const char *aig1_path = pos[1];
  const char *rmap_path = (npos >= 3) ? pos[2] : "-";
  const char *hints_path = (npos >= 4) ? pos[3] : "-";

  size_t aig0_len = 0, aig0_total = 0;
  uint8_t *aig0_base = NULL;
  uint8_t *aig0 = cec_load_guarded_file("cec_pair_cli", aig0_path, 0,
                                        &aig0_len, &aig0_base, &aig0_total);
  if (!aig0) return 1;

  size_t aig1_len = 0, aig1_total = 0;
  uint8_t *aig1_base = NULL;
  uint8_t *aig1 = cec_load_guarded_file("cec_pair_cli", aig1_path, 0,
                                        &aig1_len, &aig1_base, &aig1_total);
  if (!aig1) {
    munmap(aig0_base, aig0_total);
    return 1;
  }

  uint8_t *rmap = NULL, *rmap_base = NULL;
  size_t rmap_len = 0, rmap_total = 0;
  if (rmap_path && strcmp(rmap_path, "-") != 0) {
    rmap = cec_load_guarded_file("cec_pair_cli", rmap_path, 0,
                                 &rmap_len, &rmap_base, &rmap_total);
    if (!rmap) {
      munmap(aig1_base, aig1_total);
      munmap(aig0_base, aig0_total);
      return 1;
    }
    if (rmap_len == 0) {
      munmap(rmap_base, rmap_total);
      rmap_base = NULL;
      rmap = NULL;
    }
  }

  uint8_t *hints = NULL, *hints_base = NULL;
  size_t hints_len = 0, hints_total = 0;
  if (hints_path && strcmp(hints_path, "-") != 0) {
    hints = cec_load_guarded_file("cec_pair_cli", hints_path, 0,
                                  &hints_len, &hints_base, &hints_total);
    if (!hints) {
      if (rmap_base) munmap(rmap_base, rmap_total);
      munmap(aig1_base, aig1_total);
      munmap(aig0_base, aig0_total);
      return 1;
    }
    if (hints_len == 0) {
      munmap(hints_base, hints_total);
      hints_base = NULL;
      hints = NULL;
    }
  }

  if (work_mb == 0) {
    work_mb = estimate_work_mb(aig0_len, aig1_len);
  }
  if (work_mb > (uint64_t)(SIZE_MAX >> 20)) {
    fprintf(stderr, "cec_pair_cli: --work-mb exceeds address space\n");
    if (hints_base) munmap(hints_base, hints_total);
    if (rmap_base) munmap(rmap_base, rmap_total);
    munmap(aig1_base, aig1_total);
    munmap(aig0_base, aig0_total);
    return 1;
  }
  size_t work_len = (size_t)work_mb << 20;
  uint8_t *work_base = NULL;
  size_t work_total = 0;
  uint8_t *work = cec_map_guarded_rw_mode(work_len, 1, &work_base, &work_total, NULL);
  if (!work) {
    fprintf(stderr, "cec_pair_cli: out of memory allocating %" PRIu64 " MiB arena\n", work_mb);
    if (hints_base) munmap(hints_base, hints_total);
    if (rmap_base) munmap(rmap_base, rmap_total);
    munmap(aig1_base, aig1_total);
    munmap(aig0_base, aig0_total);
    return 1;
  }

  uint8_t *desc_base = NULL;
  size_t desc_total = 0;
  uint8_t *desc_ptr = cec_map_guarded_rw_mode(sizeof(CecPairDesc), 0,
                                              &desc_base, &desc_total, NULL);
  if (!desc_ptr) {
    fprintf(stderr, "cec_pair_cli: mmap desc failed: %s\n", strerror(errno));
    munmap(work_base, work_total);
    if (hints_base) munmap(hints_base, hints_total);
    if (rmap_base) munmap(rmap_base, rmap_total);
    munmap(aig1_base, aig1_total);
    munmap(aig0_base, aig0_total);
    return 1;
  }
  CecPairDesc *desc = (CecPairDesc *)desc_ptr;
  desc->aig0_ptr = (uint64_t)(uintptr_t)aig0;
  desc->aig0_len = (uint64_t)aig0_len;
  desc->aig1_ptr = (uint64_t)(uintptr_t)aig1;
  desc->aig1_len = (uint64_t)aig1_len;
  desc->rmap_ptr = (uint64_t)(uintptr_t)rmap;
  desc->rmap_len = (uint64_t)rmap_len;
  desc->work_ptr = (uint64_t)(uintptr_t)work;
  desc->work_cap = (uint64_t)work_len;
  if (!cec_seal_readonly(desc_base, desc_total)) {
    fprintf(stderr, "cec_pair_cli: mprotect desc failed: %s\n", strerror(errno));
    munmap(desc_base, desc_total);
    munmap(work_base, work_total);
    if (hints_base) munmap(hints_base, hints_total);
    if (rmap_base) munmap(rmap_base, rmap_total);
    munmap(aig1_base, aig1_total);
    munmap(aig0_base, aig0_total);
    return 1;
  }

  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  uint64_t rc = cec_check_aiger_pair(desc, hints, (uint64_t)hints_len);
  clock_gettime(CLOCK_MONOTONIC, &t1);

  double ms = cec_elapsed_ms(t0, t1);
  long rss_kib = cec_max_rss_kib();
  int exit_code = cec_print_verdict(rc);
  if (!quiet) {
    fprintf(stderr,
            "c cec_pair_cli: rc=%" PRIu64 " time_ms=%.3f rss_kib=%ld work_mb=%" PRIu64
            " aig0=%zu aig1=%zu rmap=%zu hints=%zu\n",
            rc, ms, rss_kib, work_mb, aig0_len, aig1_len, rmap_len, hints_len);
  }

  munmap(desc_base, desc_total);
  munmap(work_base, work_total);
  if (hints_base) munmap(hints_base, hints_total);
  if (rmap_base) munmap(rmap_base, rmap_total);
  munmap(aig1_base, aig1_total);
  munmap(aig0_base, aig0_total);
  return exit_code;
}
