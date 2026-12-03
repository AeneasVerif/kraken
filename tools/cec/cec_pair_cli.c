#define _DEFAULT_SOURCE

#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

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

static size_t host_page_size(void) {
  long ps = sysconf(_SC_PAGESIZE);
  return (ps > 0) ? (size_t)ps : 4096U;
}

static size_t align_up_page(size_t n, size_t ps) {
  size_t rem = n % ps;
  if (rem == 0) return n;
  if (n > SIZE_MAX - (ps - rem)) return 0;
  return n + (ps - rem);
}

/* Allocate `[PROT_NONE guard][RW payload pages][PROT_NONE guard]`. */
static uint8_t *map_guarded_region(size_t payload_bytes, int writable,
                                   uint8_t **base_out, size_t *total_out,
                                   size_t *rw_bytes_out) {
  size_t ps = host_page_size();
  size_t rw_bytes = payload_bytes == 0 ? ps : align_up_page(payload_bytes, ps);
  if (rw_bytes == 0 || rw_bytes > SIZE_MAX - 2U * ps) {
    errno = ENOMEM;
    return NULL;
  }
  size_t total = rw_bytes + 2U * ps;
  void *raw = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (raw == MAP_FAILED) return NULL;
  uint8_t *base = (uint8_t *)raw;
  int prot = writable ? (PROT_READ | PROT_WRITE) : PROT_READ;
  if (mprotect(base + ps, rw_bytes, PROT_READ | PROT_WRITE) != 0) {
    int err = errno;
    munmap(base, total);
    errno = err;
    return NULL;
  }
  if (!writable && mprotect(base + ps, rw_bytes, prot) != 0) {
    int err = errno;
    munmap(base, total);
    errno = err;
    return NULL;
  }
  *base_out = base;
  *total_out = total;
  *rw_bytes_out = rw_bytes;
  return base + ps;
}

/* Load a file into a right-aligned guarded PROT_READ buffer so OOB reads trap immediately. */
static uint8_t *load_guarded_file(const char *path, size_t *len_out,
                                  uint8_t **base_out, size_t *total_out) {
  int fd = open(path, O_RDONLY);
  if (fd < 0) {
    fprintf(stderr, "cec_pair_cli: cannot open '%s': %s\n", path, strerror(errno));
    return NULL;
  }
  struct stat st;
  if (fstat(fd, &st) != 0) {
    fprintf(stderr, "cec_pair_cli: fstat '%s' failed: %s\n", path, strerror(errno));
    close(fd);
    return NULL;
  }
  if (!S_ISREG(st.st_mode)) {
    fprintf(stderr, "cec_pair_cli: '%s' is not a regular file\n", path);
    close(fd);
    return NULL;
  }
  if (st.st_size < 0 || (uint64_t)st.st_size > (uint64_t)(SIZE_MAX / 2U)) {
    fprintf(stderr, "cec_pair_cli: '%s' exceeds supported size\n", path);
    close(fd);
    return NULL;
  }
  size_t len = (size_t)st.st_size;
  size_t ps = host_page_size();
  size_t rw_bytes = 0;
  uint8_t *rw_start = map_guarded_region(len, 1, base_out, total_out, &rw_bytes);
  if (!rw_start) {
    fprintf(stderr, "cec_pair_cli: mmap '%s' failed: %s\n", path, strerror(errno));
    close(fd);
    return NULL;
  }
  uint8_t *payload = (len == 0) ? rw_start : (rw_start + rw_bytes - len);
  size_t off = 0;
  while (off < len) {
    ssize_t n = read(fd, payload + off, len - off);
    if (n < 0) {
      if (errno == EINTR) continue;
      fprintf(stderr, "cec_pair_cli: read '%s' failed: %s\n", path, strerror(errno));
      munmap(*base_out, *total_out);
      close(fd);
      return NULL;
    }
    if (n == 0) {
      fprintf(stderr, "cec_pair_cli: unexpected EOF reading '%s'\n", path);
      munmap(*base_out, *total_out);
      close(fd);
      return NULL;
    }
    off += (size_t)n;
  }
  close(fd);
  if (mprotect(rw_start, rw_bytes, PROT_READ) != 0) {
    fprintf(stderr, "cec_pair_cli: mprotect '%s' failed: %s\n", path, strerror(errno));
    munmap(*base_out, *total_out);
    return NULL;
  }
  (void)ps;
  *len_out = len;
  return payload;
}

static uint64_t estimate_work_mb(size_t aig0_len, size_t aig1_len) {
  size_t sum = aig0_len + (aig1_len <= SIZE_MAX - aig0_len ? aig1_len : 0U);
  uint64_t mb = (uint64_t)((sum * 32U) >> 20) + 16ULL;
  if (mb < 16ULL) mb = 16ULL;
  if (mb > 2048ULL) mb = 2048ULL;
  return mb;
}

static int check_stack_headroom(void) {
  struct rlimit rl;
  if (getrlimit(RLIMIT_STACK, &rl) != 0) return 0;
  if (rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur < 65536U) {
    fprintf(stderr, "cec_pair_cli: RLIMIT_STACK (%llu B) below required 65536 B\n",
            (unsigned long long)rl.rlim_cur);
    return -1;
  }
  return 0;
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
      char *end = NULL;
      errno = 0;
      unsigned long long v = strtoull(argv[++i], &end, 10);
      if (errno != 0 || end == argv[i] || *end != '\0' || v == 0ULL) {
        fprintf(stderr, "cec_pair_cli: invalid --work-mb '%s'\n", argv[i]);
        return 1;
      }
      work_mb = (uint64_t)v;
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
  if (check_stack_headroom() != 0) {
    return 1;
  }

  const char *aig0_path = pos[0];
  const char *aig1_path = pos[1];
  const char *rmap_path = (npos >= 3) ? pos[2] : "-";
  const char *hints_path = (npos >= 4) ? pos[3] : "-";

  size_t aig0_len = 0, aig0_total = 0;
  uint8_t *aig0_base = NULL;
  uint8_t *aig0 = load_guarded_file(aig0_path, &aig0_len, &aig0_base, &aig0_total);
  if (!aig0) return 1;

  size_t aig1_len = 0, aig1_total = 0;
  uint8_t *aig1_base = NULL;
  uint8_t *aig1 = load_guarded_file(aig1_path, &aig1_len, &aig1_base, &aig1_total);
  if (!aig1) {
    munmap(aig0_base, aig0_total);
    return 1;
  }

  uint8_t *rmap = NULL, *rmap_base = NULL;
  size_t rmap_len = 0, rmap_total = 0;
  if (rmap_path && strcmp(rmap_path, "-") != 0) {
    rmap = load_guarded_file(rmap_path, &rmap_len, &rmap_base, &rmap_total);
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
    hints = load_guarded_file(hints_path, &hints_len, &hints_base, &hints_total);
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
  size_t work_total = 0, work_rw = 0;
  uint8_t *work = map_guarded_region(work_len, 1, &work_base, &work_total, &work_rw);
  if (!work) {
    fprintf(stderr, "cec_pair_cli: out of memory allocating %" PRIu64 " MiB arena\n", work_mb);
    if (hints_base) munmap(hints_base, hints_total);
    if (rmap_base) munmap(rmap_base, rmap_total);
    munmap(aig1_base, aig1_total);
    munmap(aig0_base, aig0_total);
    return 1;
  }

  uint8_t *desc_base = NULL;
  size_t desc_total = 0, desc_rw = 0;
  uint8_t *desc_page = map_guarded_region(sizeof(CecPairDesc), 1,
                                          &desc_base, &desc_total, &desc_rw);
  if (!desc_page) {
    fprintf(stderr, "cec_pair_cli: mmap desc failed: %s\n", strerror(errno));
    munmap(work_base, work_total);
    if (hints_base) munmap(hints_base, hints_total);
    if (rmap_base) munmap(rmap_base, rmap_total);
    munmap(aig1_base, aig1_total);
    munmap(aig0_base, aig0_total);
    return 1;
  }
  CecPairDesc *desc = (CecPairDesc *)(desc_page + desc_rw - sizeof(CecPairDesc));
  desc->aig0_ptr = (uint64_t)(uintptr_t)aig0;
  desc->aig0_len = (uint64_t)aig0_len;
  desc->aig1_ptr = (uint64_t)(uintptr_t)aig1;
  desc->aig1_len = (uint64_t)aig1_len;
  desc->rmap_ptr = (uint64_t)(uintptr_t)rmap;
  desc->rmap_len = (uint64_t)rmap_len;
  desc->work_ptr = (uint64_t)(uintptr_t)work;
  desc->work_cap = (uint64_t)work_len;
  if (mprotect(desc_page, desc_rw, PROT_READ) != 0) {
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

  double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
              (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
  struct rusage ru;
  long rss_kib = (getrusage(RUSAGE_SELF, &ru) == 0) ? ru.ru_maxrss : -1L;

  if (rc == 20ULL) {
    puts("s EQUIVALENT");
  } else if (rc == 10ULL) {
    puts("s COUNTEREXAMPLE");
  } else {
    puts("s UNKNOWN");
  }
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

  if (rc == 20ULL) return 20;
  if (rc == 10ULL) return 10;
  return 0;
}
