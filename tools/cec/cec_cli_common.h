/* cec_cli_common.h: shared guarded-mmap, file loading, stack check, and
 * verdict/timing helpers for cec_cli, cec_pair_cli, and cec_hyb_cli.
 */
#ifndef CEC_CLI_COMMON_H
#define CEC_CLI_COMMON_H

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

static inline size_t cec_host_page_size(void) {
  long ps = sysconf(_SC_PAGESIZE);
  return (ps > 0) ? (size_t)ps : 4096U;
}

static inline int cec_parse_u64(const char *s, uint64_t *out) {
  char *end = NULL;
  if (!s || !*s || *s == '-') {
    return 0;
  }
  errno = 0;
  unsigned long long v = strtoull(s, &end, 10);
  if (errno || end == s || *end) {
    return 0;
  }
  *out = (uint64_t)v;
  return 1;
}

static inline uint32_t cec_rd32_le(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
         ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

/* Map `[PROT_NONE guard][RW payload pages][PROT_NONE guard]`.
 * If `align_lo` is non-zero (or `len == 0`), returns the start of the RW region;
 * otherwise right-aligns the payload against the upper guard page.
 */
static inline uint8_t *cec_map_guarded_rw_mode(size_t len, int align_lo,
                                        uint8_t **base_out, size_t *total_out,
                                        size_t *rw_bytes_out) {
  size_t pg = cec_host_page_size();
  size_t n = len ? len : 1U;
  size_t rem = n % pg;
  if (rem != 0 && n > SIZE_MAX - (pg - rem)) {
    errno = ENOMEM;
    return NULL;
  }
  size_t aligned = rem ? (n + (pg - rem)) : n;
  if (aligned > SIZE_MAX - 2U * pg) {
    errno = ENOMEM;
    return NULL;
  }
  size_t total = aligned + 2U * pg;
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
  if (rw_bytes_out) {
    *rw_bytes_out = aligned;
  }
  if (align_lo || len == 0) {
    return base + pg;
  }
  return base + pg + aligned - len;
}

static inline int cec_seal_readonly(uint8_t *base, size_t total) {
  size_t pg = cec_host_page_size();
  return mprotect(base + pg, total - 2U * pg, PROT_READ) == 0;
}

static inline int cec_read_stream_all(FILE *f, uint8_t **out_buf, size_t *out_len) {
  size_t cap = 1U << 16;
  size_t n = 0;
  uint8_t *buf = (uint8_t *)malloc(cap);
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
      if (cap > SIZE_MAX / 2U) {
        free(buf);
        return 0;
      }
      cap *= 2U;
      uint8_t *nb = (uint8_t *)realloc(buf, cap);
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

static inline uint8_t *cec_load_guarded_file(const char *prog, const char *path,
                                      int allow_stdin, size_t *len_out,
                                      uint8_t **base_out, size_t *total_out) {
  FILE *f = (allow_stdin && strcmp(path, "-") == 0) ? stdin : fopen(path, "rb");
  if (!f) {
    fprintf(stderr, "%s: cannot open %s: %s\n", prog, path, strerror(errno));
    return NULL;
  }
  struct stat st;
  uint8_t *ptr = NULL;
  size_t len = 0;
  if (f != stdin && fstat(fileno(f), &st) == 0 && S_ISREG(st.st_mode)) {
    if (st.st_size < 0 || (uint64_t)st.st_size > (uint64_t)(SIZE_MAX / 2U)) {
      fprintf(stderr, "%s: %s exceeds supported size\n", prog, path);
      fclose(f);
      return NULL;
    }
    len = (size_t)st.st_size;
    ptr = cec_map_guarded_rw_mode(len, 0, base_out, total_out, NULL);
    if (!ptr) {
      fclose(f);
      fprintf(stderr, "%s: mmap failed for %s (%zu bytes)\n", prog, path, len);
      return NULL;
    }
    size_t off = 0;
    while (off < len) {
      size_t got = fread(ptr + off, 1, len - off, f);
      if (got == 0) {
        fprintf(stderr, "%s: short read on %s\n", prog, path);
        munmap(*base_out, *total_out);
        fclose(f);
        return NULL;
      }
      off += got;
    }
    fclose(f);
  } else if (!allow_stdin) {
    fprintf(stderr, "%s: %s is not a regular file\n", prog, path);
    fclose(f);
    return NULL;
  } else {
    uint8_t *tmp = NULL;
    int ok = cec_read_stream_all(f, &tmp, &len);
    if (f != stdin) {
      fclose(f);
    }
    if (!ok) {
      fprintf(stderr, "%s: read failed for %s\n", prog, path);
      return NULL;
    }
    ptr = cec_map_guarded_rw_mode(len, 0, base_out, total_out, NULL);
    if (!ptr) {
      free(tmp);
      fprintf(stderr, "%s: mmap failed for %s (%zu bytes)\n", prog, path, len);
      return NULL;
    }
    if (len > 0) {
      memcpy(ptr, tmp, len);
    }
    free(tmp);
  }
  if (!cec_seal_readonly(*base_out, *total_out)) {
    fprintf(stderr, "%s: mprotect failed for %s: %s\n", prog, path, strerror(errno));
    munmap(*base_out, *total_out);
    return NULL;
  }
  *len_out = len;
  return ptr;
}

static inline uint64_t cec_estimate_cec2_work_mb(const uint8_t *prob, size_t prob_len,
                                          uint32_t max_out) {
  if (prob_len < 20) {
    return 64ULL;
  }
  uint32_t magic = cec_rd32_le(prob + 0);
  uint32_t ver = cec_rd32_le(prob + 4);
  uint32_t n_pi = cec_rd32_le(prob + 8);
  uint32_t n_gates = cec_rd32_le(prob + 12);
  uint32_t n_out = cec_rd32_le(prob + 16);
  if (magic != 0x32434543u || ver != 2u || n_out == 0u || n_out > max_out) {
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

static inline int cec_check_stack_headroom(const char *prog, uint64_t min_bytes,
                                    int strict_getrlimit) {
  struct rlimit rl;
  if (getrlimit(RLIMIT_STACK, &rl) != 0) {
    if (!strict_getrlimit) {
      return 0;
    }
    fprintf(stderr, "%s: insufficient RLIMIT_STACK (< %llu B)\n",
            prog, (unsigned long long)min_bytes);
    return -1;
  }
  if (rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur < min_bytes) {
    fprintf(stderr, "%s: insufficient RLIMIT_STACK (< %llu B)\n",
            prog, (unsigned long long)min_bytes);
    return -1;
  }
  return 0;
}

static inline double cec_elapsed_ms(struct timespec t0, struct timespec t1) {
  return (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
         (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
}

static inline long cec_max_rss_kib(void) {
  struct rusage ru;
  return (getrusage(RUSAGE_SELF, &ru) == 0) ? ru.ru_maxrss : -1L;
}

static inline uint8_t *cec_load_optional_hints(const char *prog,
                                               const char *hints_path,
                                               int strict_size,
                                               size_t *out_len,
                                               uint8_t **out_base,
                                               size_t *out_total,
                                               int *out_err) {
  *out_base = NULL;
  *out_len = 0;
  *out_total = 0;
  *out_err = 0;
  if (!hints_path || strcmp(hints_path, "-") == 0) {
    return NULL;
  }
  uint8_t *hints = cec_load_guarded_file(prog, hints_path, strict_size,
                                         out_len, out_base, out_total);
  if (!hints) {
    *out_err = 1;
    return NULL;
  }
  if (*out_len == 0) {
    munmap(*out_base, *out_total);
    *out_base = NULL;
    return NULL;
  }
  return hints;
}

static inline int cec_print_verdict(uint64_t rc) {
  if (rc == 20ULL) {
    puts("s EQUIVALENT");
    return 20;
  }
  if (rc == 10ULL) {
    puts("s COUNTEREXAMPLE");
    return 10;
  }
  puts("s UNKNOWN");
  return 0;
}

#endif /* CEC_CLI_COMMON_H */
