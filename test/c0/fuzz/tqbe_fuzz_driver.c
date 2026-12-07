/* Standalone coverage-guided libFuzzer-compatible runner (`LLVMFuzzerTestOneInput`).
 * Compile THIS file WITHOUT `-fsanitize-coverage=trace-pc` and link it against target
 * translation units compiled WITH `-fsanitize-coverage=trace-pc` when Clang's native
 * `-fsanitize=fuzzer` runtime library (`libclang_rt.fuzzer.a`) is unavailable. */
#define _POSIX_C_SOURCE 200809L
#include <dirent.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

extern int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size);

#define COV_MAP_SIZE 65536U
#define MAX_CORPUS   2048U

static uint8_t g_run_cov[COV_MAP_SIZE];
static uint8_t g_best_cov[COV_MAP_SIZE];
static size_t  g_total_edges = 0U;

void __sanitizer_cov_trace_pc(void);
void __sanitizer_cov_trace_pc(void) {
  uintptr_t pc = (uintptr_t)__builtin_return_address(0);
  uint32_t idx = (uint32_t)(((pc >> 2) * 2654435761ULL) & (COV_MAP_SIZE - 1U));
  uint8_t v = g_run_cov[idx];
  if (v < 255U) g_run_cov[idx] = (uint8_t)(v + 1U);
}

static uint8_t hit_bucket(uint8_t c) {
  if (c == 0U) return 0U;
  if (c == 1U) return 1U;
  if (c == 2U) return 2U;
  if (c == 3U) return 4U;
  if (c < 8U) return 8U;
  if (c < 16U) return 16U;
  if (c < 32U) return 32U;
  if (c < 128U) return 64U;
  return 128U;
}

typedef struct {
  uint8_t *data;
  size_t len;
} corpus_item_t;

static corpus_item_t g_corpus[MAX_CORPUS];
static size_t g_corpus_len = 0U;

static void corpus_add(const uint8_t *buf, size_t len) {
  if (g_corpus_len >= MAX_CORPUS) return;
  uint8_t *copy = (uint8_t *)malloc(len == 0U ? 1U : len);
  if (!copy) abort();
  if (len > 0U) memcpy(copy, buf, len);
  g_corpus[g_corpus_len].data = copy;
  g_corpus[g_corpus_len].len = len;
  ++g_corpus_len;
}

static int run_and_check_cov(const uint8_t *buf, size_t len) {
  size_t i;
  int new_cov = 0;
  memset(g_run_cov, 0, sizeof(g_run_cov));
  (void)LLVMFuzzerTestOneInput(buf, len);
  for (i = 0U; i < COV_MAP_SIZE; ++i) {
    uint8_t b = hit_bucket(g_run_cov[i]);
    if (b == 0U) continue;
    if (g_best_cov[i] == 0U) ++g_total_edges;
    if ((b & ~g_best_cov[i]) != 0U) {
      g_best_cov[i] |= b;
      new_cov = 1;
    }
  }
  return new_cov;
}

static uint64_t prng_next(uint64_t *st) {
  uint64_t x = *st;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  *st = x;
  return x;
}

static size_t mutate_buf(uint8_t *buf, size_t len, size_t max_len, uint64_t *rng) {
  static const uint8_t interesting8[] = {0U, 1U, 16U, 32U, 64U, 100U, 127U, 128U, 254U, 255U};
  size_t steps = 1U + (size_t)(prng_next(rng) % 5U);
  size_t s;
  for (s = 0U; s < steps; ++s) {
    uint64_t op = prng_next(rng) % 7ULL;
    if (op == 0ULL && len > 0U) {
      size_t p = (size_t)(prng_next(rng) % len);
      buf[p] ^= (uint8_t)(1U << (prng_next(rng) & 7ULL));
    } else if (op == 1ULL && len > 0U) {
      size_t p = (size_t)(prng_next(rng) % len);
      buf[p] = (uint8_t)(prng_next(rng) & 0xFFULL);
    } else if (op == 2ULL && len > 0U) {
      size_t p = (size_t)(prng_next(rng) % len);
      int delta = (int)(prng_next(rng) % 71ULL) - 35;
      buf[p] = (uint8_t)((int)buf[p] + delta);
    } else if (op == 3ULL && len > 0U) {
      size_t p = (size_t)(prng_next(rng) % len);
      buf[p] = interesting8[prng_next(rng) % sizeof(interesting8)];
    } else if (op == 4ULL && len < max_len) {
      size_t p = (size_t)(prng_next(rng) % (len + 1U));
      memmove(buf + p + 1U, buf + p, len - p);
      buf[p] = (uint8_t)(prng_next(rng) & 0xFFULL);
      ++len;
    } else if (op == 5ULL && len > 1U) {
      size_t p = (size_t)(prng_next(rng) % len);
      memmove(buf + p, buf + p + 1U, len - p - 1U);
      --len;
    } else if (op == 6ULL && g_corpus_len > 1U && len > 0U) {
      const corpus_item_t *other = &g_corpus[prng_next(rng) % g_corpus_len];
      if (other->len > 0U) {
        size_t cut1 = (size_t)(prng_next(rng) % len);
        size_t cut2 = (size_t)(prng_next(rng) % other->len);
        size_t tail = other->len - cut2;
        if (cut1 + tail > max_len) tail = max_len - cut1;
        memcpy(buf + cut1, other->data + cut2, tail);
        len = cut1 + tail;
      }
    }
  }
  return len;
}

static void load_seed_dir(const char *dir_path, size_t max_len) {
  DIR *d = opendir(dir_path);
  struct dirent *ent;
  if (!d) return;
  while ((ent = readdir(d)) != NULL) {
    char path[1024];
    struct stat st;
    FILE *f;
    size_t n;
    uint8_t *buf;
    if (ent->d_name[0] == '.') continue;
    snprintf(path, sizeof(path), "%s/%s", dir_path, ent->d_name);
    if (stat(path, &st) != 0 || !S_ISREG(st.st_mode)) continue;
    n = (size_t)st.st_size;
    if (n > max_len) n = max_len;
    f = fopen(path, "rb");
    if (!f) continue;
    buf = (uint8_t *)malloc(n == 0U ? 1U : n);
    if (!buf) abort();
    if (n > 0U) n = fread(buf, 1U, n, f);
    fclose(f);
    (void)run_and_check_cov(buf, n);
    corpus_add(buf, n);
    free(buf);
  }
  closedir(d);
}

int main(int argc, char **argv) {
  size_t runs = 2000U;
  size_t max_len = 256U;
  uint64_t rng = 0xC099F0221337BEEFULL;
  const char *save_dir = NULL;
  int i;
  uint8_t *scratch;

  for (i = 1; i < argc; ++i) {
    if (strncmp(argv[i], "-runs=", 6) == 0) {
      runs = (size_t)strtoull(argv[i] + 6, NULL, 10);
    } else if (strncmp(argv[i], "-max_len=", 9) == 0) {
      max_len = (size_t)strtoull(argv[i] + 9, NULL, 10);
      if (max_len == 0U) max_len = 1U;
    } else if (strncmp(argv[i], "-seed=", 6) == 0) {
      rng = strtoull(argv[i] + 6, NULL, 0);
      if (rng == 0ULL) rng = 1ULL;
    } else if (argv[i][0] != '-') {
      if (!save_dir) save_dir = argv[i];
      load_seed_dir(argv[i], max_len);
    }
  }

  if (g_corpus_len == 0U) {
    uint8_t z = 0U;
    (void)run_and_check_cov(&z, 0U);
    corpus_add(&z, 0U);
  }

  scratch = (uint8_t *)malloc(max_len);
  if (!scratch) abort();

  for (size_t r = 0U; r < runs; ++r) {
    const corpus_item_t *base = &g_corpus[prng_next(&rng) % g_corpus_len];
    size_t len = base->len <= max_len ? base->len : max_len;
    if (len > 0U) memcpy(scratch, base->data, len);
    len = mutate_buf(scratch, len, max_len, &rng);
    if (run_and_check_cov(scratch, len)) {
      corpus_add(scratch, len);
      if (save_dir && g_corpus_len <= 512U) {
        char outp[1024];
        FILE *wf;
        snprintf(outp, sizeof(outp), "%s/cov_%04zu.bin", save_dir, g_corpus_len);
        wf = fopen(outp, "wb");
        if (wf) {
          if (len > 0U) (void)fwrite(scratch, 1U, len, wf);
          fclose(wf);
        }
      }
    }
  }

  printf("DONE %zu runs, %zu cov edges, %zu corpus items\n",
         runs, g_total_edges, g_corpus_len);
  free(scratch);
  for (size_t k = 0U; k < g_corpus_len; ++k) free(g_corpus[k].data);
  return 0;
}
