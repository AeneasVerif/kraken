#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern uint64_t lia_check_bytes(uint64_t prob, uint64_t plen,
                                uint64_t cert, uint64_t clen,
                                uint64_t work, uint64_t wlen);

static uint8_t *read_bin(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(2); }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  rewind(f);
  size_t n = (size_t)sz;
  void *p = NULL;
  if (posix_memalign(&p, 64, n == 0 ? 64 : ((n + 63) & ~63u)) != 0) exit(2);
  if (n > 0 && fread(p, 1, n, f) != n) exit(2);
  fclose(f);
  *out_len = n;
  return (uint8_t *)p;
}

static double elapsed_ms(struct timespec t0, struct timespec t1) {
  return (double)(t1.tv_sec - t0.tv_sec) * 1e3 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
}

int main(int argc, char **argv) {
  const char *dir = argc > 1 ? argv[1] : "/tmp/cutsat_bench";
  char mpath[512];
  snprintf(mpath, sizeof(mpath), "%s/manifest.txt", dir);
  FILE *mf = fopen(mpath, "r");
  if (!mf) { fprintf(stderr, "cannot open %s\n", mpath); return 2; }
  printf("CASE\tCLANG_MS\n");
  char name[128];
  size_t work_bytes = 0;
  while (fscanf(mf, "%127s %zu", name, &work_bytes) == 2) {
    char ppath[512], cpath[512];
    snprintf(ppath, sizeof(ppath), "%s/%s.prob", dir, name);
    snprintf(cpath, sizeof(cpath), "%s/%s.cert", dir, name);
    size_t plen = 0, clen = 0;
    uint8_t *prob = read_bin(ppath, &plen);
    uint8_t *cert = read_bin(cpath, &clen);
    void *work = NULL;
    if (posix_memalign(&work, 64, work_bytes < 64 ? 64 : work_bytes) != 0) return 2;
    double best_ms = 1e18;
    for (int r = 0; r < 50; r++) {
      memset(work, 0, work_bytes);
      struct timespec t0, t1;
      clock_gettime(CLOCK_MONOTONIC, &t0);
      uint64_t rc = lia_check_bytes((uint64_t)(uintptr_t)prob, (uint64_t)plen,
                                    (uint64_t)(uintptr_t)cert, (uint64_t)clen,
                                    (uint64_t)(uintptr_t)work, (uint64_t)work_bytes);
      clock_gettime(CLOCK_MONOTONIC, &t1);
      if (rc != 1) {
        fprintf(stderr, "clang -O3 rejected %s: rc=%llu\n", name, (unsigned long long)rc);
        return 3;
      }
      double ms = elapsed_ms(t0, t1);
      if (ms < best_ms) best_ms = ms;
    }
    printf("%s\t%.6f\n", name, best_ms);
    free(prob);
    free(cert);
    free(work);
  }
  fclose(mf);
  return 0;
}
