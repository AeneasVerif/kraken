#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define LZ4_NATIVE_C 1
#include "lz4_guest.c"

#ifndef LZ4_BENCH_MODE
/* 0 = native C (-O3), 1 = LeanQbe Wasm-SFI x86-64, 2 = unified check + both */
#define LZ4_BENCH_MODE 2
#endif

#if LZ4_BENCH_MODE != 0
typedef struct {
  uint64_t mem_base;
  uint64_t mem_len;
  uint64_t mem_cap;
} WasmVmCtx;

extern uint64_t lz4_sfi_compress(uint64_t vm_ctx, uint64_t fuel,
                                 uint32_t src_off, uint32_t src_len,
                                 uint32_t dst_off, uint32_t dst_cap);
extern uint64_t lz4_sfi_decompress(uint64_t vm_ctx, uint64_t fuel,
                                   uint32_t src_off, uint32_t src_len,
                                   uint32_t dst_off, uint32_t dst_cap);
extern uint64_t lz4_sfi_decompress_hostile(uint64_t vm_ctx, uint64_t fuel,
                                           uint32_t src_off, uint32_t src_len,
                                           uint32_t dst_off, uint32_t dst_cap);
extern uint64_t lz4_sfi_crc32(uint64_t vm_ctx, uint64_t fuel,
                              uint32_t buf_off, uint32_t len);
extern uint64_t lz4_sfi_roundtrip(uint64_t vm_ctx, uint64_t fuel,
                                  uint32_t src_off, uint32_t src_len,
                                  uint32_t tmp_off, uint32_t tmp_cap);

static inline uint32_t sfi_status(uint64_t r) { return (uint32_t)(r >> 32); }
static inline uint32_t sfi_res(uint64_t r) { return (uint32_t)r; }
#endif

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void fill_realistic_json_64k(uint8_t *buf, size_t n) {
  static const char *verbs[] = {"GET", "POST", "PUT", "DELETE"};
  static const char *paths[] = {
      "/api/v1/lz4/block",
      "/api/v1/wasm/sfi",
      "/api/v1/healthz",
      "/api/v1/metrics",
  };
  size_t pos = 0;
  uint32_t seq = 1000u;
  while (pos < n) {
    char line[256];
    int k = snprintf(
        line, sizeof(line),
        "{\"ts\":%u,\"method\":\"%s\",\"path\":\"%s\",\"ok\":true,"
        "\"bytes\":%u,\"latency_us\":%u,\"note\":\"sandbox_verified_qbe_x64\"}\n",
        1700000000u + (seq % 128u), verbs[seq & 3u], paths[(seq >> 2) & 3u],
        (seq * 37u) & 4095u, (seq * 13u) & 255u);
    size_t take = (size_t)k;
    if (pos + take > n) {
      take = n - pos;
    }
    memcpy(buf + pos, line, take);
    pos += take;
    seq++;
  }
}

static void fill_realistic_bin_64k(uint8_t *buf, size_t n) {
  uint32_t rng = 0x9E3779B9u;
  for (size_t i = 0; i < n;) {
    rng = rng * 1664525u + 1013904223u;
    size_t chunk = ((rng >> 26) & 63u) + 8u;
    if (i + chunk > n) {
      chunk = n - i;
    }
    if ((rng & 1u) == 0u && i >= 128u) {
      size_t off = (rng >> 8) % (i < 4096u ? i : 4096u);
      if (off == 0u) {
        off = 1u;
      }
      for (size_t k = 0; k < chunk; ++k) {
        buf[i + k] = buf[i - off + (k % off)];
      }
    } else {
      for (size_t k = 0; k < chunk; ++k) {
        rng = rng * 1664525u + 1013904223u;
        buf[i + k] = (uint8_t)(rng >> 24);
      }
    }
    i += chunk;
  }
}

#if LZ4_BENCH_MODE != 0
static void check_guard_intact(const uint8_t *pre, const uint8_t *post, size_t n,
                               const char *lbl) {
  for (size_t i = 0; i < n; ++i) {
    if (pre[i] != 0xA5 || post[i] != 0x5A) {
      fprintf(stderr, "FAIL: host sentinel corrupted at %s (i=%zu)\n", lbl, i);
      exit(1);
    }
  }
}

static void run_sfi_adversarial_suite(WasmVmCtx *vm, uint8_t *wmem,
                                      const uint8_t *pre, const uint8_t *post,
                                      uint32_t guard_n, uint32_t src_off,
                                      uint32_t dec_off, uint32_t payload_n,
                                      uint32_t mem_bytes, uint64_t fuel) {
  /* 1. Safe software malformed rejections (status == 0, res == 0xFFFFFFFF) */
  uint8_t trunc_lit[] = {0xF0};
  memcpy(wmem + src_off, trunc_lit, sizeof(trunc_lit));
  uint64_t rt = lz4_sfi_decompress((uint64_t)(uintptr_t)vm, fuel, src_off,
                                   sizeof(trunc_lit), dec_off, payload_n);
  assert(sfi_status(rt) == 0u && sfi_res(rt) == 0xFFFFFFFFu);

  uint8_t zero_off[] = {0x10, 0x41, 0x00, 0x00};
  memcpy(wmem + src_off, zero_off, sizeof(zero_off));
  uint64_t rz = lz4_sfi_decompress((uint64_t)(uintptr_t)vm, fuel, src_off,
                                   sizeof(zero_off), dec_off, payload_n);
  assert(sfi_status(rz) == 0u && sfi_res(rz) == 0xFFFFFFFFu);

  uint8_t oob_off[] = {0x10, 0x41, 0x10, 0x00};
  memcpy(wmem + src_off, oob_off, sizeof(oob_off));
  uint64_t ro = lz4_sfi_decompress((uint64_t)(uintptr_t)vm, fuel, src_off,
                                   sizeof(oob_off), dec_off, payload_n);
  assert(sfi_status(ro) == 0u && sfi_res(ro) == 0xFFFFFFFFu);

  uint8_t dcap_ov[] = {0x50, 0x41, 0x42, 0x43, 0x44, 0x45};
  memcpy(wmem + src_off, dcap_ov, sizeof(dcap_ov));
  uint64_t rc = lz4_sfi_decompress((uint64_t)(uintptr_t)vm, fuel, src_off,
                                   sizeof(dcap_ov), dec_off, 4u);
  assert(sfi_status(rc) == 0u && sfi_res(rc) == 0xFFFFFFFFu);

  /* 2. Hostile decoder SFI memory traps (status == 1) + untouched 4 KiB host guards */
  uint8_t adv_oob_lit[] = {0xF0, 0xFF, 0xFF, 0xFF, 0x10, 0xAA, 0xBB};
  memcpy(wmem + src_off, adv_oob_lit, sizeof(adv_oob_lit));
  uint64_t r1 = lz4_sfi_decompress_hostile((uint64_t)(uintptr_t)vm, fuel, src_off,
                                           sizeof(adv_oob_lit), mem_bytes - 288u,
                                           payload_n);
  assert(sfi_status(r1) == 1u);
  check_guard_intact(pre, post, guard_n, "adv1_hostile_oob_lit");

  uint8_t adv_wrap[] = {0x1F, 0xAA, 0x00, 0x80, 0x00};
  memcpy(wmem + src_off, adv_wrap, sizeof(adv_wrap));
  uint64_t r2 = lz4_sfi_decompress_hostile((uint64_t)(uintptr_t)vm, fuel, src_off,
                                           sizeof(adv_wrap), 4096u, payload_n);
  assert(sfi_status(r2) == 1u);
  check_guard_intact(pre, post, guard_n, "adv2_hostile_u32_wraparound");

  uint8_t small_valid[] = {0x40, 0x41, 0x42, 0x43, 0x44};
  memcpy(wmem + src_off, small_valid, sizeof(small_valid));
  uint64_t r3a = lz4_sfi_decompress((uint64_t)(uintptr_t)vm, fuel, src_off,
                                    sizeof(small_valid), 0xFFFFFFF0u, 64u);
  assert(sfi_status(r3a) == 1u);
  check_guard_intact(pre, post, guard_n, "adv3a_u32_dst_4gb");

  uint64_t r3b = lz4_sfi_decompress((uint64_t)(uintptr_t)vm, fuel, 0xFFFFFFFCu,
                                    16u, dec_off, payload_n);
  assert(sfi_status(r3b) == 1u);
  check_guard_intact(pre, post, guard_n, "adv3b_u32_src_4gb");

  uint64_t r4 = lz4_sfi_compress((uint64_t)(uintptr_t)vm, 10ULL, src_off,
                                 payload_n, 196608u, 70000u);
  assert(sfi_status(r4) == 2u);
  check_guard_intact(pre, post, guard_n, "adv4_out_of_fuel");
}
#endif

int main(int argc, char **argv) {
  int iters = 500;
  int verify_only = 0;
  for (int i = 1; i < argc; ++i) {
    if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
      iters = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--verify") == 0) {
      verify_only = 1;
    }
  }
  if (iters < 1) {
    iters = 1;
  }

  const uint32_t N = 65536u;
  const uint32_t MEM_BYTES = 524288u;
  const uint32_t GUARD_N = 4096u;
  const uint32_t SRC_OFF = 65536u;
#if LZ4_BENCH_MODE != 0
  const uint32_t COMP_OFF = 196608u;
  const uint32_t DEC_OFF = 327680u;
  const uint64_t FUEL = 100000000ULL;
#endif
  const uint32_t DST_CAP = 70000u;

  uint8_t *arena = (uint8_t *)calloc(1u, GUARD_N + MEM_BYTES + GUARD_N);
  assert(arena != NULL);
  uint8_t *guard_pre = arena;
  uint8_t *wmem = arena + GUARD_N;
  uint8_t *guard_post = wmem + MEM_BYTES;
  memset(guard_pre, 0xA5, GUARD_N);
  memset(guard_post, 0x5A, GUARD_N);

  uint8_t *nat_src = (uint8_t *)malloc(N);
  uint8_t *nat_comp = (uint8_t *)malloc(DST_CAP);
  uint8_t *nat_dec = (uint8_t *)malloc(N);
  assert(nat_src != NULL && nat_comp != NULL && nat_dec != NULL);

#if LZ4_BENCH_MODE != 0
  WasmVmCtx vm = {(uint64_t)(uintptr_t)wmem, MEM_BYTES, MEM_BYTES};
#endif

  for (int kind = 0; kind < 2; ++kind) {
    const char *kname = kind == 0 ? "json_64k" : "bin_64k";
    if (kind == 0) {
      fill_realistic_json_64k(nat_src, N);
    } else {
      fill_realistic_bin_64k(nat_src, N);
    }
    memcpy(wmem + SRC_OFF, nat_src, N);

    uint32_t clen = native_lz4_compress_block(nat_src, N, nat_comp, DST_CAP);
    assert(clen != 0xFFFFFFFFu);
    uint32_t dlen = native_lz4_decompress_block(nat_comp, clen, nat_dec, N);
    assert(dlen == N && memcmp(nat_src, nat_dec, N) == 0);
    uint32_t src_crc = native_lz4_crc32(nat_src, N);
    uint32_t comp_crc = native_lz4_crc32(nat_comp, clen);

#if LZ4_BENCH_MODE != 0
    uint64_t r_c = lz4_sfi_compress((uint64_t)(uintptr_t)&vm, FUEL, SRC_OFF, N,
                                    COMP_OFF, DST_CAP);
    assert(sfi_status(r_c) == 0u && sfi_res(r_c) == clen);
    assert(memcmp(wmem + COMP_OFF, nat_comp, clen) == 0);

    uint64_t r_d = lz4_sfi_decompress((uint64_t)(uintptr_t)&vm, FUEL, COMP_OFF,
                                      clen, DEC_OFF, N);
    assert(sfi_status(r_d) == 0u && sfi_res(r_d) == N);
    assert(memcmp(wmem + DEC_OFF, nat_src, N) == 0);

    uint64_t r_crc = lz4_sfi_crc32((uint64_t)(uintptr_t)&vm, FUEL, DEC_OFF, N);
    assert(sfi_status(r_crc) == 0u && sfi_res(r_crc) == src_crc);

    uint64_t r_rt = lz4_sfi_roundtrip((uint64_t)(uintptr_t)&vm, FUEL, SRC_OFF, N,
                                      COMP_OFF, 200000u);
    assert(sfi_status(r_rt) == 0u && sfi_res(r_rt) == clen);
    check_guard_intact(guard_pre, guard_post, GUARD_N, kname);
#endif

    if (verify_only) {
      printf("verify=%s clen=%u dlen=%u crc=0x%08x STATUS=OK\n",
             kname, clen, dlen, src_crc);
      continue;
    }

    volatile uint32_t sink = 0u;
    const int WARMUP = 8;

#if LZ4_BENCH_MODE == 0
    for (int it = 0; it < WARMUP; ++it) {
      sink ^= native_lz4_compress_block(wmem + SRC_OFF, N, nat_comp, DST_CAP);
    }
    uint64_t t0 = now_ns();
    for (int it = 0; it < iters; ++it) {
      sink ^= native_lz4_compress_block(wmem + SRC_OFF, N, nat_comp, DST_CAP);
    }
    uint64_t t1 = now_ns();
    printf("case=%s_compress rc=%u ms=%.4f chk=0x%08x iters=%d\n",
           kname, clen, (double)(t1 - t0) / 1e6, comp_crc, iters);

    for (int it = 0; it < WARMUP; ++it) {
      sink ^= native_lz4_decompress_block(nat_comp, clen, nat_dec, N);
    }
    t0 = now_ns();
    for (int it = 0; it < iters; ++it) {
      sink ^= native_lz4_decompress_block(nat_comp, clen, nat_dec, N);
    }
    t1 = now_ns();
    printf("case=%s_decompress rc=%u ms=%.4f chk=0x%08x iters=%d\n",
           kname, dlen, (double)(t1 - t0) / 1e6, src_crc, iters);

    for (int it = 0; it < WARMUP; ++it) {
      sink ^= native_lz4_crc32(wmem + SRC_OFF, N);
    }
    t0 = now_ns();
    for (int it = 0; it < iters; ++it) {
      sink ^= native_lz4_crc32(wmem + SRC_OFF, N);
    }
    t1 = now_ns();
    printf("case=%s_crc32 rc=%u ms=%.4f chk=0x%08x iters=%d\n",
           kname, src_crc, (double)(t1 - t0) / 1e6, src_crc, iters);
#elif LZ4_BENCH_MODE == 1
    for (int it = 0; it < WARMUP; ++it) {
      sink ^= sfi_res(lz4_sfi_compress((uint64_t)(uintptr_t)&vm, FUEL, SRC_OFF, N,
                                       COMP_OFF, DST_CAP));
    }
    uint64_t t0 = now_ns();
    for (int it = 0; it < iters; ++it) {
      sink ^= sfi_res(lz4_sfi_compress((uint64_t)(uintptr_t)&vm, FUEL, SRC_OFF, N,
                                       COMP_OFF, DST_CAP));
    }
    uint64_t t1 = now_ns();
    printf("case=%s_compress rc=%u ms=%.4f chk=0x%08x iters=%d\n",
           kname, clen, (double)(t1 - t0) / 1e6, comp_crc, iters);

    for (int it = 0; it < WARMUP; ++it) {
      sink ^= sfi_res(lz4_sfi_decompress((uint64_t)(uintptr_t)&vm, FUEL, COMP_OFF,
                                         clen, DEC_OFF, N));
    }
    t0 = now_ns();
    for (int it = 0; it < iters; ++it) {
      sink ^= sfi_res(lz4_sfi_decompress((uint64_t)(uintptr_t)&vm, FUEL, COMP_OFF,
                                         clen, DEC_OFF, N));
    }
    t1 = now_ns();
    printf("case=%s_decompress rc=%u ms=%.4f chk=0x%08x iters=%d\n",
           kname, dlen, (double)(t1 - t0) / 1e6, src_crc, iters);

    for (int it = 0; it < WARMUP; ++it) {
      sink ^= sfi_res(lz4_sfi_crc32((uint64_t)(uintptr_t)&vm, FUEL, SRC_OFF, N));
    }
    t0 = now_ns();
    for (int it = 0; it < iters; ++it) {
      sink ^= sfi_res(lz4_sfi_crc32((uint64_t)(uintptr_t)&vm, FUEL, SRC_OFF, N));
    }
    t1 = now_ns();
    printf("case=%s_crc32 rc=%u ms=%.4f chk=0x%08x iters=%d\n",
           kname, src_crc, (double)(t1 - t0) / 1e6, src_crc, iters);
#else
    for (int it = 0; it < WARMUP; ++it) {
      sink ^= native_lz4_compress_block(nat_src, N, nat_comp, DST_CAP);
    }
    uint64_t t0 = now_ns();
    for (int it = 0; it < iters; ++it) {
      sink ^= native_lz4_compress_block(nat_src, N, nat_comp, DST_CAP);
    }
    uint64_t t1 = now_ns();
    uint64_t t2 = now_ns();
    for (int it = 0; it < iters; ++it) {
      sink ^= sfi_res(lz4_sfi_compress((uint64_t)(uintptr_t)&vm, FUEL, SRC_OFF, N,
                                       COMP_OFF, DST_CAP));
    }
    uint64_t t3 = now_ns();
    printf("case=%s_compress native_ms=%.4f sfi_ms=%.4f ratio=%.3fx\n",
           kname, (double)(t1 - t0) / 1e6, (double)(t3 - t2) / 1e6,
           (double)(t3 - t2) / (double)(t1 - t0));
#endif
    (void)sink;
  }

#if LZ4_BENCH_MODE != 0
  if (verify_only) {
    run_sfi_adversarial_suite(&vm, wmem, guard_pre, guard_post, GUARD_N,
                              SRC_OFF, DEC_OFF, N, MEM_BYTES, FUEL);
    printf("ALL ADVERSARIAL SFI TRAP & HOST ISOLATION CHECKS PASSED\n");
  }
#endif

  free(nat_src);
  free(nat_comp);
  free(nat_dec);
  free(arena);
  return 0;
}
