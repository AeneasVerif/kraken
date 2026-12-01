/* Standalone C microbenchmark comparing in-kernel Nat limb copy on BOTH
 * x86-64 (64-bit GMP mp_limb_t) and AArch64/macOS (32-bit non-GMP mpn_digit)
 * against lean_string_cstr hex & 7-bit base128 decoders (64 B .. 400 KiB).
 * Build & run: cc -O3 portable_limb_bench.c -o /tmp/limb_bench && /tmp/limb_bench
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint8_t hexval(uint8_t c) {
    if (c >= '0' && c <= '9') return (uint8_t)(c - '0');
    if (c >= 'a' && c <= 'f') return (uint8_t)(c - 'a' + 10);
    return 0;
}

static void decode_hex(const uint8_t *src, uint8_t *dst, size_t n) {
    for (size_t i = 0; i < n; i++) {
        dst[i] = (uint8_t)((hexval(src[2 * i]) << 4) | hexval(src[2 * i + 1]));
    }
}

static void decode_base128(const uint8_t *src, size_t src_len, uint8_t *dst, size_t n) {
    uint32_t acc = 0;
    unsigned bits = 0;
    size_t j = 0;
    for (size_t i = 0; i < src_len && j < n; i++) {
        acc |= ((uint32_t)(src[i] & 0x7fu)) << bits;
        bits += 7;
        if (bits >= 8) {
            dst[j++] = (uint8_t)(acc & 0xffu);
            acc >>= 8;
            bits -= 8;
        }
    }
}

int main(void) {
    const size_t sizes[4] = {64, 4096, 65536, 409600};
    printf("SIZE_B   | gmp64_us | mpn32_us | c_hex_us | c_b128_us\n");
    for (int s = 0; s < 4; s++) {
        size_t n = sizes[s];
        int iters = (n <= 4096) ? 20000 : (n <= 65536) ? 2000 : 500;
        uint8_t *orig = (uint8_t *)malloc(n + 16);
        uint8_t *dst = (uint8_t *)malloc(n + 16);
        for (size_t i = 0; i < n; i++) orig[i] = (uint8_t)((i * 131 + 17) & 0xff);

        uint64_t *limbs64 = (uint64_t *)calloc((n + 8) / 8 + 1, sizeof(uint64_t));
        memcpy(limbs64, orig, n);
        ((uint8_t *)limbs64)[n] = 1;
        volatile uint8_t sink = 0;
        uint64_t t0 = now_ns();
        for (int it = 0; it < iters; it++) {
            memcpy(dst, limbs64, n);
            sink ^= dst[it & (n - 1)];
        }
        uint64_t t1 = now_ns();

        uint32_t *limbs32 = (uint32_t *)calloc((n + 4) / 4 + 1, sizeof(uint32_t));
        memcpy(limbs32, orig, n);
        ((uint8_t *)limbs32)[n] = 1;
        uint64_t t2 = now_ns();
        for (int it = 0; it < iters; it++) {
            memcpy(dst, limbs32, n);
            sink ^= dst[it & (n - 1)];
        }
        uint64_t t3 = now_ns();

        uint8_t *hex = (uint8_t *)malloc(2 * n);
        static const char hx[] = "0123456789abcdef";
        for (size_t i = 0; i < n; i++) {
            hex[2 * i] = (uint8_t)hx[orig[i] >> 4];
            hex[2 * i + 1] = (uint8_t)hx[orig[i] & 0xf];
        }
        uint64_t t4 = now_ns();
        for (int it = 0; it < iters; it++) {
            decode_hex(hex, dst, n);
            sink ^= dst[it & (n - 1)];
        }
        uint64_t t5 = now_ns();

        uint8_t *b128 = (uint8_t *)malloc((n * 8 + 6) / 7 + 4);
        uint32_t acc = 0; unsigned bits = 0; size_t k = 0;
        for (size_t i = 0; i < n; i++) {
            acc |= ((uint32_t)orig[i]) << bits;
            bits += 8;
            while (bits >= 7) { b128[k++] = (uint8_t)(acc & 0x7fu); acc >>= 7; bits -= 7; }
        }
        if (bits > 0) b128[k++] = (uint8_t)(acc & 0x7fu);
        uint64_t t6 = now_ns();
        for (int it = 0; it < iters; it++) {
            decode_base128(b128, k, dst, n);
            sink ^= dst[it & (n - 1)];
        }
        uint64_t t7 = now_ns();

        printf("%8zu | %8.2f | %8.2f | %8.2f | %9.2f (chk=%u)\n",
               n,
               (double)(t1 - t0) / (iters * 1000.0),
               (double)(t3 - t2) / (iters * 1000.0),
               (double)(t5 - t4) / (iters * 1000.0),
               (double)(t7 - t6) / (iters * 1000.0),
               (unsigned)sink);
        free(orig); free(dst); free(limbs64); free(limbs32); free(hex); free(b128);
    }
    return 0;
}
