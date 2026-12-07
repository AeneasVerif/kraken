/*
 * Freestanding, acyclic C11 LZ4 block compressor, decompressor, CRC32, and
 * unchecked adversarial decoder for WebAssembly SFI verification & benchmarking.
 *
 * Zero libc / WASI dependencies. Compiles cleanly to both:
 *   1. wasm32-unknown-unknown (-O2 -nostdlib -mno-simd128 -mbulk-memory)
 *   2. Native x86-64 baseline (-O3 -DLZ4_NATIVE_C)
 */

#include <stddef.h>
#include <stdint.h>

#define LZ4_HASH_BITS 12u
#define LZ4_HASH_SIZE (1u << LZ4_HASH_BITS)
#define LZ4_MIN_MATCH 4u
#define LZ4_MF_LIMIT  12u
#define LZ4_LAST_LITS 5u
#define LZ4_MAX_DIST  65535u
#define LZ4_ERR       0xFFFFFFFFu

#ifndef LZ4_NATIVE_C
void *memcpy(void *dst, const void *src, size_t n) {
  uint8_t *d = (uint8_t *)dst;
  const uint8_t *s = (const uint8_t *)src;
  for (size_t i = 0; i < n; ++i) d[i] = s[i];
  return dst;
}

void *memset(void *dst, int c, size_t n) {
  uint8_t *d = (uint8_t *)dst;
  uint8_t v = (uint8_t)c;
  for (size_t i = 0; i < n; ++i) d[i] = v;
  return dst;
}
#endif

static inline uint32_t lz4_rd32(const uint8_t *p) {
  uint32_t v;
  __builtin_memcpy(&v, p, 4);
  return v;
}

static inline uint64_t lz4_rd64(const uint8_t *p) {
  uint64_t v;
  __builtin_memcpy(&v, p, 8);
  return v;
}

static inline void lz4_wr64(uint8_t *p, uint64_t v) {
  __builtin_memcpy(p, &v, 8);
}

static inline uint32_t lz4_hash4(uint32_t v) {
  return (v * 2654435761u) >> (32u - LZ4_HASH_BITS);
}

static inline void lz4_copy_fast(uint8_t *dst, const uint8_t *src, uint32_t len) {
  uint32_t i = 0u;
  while (i + 8u <= len) {
    lz4_wr64(dst + i, lz4_rd64(src + i));
    i += 8u;
  }
  while (i < len) {
    dst[i] = src[i];
    i += 1u;
  }
}

static uint8_t *lz4_emit_len(uint8_t *op, const uint8_t *dst_end, uint32_t rem) {
  while (rem >= 255u) {
    if (op >= dst_end) return NULL;
    *op++ = 255u;
    rem -= 255u;
  }
  if (op >= dst_end) return NULL;
  *op++ = (uint8_t)rem;
  return op;
}

static uint32_t lz4_compress_core(const uint8_t *src, uint32_t src_len,
                                  uint8_t *dst, uint32_t dst_cap) {
  if (src_len == 0u) return 0u;
  if (src_len > 0x7E000000u || dst_cap > 0x7E000000u) return LZ4_ERR;

  uint32_t ht[LZ4_HASH_SIZE];
  for (uint32_t i = 0u; i < LZ4_HASH_SIZE; i += 2u) {
    lz4_wr64((uint8_t *)&ht[i], 0ULL);
  }

  const uint8_t *ip = src;
  const uint8_t *anchor = src;
  const uint8_t *const src_end = src + src_len;
  const uint8_t *const match_limit = src_end - LZ4_LAST_LITS;
  uint8_t *op = dst;
  const uint8_t *const dst_end = dst + dst_cap;

  if (src_len >= LZ4_MF_LIMIT + 1u) {
    const uint8_t *const mf_limit = src_end - LZ4_MF_LIMIT;
    ht[lz4_hash4(lz4_rd32(ip))] = 1u;
    ip += 1u;

    while (ip <= mf_limit) {
      const uint8_t *ref = NULL;
      uint32_t step = 1u;
      uint32_t search_ctr = (1u << 6);

      for (;;) {
        const uint8_t *next_ip = ip + step;
        step = search_ctr >> 6;
        search_ctr += 1u;
        if (ip > mf_limit) goto emit_last_literals;

        uint32_t seq = lz4_rd32(ip);
        uint32_t h = lz4_hash4(seq);
        uint32_t ref_idx = ht[h];
        ht[h] = (uint32_t)(ip - src) + 1u;

        if (ref_idx != 0u) {
          ref = src + (ref_idx - 1u);
          uint32_t dist = (uint32_t)(ip - ref);
          if (dist <= LZ4_MAX_DIST && lz4_rd32(ref) == seq) {
            break;
          }
        }
        ip = next_ip;
      }

      while (ip > anchor && ref > src && ip[-1] == ref[-1]) {
        ip -= 1u;
        ref -= 1u;
      }

      {
        uint32_t lit_len = (uint32_t)(ip - anchor);
        if (op >= dst_end) return LZ4_ERR;
        uint8_t *token = op++;
        if (lit_len >= 15u) {
          *token = (uint8_t)(15u << 4);
          op = lz4_emit_len(op, dst_end, lit_len - 15u);
          if (op == NULL) return LZ4_ERR;
        } else {
          *token = (uint8_t)(lit_len << 4);
        }
        if (lit_len > (uint32_t)(dst_end - op)) return LZ4_ERR;
        lz4_copy_fast(op, anchor, lit_len);
        op += lit_len;

        for (;;) {
          if ((uint32_t)(dst_end - op) < 2u) return LZ4_ERR;
          uint32_t dist = (uint32_t)(ip - ref);
          op[0] = (uint8_t)(dist & 0xFFu);
          op[1] = (uint8_t)((dist >> 8) & 0xFFu);
          op += 2u;

          ip += LZ4_MIN_MATCH;
          ref += LZ4_MIN_MATCH;
          const uint8_t *const start_m = ip;
          while (ip + 8u <= match_limit) {
            uint64_t diff = lz4_rd64(ip) ^ lz4_rd64(ref);
            if (diff != 0ULL) {
              ip += (uint32_t)(__builtin_ctzll(diff) >> 3);
              goto match_len_done;
            }
            ip += 8u;
            ref += 8u;
          }
          while (ip < match_limit && *ip == *ref) {
            ip += 1u;
            ref += 1u;
          }
        match_len_done:;
          uint32_t mlen = (uint32_t)(ip - start_m);
          if (mlen >= 15u) {
            *token |= 15u;
            op = lz4_emit_len(op, dst_end, mlen - 15u);
            if (op == NULL) return LZ4_ERR;
          } else {
            *token |= (uint8_t)mlen;
          }
          anchor = ip;
          if (ip > mf_limit) goto emit_last_literals;

          ht[lz4_hash4(lz4_rd32(ip - 2u))] = (uint32_t)((ip - 2u) - src) + 1u;

          uint32_t seq = lz4_rd32(ip);
          uint32_t h = lz4_hash4(seq);
          uint32_t ref_idx = ht[h];
          ht[h] = (uint32_t)(ip - src) + 1u;
          if (ref_idx == 0u) break;
          ref = src + (ref_idx - 1u);
          uint32_t ndist = (uint32_t)(ip - ref);
          if (ndist > LZ4_MAX_DIST || lz4_rd32(ref) != seq) break;

          if (op >= dst_end) return LZ4_ERR;
          token = op++;
          *token = 0u;
        }
        anchor = ip;
        ip += 1u;
      }
    }
  }

emit_last_literals:;
  uint32_t last_lits = (uint32_t)(src_end - anchor);
  if (op >= dst_end) return LZ4_ERR;
  uint8_t *token = op++;
  if (last_lits >= 15u) {
    *token = (uint8_t)(15u << 4);
    op = lz4_emit_len(op, dst_end, last_lits - 15u);
    if (op == NULL) return LZ4_ERR;
  } else {
    *token = (uint8_t)(last_lits << 4);
  }
  if (last_lits > (uint32_t)(dst_end - op)) return LZ4_ERR;
  lz4_copy_fast(op, anchor, last_lits);
  op += last_lits;
  return (uint32_t)(op - dst);
}

static uint32_t lz4_decompress_core(const uint8_t *src, uint32_t src_len,
                                    uint8_t *dst, uint32_t dst_cap) {
  if (src_len == 0u) return 0u;
  if (src_len > 0x7E000000u || dst_cap > 0x7E000000u) return LZ4_ERR;

  const uint8_t *ip = src;
  const uint8_t *const src_end = src + src_len;
  uint8_t *op = dst;
  const uint8_t *const dst_end = dst + dst_cap;

  while (ip < src_end) {
    uint32_t token = *ip++;
    uint32_t lit_len = token >> 4;
    if (lit_len == 15u) {
      uint32_t s;
      do {
        if (ip >= src_end) return LZ4_ERR;
        s = *ip++;
        if (lit_len > 0x7E000000u - s) return LZ4_ERR;
        lit_len += s;
      } while (s == 255u);
    }
    if (lit_len > (uint32_t)(src_end - ip) || lit_len > (uint32_t)(dst_end - op)) {
      return LZ4_ERR;
    }
    lz4_copy_fast(op, ip, lit_len);
    ip += lit_len;
    op += lit_len;
    if (ip == src_end) break;

    if ((uint32_t)(src_end - ip) < 2u) return LZ4_ERR;
    uint32_t offset = (uint32_t)ip[0] | ((uint32_t)ip[1] << 8);
    ip += 2u;
    if (offset == 0u || offset > (uint32_t)(op - dst)) return LZ4_ERR;

    uint32_t match_len = (token & 0x0Fu) + LZ4_MIN_MATCH;
    if ((token & 0x0Fu) == 15u) {
      uint32_t s;
      do {
        if (ip >= src_end) return LZ4_ERR;
        s = *ip++;
        if (match_len > 0x7E000000u - s) return LZ4_ERR;
        match_len += s;
      } while (s == 255u);
    }
    if (match_len > (uint32_t)(dst_end - op)) return LZ4_ERR;

    const uint8_t *match = op - offset;
    if (offset >= 8u) {
      lz4_copy_fast(op, match, match_len);
    } else {
      for (uint32_t k = 0u; k < match_len; k += 1u) {
        op[k] = match[k];
      }
    }
    op += match_len;
  }
  return (uint32_t)(op - dst);
}

static uint32_t lz4_decompress_hostile_core(const uint8_t *src, uint32_t src_len,
                                            uint8_t *dst, uint32_t dst_cap) {
  (void)dst_cap;
  const uint8_t *ip = src;
  const uint8_t *const src_end = src + src_len;
  uint8_t *op = dst;

  while (ip < src_end) {
    uint32_t token = *ip++;
    uint32_t lit_len = token >> 4;
    if (lit_len == 15u) {
      uint32_t s;
      do {
        s = *ip++;
        lit_len += s;
      } while (s == 255u);
    }
    for (uint32_t k = 0u; k < lit_len; k += 1u) {
      op[k] = ip[k];
    }
    ip += lit_len;
    op += lit_len;
    if (ip >= src_end) break;

    uint32_t offset = (uint32_t)ip[0] | ((uint32_t)ip[1] << 8);
    ip += 2u;
    uint32_t match_len = (token & 0x0Fu) + LZ4_MIN_MATCH;
    if ((token & 0x0Fu) == 15u) {
      uint32_t s;
      do {
        s = *ip++;
        match_len += s;
      } while (s == 255u);
    }
    const uint8_t *match = op - offset;
    for (uint32_t k = 0u; k < match_len; k += 1u) {
      op[k] = match[k];
    }
    op += match_len;
  }
  return (uint32_t)(op - dst);
}

static inline uint32_t crc32_step(uint32_t crc) {
  return (crc >> 1) ^ (0xEDB88320u & (uint32_t)(-(int32_t)(crc & 1u)));
}

static uint32_t lz4_crc32_core(const uint8_t *buf, uint32_t len) {
  uint32_t crc = 0xFFFFFFFFu;
  for (uint32_t i = 0u; i < len; i += 1u) {
    crc ^= (uint32_t)buf[i];
    crc = crc32_step(crc);
    crc = crc32_step(crc);
    crc = crc32_step(crc);
    crc = crc32_step(crc);
    crc = crc32_step(crc);
    crc = crc32_step(crc);
    crc = crc32_step(crc);
    crc = crc32_step(crc);
  }
  return ~crc;
}

#ifdef LZ4_NATIVE_C

uint32_t native_lz4_compress_block(const uint8_t *src, uint32_t src_len,
                                   uint8_t *dst, uint32_t dst_cap) {
  return lz4_compress_core(src, src_len, dst, dst_cap);
}

uint32_t native_lz4_decompress_block(const uint8_t *src, uint32_t src_len,
                                     uint8_t *dst, uint32_t dst_cap) {
  return lz4_decompress_core(src, src_len, dst, dst_cap);
}

uint32_t native_lz4_decompress_hostile(const uint8_t *src, uint32_t src_len,
                                       uint8_t *dst, uint32_t dst_cap) {
  return lz4_decompress_hostile_core(src, src_len, dst, dst_cap);
}

uint32_t native_lz4_crc32(const uint8_t *buf, uint32_t len) {
  return lz4_crc32_core(buf, len);
}

uint32_t native_lz4_roundtrip_check(const uint8_t *src, uint32_t src_len,
                                    uint8_t *tmp, uint32_t tmp_cap) {
  uint32_t half = tmp_cap >> 1;
  uint32_t clen = native_lz4_compress_block(src, src_len, tmp, half);
  if (clen == LZ4_ERR) return LZ4_ERR;
  uint32_t dlen = native_lz4_decompress_block(tmp, clen, tmp + half, half);
  if (dlen != src_len) return LZ4_ERR;
  uint32_t c0 = native_lz4_crc32(src, src_len);
  uint32_t c1 = native_lz4_crc32(tmp + half, dlen);
  if (c0 != c1) return LZ4_ERR;
  return clen;
}

#else

__attribute__((noinline))
uint32_t lz4_compress_block(uint32_t src_off, uint32_t src_len,
                            uint32_t dst_off, uint32_t dst_cap) {
  return lz4_compress_core((const uint8_t *)(uintptr_t)src_off, src_len,
                           (uint8_t *)(uintptr_t)dst_off, dst_cap);
}

__attribute__((noinline))
uint32_t lz4_decompress_block(uint32_t src_off, uint32_t src_len,
                              uint32_t dst_off, uint32_t dst_cap) {
  return lz4_decompress_core((const uint8_t *)(uintptr_t)src_off, src_len,
                             (uint8_t *)(uintptr_t)dst_off, dst_cap);
}

__attribute__((noinline))
uint32_t lz4_decompress_hostile(uint32_t src_off, uint32_t src_len,
                                uint32_t dst_off, uint32_t dst_cap) {
  return lz4_decompress_hostile_core((const uint8_t *)(uintptr_t)src_off, src_len,
                                     (uint8_t *)(uintptr_t)dst_off, dst_cap);
}

__attribute__((noinline))
uint32_t lz4_crc32(uint32_t buf_off, uint32_t len) {
  return lz4_crc32_core((const uint8_t *)(uintptr_t)buf_off, len);
}

uint32_t lz4_roundtrip_check(uint32_t src_off, uint32_t src_len,
                             uint32_t tmp_off, uint32_t tmp_cap) {
  uint32_t half = tmp_cap >> 1;
  uint32_t clen = lz4_compress_block(src_off, src_len, tmp_off, half);
  if (clen == LZ4_ERR) return LZ4_ERR;
  uint32_t dlen = lz4_decompress_block(tmp_off, clen, tmp_off + half, half);
  if (dlen != src_len) return LZ4_ERR;
  uint32_t c0 = lz4_crc32(src_off, src_len);
  uint32_t c1 = lz4_crc32(tmp_off + half, dlen);
  if (c0 != c1) return LZ4_ERR;
  return clen;
}

#endif
