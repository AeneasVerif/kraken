// =============================================================================
// Track 18 — Hardware-Root-of-Trust Cryptographic Primitives
//   1. Zbkc CLMUL/CLMULH 128x256 GF(2) Toeplitz Universal Hash PUF KDF
//      - Uses deterministic 32-byte PUF enrollment vector in .rodata (ZERO
//        uninitialized SRAM X reads -> 100% deterministic across RTL & GLS!)
//      - Computes K[w] = XOR_{v=0..7} (CLMULH(R[v], S[7+w-v]) ^ CLMUL(R[v], S[8+w-v]))
//        which is algebraically identical to GF(2) Toeplitz matrix-vector product
//        K_bit[i] = XOR_{j=0..255} (R_bit[j] & S_bit[256 + i - j]).
//   2. Real NIST SP 800-232 Ascon-AEAD128 (Ascon-128a: 320-bit state, 128-bit
//      key, 128-bit nonce, 128-bit rate, p^12 init/final, p^8 absorb/crypt)
//      - Bit-interleaved 32-bit even/odd half-word representation using RISC-V
//        Zbkb ZIP/UNZIP/PACK instructions + 1-cycle Zbb/Zbkb RORI & ANDN!
//      - Cold Flash resident (never placed in .text.hot; tiny stack footprint).
// =============================================================================
#ifndef T18_CRYPTO_H
#define T18_CRYPTO_H

#include "tv0bio.h"

// Deterministic 32-byte PUF enrollment vector (256 bits, stored in .rodata)
static const uint32_t T18_PUF_ENROLL[8] = {
  0x3A5C91E7u, 0xD4B28F03u, 0x71E94A2Du, 0x9C06F5B8u,
  0x5281C3E4u, 0xA73D609Fu, 0x1E4B82C5u, 0x8F63A912u
};

// Public 384-bit Toeplitz universal hash seed (12 x 32-bit words, .rodata)
static const uint32_t T18_TOEPLITZ_SEED[12] = {
  0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
  0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u,
  0x243F6A88u, 0x85A308D3u, 0x13198A2Eu, 0x03707344u
};

// Derive 128-bit hardware root key K[0..3] via Zbkc CLMUL/CLMULH Toeplitz hash
__attribute__((noinline))
static void t18_puf_toeplitz_kdf(uint32_t key_out[4]) {
  for (uint32_t w = 0u; w < 4u; w++) {
    uint32_t acc = 0u;
    for (uint32_t v = 0u; v < 8u; v++) {
      uint32_t r = T18_PUF_ENROLL[v];
      acc ^= rv_clmulh(r, T18_TOEPLITZ_SEED[7u + w - v]);
      acc ^= rv_clmul(r,  T18_TOEPLITZ_SEED[8u + w - v]);
    }
    key_out[w] = acc;
  }
}

typedef struct {
  uint32_t e[5]; // Even bits (0, 2, ..., 62) of x0..x4
  uint32_t o[5]; // Odd  bits (1, 3, ..., 63) of x0..x4
} AsconState;

static inline uint32_t t18_load_le32(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
         ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void t18_store_le32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFFu);
  p[1] = (uint8_t)((v >> 8) & 0xFFu);
  p[2] = (uint8_t)((v >> 16) & 0xFFu);
  p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline uint32_t ascon_ror32(uint32_t x, uint32_t n) {
  return (x >> n) | (x << (32u - n));
}

// Zbkb UNZIP+PACK: convert 64-bit word (hi:lo) -> bit-interleaved (even, odd)
static inline void ascon_to_eo(uint32_t lo, uint32_t hi, uint32_t *e, uint32_t *o) {
  uint32_t ulo = rv_unzip(lo);
  uint32_t uhi = rv_unzip(hi);
  *e = rv_pack(ulo, uhi);
  *o = rv_pack(ulo >> 16, uhi >> 16);
}

// Zbkb PACK+ZIP: convert bit-interleaved (even, odd) -> 64-bit word (hi:lo)
static inline void ascon_from_eo(uint32_t e, uint32_t o, uint32_t *lo, uint32_t *hi) {
  *lo = rv_zip(rv_pack(e, o));
  *hi = rv_zip(rv_pack(e >> 16, o >> 16));
}

static inline void ascon_sbox_half(uint32_t x[5]) {
  uint32_t x0 = x[0], x1 = x[1], x2 = x[2], x3 = x[3], x4 = x[4];
  x0 ^= x4; x4 ^= x3; x2 ^= x1;
  uint32_t t0 = (~x0) & x1;
  uint32_t t1 = (~x1) & x2;
  uint32_t t2 = (~x2) & x3;
  uint32_t t3 = (~x3) & x4;
  uint32_t t4 = (~x4) & x0;
  x0 ^= t1; x1 ^= t2; x2 ^= t3; x3 ^= t4; x4 ^= t0;
  x1 ^= x0; x0 ^= x4; x3 ^= x2; x2 = ~x2;
  x[0] = x0; x[1] = x1; x[2] = x2; x[3] = x3; x[4] = x4;
}

// Bit-interleaved Ascon-p[rounds] permutation (fits inside 512 B I$ during rounds!)
__attribute__((noinline))
static void ascon_perm(AsconState *st, uint32_t rounds) {
  uint32_t rc = 0xF0u - ((12u - rounds) * 0x0Fu);
  for (uint32_t r = 0u; r < rounds; r++) {
    uint32_t rcu = rv_unzip(rc);
    st->e[2] ^= (rcu & 0xFFFFu);
    st->o[2] ^= (rcu >> 16);
    rc -= 0x0Fu;

    ascon_sbox_half(st->e);
    ascon_sbox_half(st->o);

    uint32_t e, o;
    e = st->e[0]; o = st->o[0];
    st->e[0] = e ^ ascon_ror32(o, 9u)  ^ ascon_ror32(e, 14u);
    st->o[0] = o ^ ascon_ror32(e, 10u) ^ ascon_ror32(o, 14u);

    e = st->e[1]; o = st->o[1];
    st->e[1] = e ^ ascon_ror32(o, 30u) ^ ascon_ror32(o, 19u);
    st->o[1] = o ^ ascon_ror32(e, 31u) ^ ascon_ror32(e, 20u);

    e = st->e[2]; o = st->o[2];
    st->e[2] = e ^ o                   ^ ascon_ror32(e, 3u);
    st->o[2] = o ^ ascon_ror32(e, 1u)  ^ ascon_ror32(o, 3u);

    e = st->e[3]; o = st->o[3];
    st->e[3] = e ^ ascon_ror32(e, 5u)  ^ ascon_ror32(o, 8u);
    st->o[3] = o ^ ascon_ror32(o, 5u)  ^ ascon_ror32(e, 9u);

    e = st->e[4]; o = st->o[4];
    st->e[4] = e ^ ascon_ror32(o, 3u)  ^ ascon_ror32(o, 20u);
    st->o[4] = o ^ ascon_ror32(e, 4u)  ^ ascon_ror32(e, 21u);
  }
}

// Unified NIST SP 800-232 Ascon-AEAD128 (Ascon-128a) core:
//   decrypt == 0 -> encrypts in[0..msg_len-1] -> out, computes 16B tag_out
//   decrypt == 1 -> decrypts in[0..msg_len-1] -> out, computes 16B tag_out
__attribute__((noinline))
static void t18_ascon128a_core(const uint32_t key[4], const uint8_t nonce[16],
                               const uint8_t *ad, uint32_t ad_len,
                               const uint8_t *in, uint8_t *out, uint32_t msg_len,
                               uint8_t tag_out[16], int decrypt) {
  AsconState st;
  uint8_t blk[16];
  uint32_t ke0, ko0, ke1, ko1;

  // Initialization: S = IV || K || N, p^12, S[3..4] ^= K
  // NIST SP 800-232 Ascon-AEAD128 IV = 0x00001000808C0001
  ascon_to_eo(0x808C0001u, 0x00001000u, &st.e[0], &st.o[0]);
  ascon_to_eo(key[0], key[1], &ke0, &ko0);
  ascon_to_eo(key[2], key[3], &ke1, &ko1);
  st.e[1] = ke0; st.o[1] = ko0;
  st.e[2] = ke1; st.o[2] = ko1;
  ascon_to_eo(t18_load_le32(&nonce[0]),  t18_load_le32(&nonce[4]),  &st.e[3], &st.o[3]);
  ascon_to_eo(t18_load_le32(&nonce[8]),  t18_load_le32(&nonce[12]), &st.e[4], &st.o[4]);
  ascon_perm(&st, 12u);
  st.e[3] ^= ke0; st.o[3] ^= ko0;
  st.e[4] ^= ke1; st.o[4] ^= ko1;

  // Associated Data absorption (128-bit rate, p^8 per block)
  if (ad_len > 0u) {
    uint32_t off = 0u;
    while (off + 16u <= ad_len) {
      uint32_t e, o;
      ascon_to_eo(t18_load_le32(&ad[off]),      t18_load_le32(&ad[off + 4u]),  &e, &o);
      st.e[0] ^= e; st.o[0] ^= o;
      ascon_to_eo(t18_load_le32(&ad[off + 8u]), t18_load_le32(&ad[off + 12u]), &e, &o);
      st.e[1] ^= e; st.o[1] ^= o;
      ascon_perm(&st, 8u);
      off += 16u;
    }
    tv_memset(blk, 0u, 16u);
    uint32_t rem = ad_len - off;
    tv_memcpy(blk, &ad[off], rem);
    blk[rem] = 0x01u;
    uint32_t e, o;
    ascon_to_eo(t18_load_le32(&blk[0]), t18_load_le32(&blk[4]),  &e, &o);
    st.e[0] ^= e; st.o[0] ^= o;
    ascon_to_eo(t18_load_le32(&blk[8]), t18_load_le32(&blk[12]), &e, &o);
    st.e[1] ^= e; st.o[1] ^= o;
    ascon_perm(&st, 8u);
  }

  // Domain separation: S[4] ^= (1ULL << 63) -> bit 63 is MSB of odd lane o[4]
  st.o[4] ^= 0x80000000u;

  // Plaintext / Ciphertext processing (128-bit rate, p^8 after full blocks)
  uint32_t off = 0u;
  while (off + 16u <= msg_len) {
    uint32_t lo0, hi0, lo1, hi1;
    ascon_from_eo(st.e[0], st.o[0], &lo0, &hi0);
    ascon_from_eo(st.e[1], st.o[1], &lo1, &hi1);
    uint32_t i0 = t18_load_le32(&in[off]);
    uint32_t i1 = t18_load_le32(&in[off + 4u]);
    uint32_t i2 = t18_load_le32(&in[off + 8u]);
    uint32_t i3 = t18_load_le32(&in[off + 12u]);
    uint32_t o0 = lo0 ^ i0, o1 = hi0 ^ i1, o2 = lo1 ^ i2, o3 = hi1 ^ i3;
    t18_store_le32(&out[off],       o0);
    t18_store_le32(&out[off + 4u],  o1);
    t18_store_le32(&out[off + 8u],  o2);
    t18_store_le32(&out[off + 12u], o3);
    if (decrypt) {
      ascon_to_eo(i0, i1, &st.e[0], &st.o[0]);
      ascon_to_eo(i2, i3, &st.e[1], &st.o[1]);
    } else {
      ascon_to_eo(o0, o1, &st.e[0], &st.o[0]);
      ascon_to_eo(o2, o3, &st.e[1], &st.o[1]);
    }
    ascon_perm(&st, 8u);
    off += 16u;
  }

  // Final partial (or 0-byte) block + 0x01 pad (NO p^8 before finalization)
  {
    uint32_t lo0, hi0, lo1, hi1;
    ascon_from_eo(st.e[0], st.o[0], &lo0, &hi0);
    ascon_from_eo(st.e[1], st.o[1], &lo1, &hi1);
    t18_store_le32(&blk[0],  lo0);
    t18_store_le32(&blk[4],  hi0);
    t18_store_le32(&blk[8],  lo1);
    t18_store_le32(&blk[12], hi1);
    uint32_t rem = msg_len - off;
    for (uint32_t j = 0u; j < rem; j++) {
      uint8_t iv = in[off + j];
      uint8_t ov = blk[j] ^ iv;
      out[off + j] = ov;
      blk[j] = decrypt ? iv : ov;
    }
    blk[rem] ^= 0x01u;
    ascon_to_eo(t18_load_le32(&blk[0]), t18_load_le32(&blk[4]),  &st.e[0], &st.o[0]);
    ascon_to_eo(t18_load_le32(&blk[8]), t18_load_le32(&blk[12]), &st.e[1], &st.o[1]);
  }

  // Finalization: S[2..3] ^= K, p^12, T = S[3..4] ^ K
  st.e[2] ^= ke0; st.o[2] ^= ko0;
  st.e[3] ^= ke1; st.o[3] ^= ko1;
  ascon_perm(&st, 12u);
  {
    uint32_t t0, t1, t2, t3;
    ascon_from_eo(st.e[3] ^ ke0, st.o[3] ^ ko0, &t0, &t1);
    ascon_from_eo(st.e[4] ^ ke1, st.o[4] ^ ko1, &t2, &t3);
    t18_store_le32(&tag_out[0],  t0);
    t18_store_le32(&tag_out[4],  t1);
    t18_store_le32(&tag_out[8],  t2);
    t18_store_le32(&tag_out[12], t3);
  }
}

static inline void t18_ascon128a_encrypt(const uint32_t key[4], const uint8_t nonce[16],
                                         const uint8_t *ad, uint32_t ad_len,
                                         const uint8_t *pt, uint8_t *ct, uint32_t pt_len,
                                         uint8_t tag[16]) {
  t18_ascon128a_core(key, nonce, ad, ad_len, pt, ct, pt_len, tag, 0);
}

// Constant-time authenticated decryption; zeroes pt on tag mismatch and returns -1.
static inline int t18_ascon128a_decrypt(const uint32_t key[4], const uint8_t nonce[16],
                                        const uint8_t *ad, uint32_t ad_len,
                                        const uint8_t *ct, uint8_t *pt, uint32_t ct_len,
                                        const uint8_t rx_tag[16]) {
  uint8_t calc_tag[16];
  t18_ascon128a_core(key, nonce, ad, ad_len, ct, pt, ct_len, calc_tag, 1);
  uint32_t diff = 0u;
  for (uint32_t i = 0u; i < 16u; i++) {
    diff |= (uint32_t)(calc_tag[i] ^ rx_tag[i]);
  }
  if (diff != 0u) {
    tv_memset(pt, 0u, ct_len);
    return -1;
  }
  return 0;
}

#endif // T18_CRYPTO_H
