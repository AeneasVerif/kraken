/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab

/-!
# Upstream BoringSSL FIPS 203 ML-KEM-768 & `X25519MLKEM768` (`Src.Crypto.Fipsmodule.MlKem.MlKem`)

Mirrors upstream `crypto/fipsmodule/mlkem/mlkem.cc.inc`, `include/openssl/mlkem.h`, and
`ssl/ssl_key_share.cc:X25519MLKEM768KeyShare` (`38` C++0 functions + `.rodata` NTT root tables
`k_mlkem_ntt_roots`, `k_mlkem_inv_ntt_roots`, `k_mlkem_mod_roots`), 100% DOIT-safe (`0` div/rem,
`0` heap), exact LP64 ABI parity (`sizeof(BSSL_MLKEM768_PUB) == 6208`,
`sizeof(BSSL_MLKEM768_PRIV) == 7776`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem

open LeanQbe.T

public section

cpp0_header! "bssl_mlkem.hpp" "
#ifndef BSSL_MLKEM_HPP
#define BSSL_MLKEM_HPP
#include \"bssl_keccak.hpp\"

static constexpr size_t BSSL_MLKEM_DEGREE = 256ULL;
static constexpr size_t BSSL_MLKEM768_RANK = 3ULL;
static constexpr u16 BSSL_MLKEM_PRIME = 3329u;
static constexpr u16 BSSL_MLKEM_HALF_PRIME = 1664u;
static constexpr u16 BSSL_MLKEM_INV_DEGREE = 3303u;
static constexpr u64 BSSL_MLKEM_BARRETT_MULT = 1290167ULL;

static constexpr size_t BSSL_MLKEM_SEED_BYTES = 64ULL;
static constexpr size_t BSSL_MLKEM_ENTROPY_BYTES = 32ULL;
static constexpr size_t BSSL_MLKEM_SHARED_SECRET_BYTES = 32ULL;
static constexpr size_t BSSL_MLKEM768_PUBLIC_KEY_BYTES = 1184ULL;
static constexpr size_t BSSL_MLKEM768_CIPHERTEXT_BYTES = 1088ULL;
static constexpr size_t BSSL_X25519_MLKEM768_CLIENT_SHARE_BYTES = 1216ULL;
static constexpr size_t BSSL_X25519_MLKEM768_SERVER_SHARE_BYTES = 1120ULL;
static constexpr size_t BSSL_X25519_MLKEM768_SHARED_BYTES = 64ULL;

struct BSSL_MLKEM_SCALAR {
  u16 c[256];
};

struct BSSL_MLKEM768_VEC {
  BSSL_MLKEM_SCALAR v[3];
};

struct BSSL_MLKEM768_MAT {
  BSSL_MLKEM_SCALAR v[3][3];
};

struct BSSL_MLKEM768_MULCACHE {
  u16 c[3][128];
};

struct BSSL_MLKEM768_PUB {
  BSSL_MLKEM768_VEC t;
  u8 rho[32];
  u8 public_key_hash[32];
  BSSL_MLKEM768_MAT m;
};

struct BSSL_MLKEM768_PRIV {
  BSSL_MLKEM768_PUB pub;
  BSSL_MLKEM768_VEC s;
  u8 fo_failure_secret[32];
};

struct BSSL_X25519_MLKEM768_PRIV {
  BSSL_MLKEM768_PRIV mlkem_priv;
  u8 x25519_priv[32];
};

#endif
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_mlkem "
#include \"bssl_mlkem.hpp\"

static_assert(sizeof(BSSL_MLKEM_SCALAR) == 512ULL, \"BSSL_MLKEM_SCALAR\");
static_assert(sizeof(BSSL_MLKEM768_VEC) == 1536ULL, \"BSSL_MLKEM768_VEC\");
static_assert(sizeof(BSSL_MLKEM768_MAT) == 4608ULL, \"BSSL_MLKEM768_MAT\");
static_assert(sizeof(BSSL_MLKEM768_MULCACHE) == 768ULL, \"BSSL_MLKEM768_MULCACHE\");
static_assert(sizeof(BSSL_MLKEM768_PUB) == 6208ULL, \"MLKEM768_public_key ABI parity\");
static_assert(offsetof(BSSL_MLKEM768_PUB, rho) == 1536ULL, \"PUB.rho\");
static_assert(offsetof(BSSL_MLKEM768_PUB, public_key_hash) == 1568ULL, \"PUB.pk_hash\");
static_assert(offsetof(BSSL_MLKEM768_PUB, m) == 1600ULL, \"PUB.m\");
static_assert(sizeof(BSSL_MLKEM768_PRIV) == 7776ULL, \"MLKEM768_private_key ABI parity\");
static_assert(offsetof(BSSL_MLKEM768_PRIV, s) == 6208ULL, \"PRIV.s\");
static_assert(offsetof(BSSL_MLKEM768_PRIV, fo_failure_secret) == 7744ULL, \"PRIV.fo\");
static_assert(sizeof(BSSL_X25519_MLKEM768_PRIV) == 7808ULL, \"X25519_MLKEM768_PRIV\");

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
i32 bssl_keccak_init(BSSL_KECCAK_CTX *ctx, u32 config);
i32 bssl_keccak_absorb(BSSL_KECCAK_CTX *ctx, const u8 *in, size_t in_len);
i32 bssl_keccak_squeeze(BSSL_KECCAK_CTX *ctx, u8 *out, size_t out_len);
i32 bssl_keccak_oneshot(u8 *out, size_t out_len, const u8 *in, size_t in_len, u32 config);
void X25519_public_from_private(u8 *out_pub, const u8 *priv);
u64 X25519(u8 *out_shared, const u8 *priv, const u8 *peer);
}

static const u16 k_mlkem_ntt_roots[128] = {
    1u,    1729u, 2580u, 3289u, 2642u, 630u,  1897u, 848u,  1062u, 1919u, 193u,  797u,
    2786u, 3260u, 569u,  1746u, 296u,  2447u, 1339u, 1476u, 3046u, 56u,   2240u, 1333u,
    1426u, 2094u, 535u,  2882u, 2393u, 2879u, 1974u, 821u,  289u,  331u,  3253u, 1756u,
    1197u, 2304u, 2277u, 2055u, 650u,  1977u, 2513u, 632u,  2865u, 33u,   1320u, 1915u,
    2319u, 1435u, 807u,  452u,  1438u, 2868u, 1534u, 2402u, 2647u, 2617u, 1481u, 648u,
    2474u, 3110u, 1227u, 910u,  17u,   2761u, 583u,  2649u, 1637u, 723u,  2288u, 1100u,
    1409u, 2662u, 3281u, 233u,  756u,  2156u, 3015u, 3050u, 1703u, 1651u, 2789u, 1789u,
    1847u, 952u,  1461u, 2687u, 939u,  2308u, 2437u, 2388u, 733u,  2337u, 268u,  641u,
    1584u, 2298u, 2037u, 3220u, 375u,  2549u, 2090u, 1645u, 1063u, 319u,  2773u, 757u,
    2099u, 561u,  2466u, 2594u, 2804u, 1092u, 403u,  1026u, 1143u, 2150u, 2775u, 886u,
    1722u, 1212u, 1874u, 1029u, 2110u, 2935u, 885u,  2154u,
};

static const u16 k_mlkem_inv_ntt_roots[128] = {
    1u,    1600u, 40u,   749u,  2481u, 1432u, 2699u, 687u,  1583u, 2760u, 69u,   543u,
    2532u, 3136u, 1410u, 2267u, 2508u, 1355u, 450u,  936u,  447u,  2794u, 1235u, 1903u,
    1996u, 1089u, 3273u, 283u,  1853u, 1990u, 882u,  3033u, 2419u, 2102u, 219u,  855u,
    2681u, 1848u, 712u,  682u,  927u,  1795u, 461u,  1891u, 2877u, 2522u, 1894u, 1010u,
    1414u, 2009u, 3296u, 464u,  2697u, 816u,  1352u, 2679u, 1274u, 1052u, 1025u, 2132u,
    1573u, 76u,   2998u, 3040u, 1175u, 2444u, 394u,  1219u, 2300u, 1455u, 2117u, 1607u,
    2443u, 554u,  1179u, 2186u, 2303u, 2926u, 2237u, 525u,  735u,  863u,  2768u, 1230u,
    2572u, 556u,  3010u, 2266u, 1684u, 1239u, 780u,  2954u, 109u,  1292u, 1031u, 1745u,
    2688u, 3061u, 992u,  2596u, 941u,  892u,  1021u, 2390u, 642u,  1868u, 2377u, 1482u,
    1540u, 540u,  1678u, 1626u, 279u,  314u,  1173u, 2573u, 3096u, 48u,   667u,  1920u,
    2229u, 1041u, 2606u, 1692u, 680u,  2746u, 568u,  3312u,
};

static const u16 k_mlkem_mod_roots[128] = {
    17u,   3312u, 2761u, 568u,  583u,  2746u, 2649u, 680u,  1637u, 1692u, 723u,  2606u,
    2288u, 1041u, 1100u, 2229u, 1409u, 1920u, 2662u, 667u,  3281u, 48u,   233u,  3096u,
    756u,  2573u, 2156u, 1173u, 3015u, 314u,  3050u, 279u,  1703u, 1626u, 1651u, 1678u,
    2789u, 540u,  1789u, 1540u, 1847u, 1482u, 952u,  2377u, 1461u, 1868u, 2687u, 642u,
    939u,  2390u, 2308u, 1021u, 2437u, 892u,  2388u, 941u,  733u,  2596u, 2337u, 992u,
    268u,  3061u, 641u,  2688u, 1584u, 1745u, 2298u, 1031u, 2037u, 1292u, 3220u, 109u,
    375u,  2954u, 2549u, 780u,  2090u, 1239u, 1645u, 1684u, 1063u, 2266u, 319u,  3010u,
    2773u, 556u,  757u,  2572u, 2099u, 1230u, 561u,  2768u, 2466u, 863u,  2594u, 735u,
    2804u, 525u,  1092u, 2237u, 403u,  2926u, 1026u, 2303u, 1143u, 2186u, 2150u, 1179u,
    2775u, 554u,  886u,  2443u, 1722u, 1607u, 1212u, 2117u, 1874u, 1455u, 1029u, 2300u,
    2110u, 1219u, 2935u, 394u,  885u,  2444u, 2154u, 1175u,
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:CRYPTO_memcmp (L52-L67)
static u8 mlkem_ct_memeq_mask(const u8 *a, const u8 *b, size_t n) {
  u32 diff = 0u;
  for (size_t i = 0ULL; i < n; i++) {
    diff = diff | static_cast<u32>(a[i] ^ b[i]);
  }
  u32 is_zero = static_cast<u32>((static_cast<u64>(diff) - 1ULL) >> 63);
  return static_cast<u8>(0u - is_zero);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/internal.h:constant_time_lt_w (L190-L220)
static u32 mlkem_ct_gt_u32(u32 a, u32 b) {
  return static_cast<u32>((static_cast<u64>(b) - static_cast<u64>(a)) >> 63);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :reduce_once (L212-L226)
static u16 mlkem_reduce_once(u16 x) {
  u16 sub = static_cast<u16>(x - BSSL_MLKEM_PRIME);
  u16 mask = static_cast<u16>(0u - (sub >> 15));
  return static_cast<u16>(sub + (mask & BSSL_MLKEM_PRIME));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :reduce_partial (L230-L235)
static u32 mlkem_reduce_partial(u32 x) {
  u64 prod = static_cast<u64>(x) * BSSL_MLKEM_BARRETT_MULT;
  u32 quot = static_cast<u32>(prod >> 32);
  return x - quot * static_cast<u32>(BSSL_MLKEM_PRIME);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :reduce (L239-L239)
static u16 mlkem_reduce(u32 x) {
  return mlkem_reduce_once(static_cast<u16>(mlkem_reduce_partial(x)));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_ntt (L247-L288)
static void mlkem_ntt_layer(BSSL_MLKEM_SCALAR *s, size_t step, size_t offset) {
  size_t k = 0ULL;
  for (size_t i = 0ULL; i < step; i++) {
    u32 step_root = static_cast<u32>(k_mlkem_ntt_roots[step + i]);
    for (size_t j = k; j < k + offset; j++) {
      u32 even = static_cast<u32>(s->c[j]);
      u32 odd = mlkem_reduce_partial(step_root * static_cast<u32>(s->c[j + offset]));
      s->c[j] = static_cast<u16>(even + odd);
      s->c[j + offset] = static_cast<u16>(even + 6658u - odd);
    }
    k = k + (offset << 1);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_ntt (L247-L288)
extern \"C\" void bssl_mlkem_scalar_ntt(BSSL_MLKEM_SCALAR *s) {
  mlkem_ntt_layer(s, 1ULL, 128ULL);
  mlkem_ntt_layer(s, 2ULL, 64ULL);
  mlkem_ntt_layer(s, 4ULL, 32ULL);
  mlkem_ntt_layer(s, 8ULL, 16ULL);
  mlkem_ntt_layer(s, 16ULL, 8ULL);
  mlkem_ntt_layer(s, 32ULL, 4ULL);
  mlkem_ntt_layer(s, 64ULL, 2ULL);
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i++) {
    s->c[i] = mlkem_reduce(static_cast<u32>(s->c[i]));
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_inverse_ntt (L304-L349)
static void mlkem_inv_ntt_layer(u32 *c, size_t step, size_t offset) {
  size_t k = 0ULL;
  for (size_t i = 0ULL; i < step; i++) {
    u32 step_root = static_cast<u32>(k_mlkem_inv_ntt_roots[step + i]);
    for (size_t j = k; j < k + offset; j++) {
      u32 even = c[j];
      u32 odd = c[j + offset];
      c[j] = odd + even;
      c[j + offset] = mlkem_reduce_partial(step_root * (426112u + even - odd));
    }
    k = k + (offset << 1);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_inverse_ntt (L304-L349)
extern \"C\" void bssl_mlkem_scalar_inverse_ntt(BSSL_MLKEM_SCALAR *s) {
  u32 c[256];
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i++) {
    c[i] = static_cast<u32>(s->c[i]);
  }
  mlkem_inv_ntt_layer(&c[0], 64ULL, 2ULL);
  mlkem_inv_ntt_layer(&c[0], 32ULL, 4ULL);
  mlkem_inv_ntt_layer(&c[0], 16ULL, 8ULL);
  mlkem_inv_ntt_layer(&c[0], 8ULL, 16ULL);
  mlkem_inv_ntt_layer(&c[0], 4ULL, 32ULL);
  mlkem_inv_ntt_layer(&c[0], 2ULL, 64ULL);
  mlkem_inv_ntt_layer(&c[0], 1ULL, 128ULL);
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i++) {
    s->c[i] = mlkem_reduce(c[i] * static_cast<u32>(BSSL_MLKEM_INV_DEGREE));
  }
  bssl_memzero_u8(reinterpret_cast<u8 *>(&c[0]), 1024ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_add (L358-L362)
static void mlkem_scalar_add(BSSL_MLKEM_SCALAR *lhs, const BSSL_MLKEM_SCALAR *rhs) {
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i++) {
    lhs->c[i] = mlkem_reduce_once(static_cast<u16>(lhs->c[i] + rhs->c[i]));
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_sub (L364-L368)
static void mlkem_scalar_sub(BSSL_MLKEM_SCALAR *lhs, const BSSL_MLKEM_SCALAR *rhs) {
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i++) {
    lhs->c[i] = mlkem_reduce_once(
        static_cast<u16>(lhs->c[i] + BSSL_MLKEM_PRIME - rhs->c[i]));
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :vector_mulcache_compute (L399-L411)
static void mlkem_vec_mulcache_compute(BSSL_MLKEM768_MULCACHE *out,
                                       const BSSL_MLKEM768_VEC *b) {
  for (size_t r = 0ULL; r < BSSL_MLKEM768_RANK; r++) {
    for (size_t i = 0ULL; i < 128ULL; i++) {
      u32 prod = static_cast<u32>(b->v[r].c[(i << 1) + 1ULL]) *
                 static_cast<u32>(k_mlkem_mod_roots[i]);
      out->c[r][i] = mlkem_reduce(prod);
    }
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_mult_accumulate (L427-L436)
static void mlkem_scalar_mult_acc(u32 *acc, const BSSL_MLKEM_SCALAR *lhs,
                                  const BSSL_MLKEM_SCALAR *rhs,
                                  const u16 *rhs_cache) {
  for (size_t i = 0ULL; i < 128ULL; i++) {
    size_t i0 = i << 1;
    size_t i1 = i0 + 1ULL;
    u32 lr = static_cast<u32>(lhs->c[i0]);
    u32 li = static_cast<u32>(lhs->c[i1]);
    acc[i0] = acc[i0] + lr * static_cast<u32>(rhs->c[i0]) +
              li * static_cast<u32>(rhs_cache[i]);
    acc[i1] = acc[i1] + lr * static_cast<u32>(rhs->c[i1]) +
              li * static_cast<u32>(rhs->c[i0]);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_from_accumulator (L439-L444)
static void mlkem_scalar_from_acc(BSSL_MLKEM_SCALAR *out, const u32 *acc) {
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i++) {
    out->c[i] = mlkem_reduce(acc[i]);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :matrix_mult (L453-L477)
static void mlkem_matrix_mult(BSSL_MLKEM768_VEC *out, const BSSL_MLKEM768_MAT *m,
                              const BSSL_MLKEM768_VEC *a,
                              const BSSL_MLKEM768_MULCACHE *ac, u8 transpose) {
  u32 acc[256];
  for (size_t i = 0ULL; i < BSSL_MLKEM768_RANK; i++) {
    for (size_t k = 0ULL; k < BSSL_MLKEM_DEGREE; k++) {
      acc[k] = 0u;
    }
    for (size_t j = 0ULL; j < BSSL_MLKEM768_RANK; j++) {
      const BSSL_MLKEM_SCALAR *mij = (transpose != 0u) ? &m->v[j][i] : &m->v[i][j];
      mlkem_scalar_mult_acc(&acc[0], mij, &a->v[j], &ac->c[j][0]);
    }
    mlkem_scalar_from_acc(&out->v[i], &acc[0]);
  }
  bssl_memzero_u8(reinterpret_cast<u8 *>(&acc[0]), 1024ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_inner_product (L479-L488)
static void mlkem_scalar_inner_product(BSSL_MLKEM_SCALAR *out,
                                       const BSSL_MLKEM768_VEC *lhs,
                                       const BSSL_MLKEM768_VEC *rhs,
                                       const BSSL_MLKEM768_MULCACHE *rc) {
  u32 acc[256];
  for (size_t k = 0ULL; k < BSSL_MLKEM_DEGREE; k++) {
    acc[k] = 0u;
  }
  for (size_t i = 0ULL; i < BSSL_MLKEM768_RANK; i++) {
    mlkem_scalar_mult_acc(&acc[0], &lhs->v[i], &rhs->v[i], &rc->c[i][0]);
  }
  mlkem_scalar_from_acc(out, &acc[0]);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&acc[0]), 1024ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_from_keccak_block_vartime (L490-L526)
static size_t mlkem_sample_ntt_block(BSSL_MLKEM_SCALAR *out, size_t pos,
                                     const u8 *block) {
  for (size_t i = 0ULL; i < 168ULL && pos < BSSL_MLKEM_DEGREE; i = i + 3ULL) {
    u16 b0 = static_cast<u16>(block[i]);
    u16 b1 = static_cast<u16>(block[i + 1ULL]);
    u16 b2 = static_cast<u16>(block[i + 2ULL]);
    u16 d1 = static_cast<u16>(b0 | ((b1 & 0x0fu) << 8));
    u16 d2 = static_cast<u16>((b1 >> 4) | (b2 << 4));
    if (d1 < BSSL_MLKEM_PRIME) {
      out->c[pos] = d1;
      pos = pos + 1ULL;
    }
    if (d2 < BSSL_MLKEM_PRIME && pos < BSSL_MLKEM_DEGREE) {
      out->c[pos] = d2;
      pos = pos + 1ULL;
    }
  }
  return pos;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :matrix_expand (L531-L543)
static void mlkem_matrix_expand(BSSL_MLKEM768_MAT *out, const u8 *rho) {
  u8 input[34];
  u8 block[168];
  BSSL_KECCAK_CTX ctx;
  bssl_memcpy_u8(&input[0], rho, 32ULL);
  for (size_t r = 0ULL; r < BSSL_MLKEM768_RANK; r++) {
    for (size_t c = 0ULL; c < BSSL_MLKEM768_RANK; c++) {
      input[32] = static_cast<u8>(r);
      input[33] = static_cast<u8>(c);
      bssl_keccak_init(&ctx, BSSL_KECCAK_SHAKE128);
      bssl_keccak_absorb(&ctx, &input[0], 34ULL);
      size_t done = 0ULL;
      while (done < BSSL_MLKEM_DEGREE) {
        bssl_keccak_squeeze(&ctx, &block[0], 168ULL);
        done = mlkem_sample_ntt_block(&out->v[r][c], done, &block[0]);
      }
    }
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_centered_binomial_distribution_eta_2_with_prf (L588-L623)
static void mlkem_cbd_eta2_prf(BSSL_MLKEM_SCALAR *out, const u8 *seed32, u8 counter) {
  u8 input[33];
  u8 entropy[128];
  bssl_memcpy_u8(&input[0], seed32, 32ULL);
  input[32] = counter;
  bssl_keccak_oneshot(&entropy[0], 128ULL, &input[0], 33ULL, BSSL_KECCAK_SHAKE256);
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 2ULL) {
    u8 byte = entropy[i >> 1];
    u16 v0 = static_cast<u16>((byte & 1u) + ((byte >> 1) & 1u));
    v0 = static_cast<u16>(v0 - (((byte >> 2) & 1u) + ((byte >> 3) & 1u)));
    u16 m0 = static_cast<u16>(0u - (v0 >> 15));
    out->c[i] = static_cast<u16>(((v0 + BSSL_MLKEM_PRIME) & m0) | (v0 & (~m0)));
    u8 hi = static_cast<u8>(byte >> 4);
    u16 v1 = static_cast<u16>((hi & 1u) + ((hi >> 1) & 1u));
    v1 = static_cast<u16>(v1 - (((hi >> 2) & 1u) + ((hi >> 3) & 1u)));
    u16 m1 = static_cast<u16>(0u - (v1 >> 15));
    out->c[i + 1ULL] = static_cast<u16>(((v1 + BSSL_MLKEM_PRIME) & m1) | (v1 & (~m1)));
  }
  bssl_memzero_u8(&input[0], 33ULL);
  bssl_memzero_u8(&entropy[0], 128ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :compress (L1058-L1072)
static u16 mlkem_compress(u16 x, u32 bits) {
  u32 shifted = static_cast<u32>(x) << bits;
  u64 prod = static_cast<u64>(shifted) * BSSL_MLKEM_BARRETT_MULT;
  u32 quot = static_cast<u32>(prod >> 32);
  u32 rem = shifted - quot * static_cast<u32>(BSSL_MLKEM_PRIME);
  quot = quot + mlkem_ct_gt_u32(rem, static_cast<u32>(BSSL_MLKEM_HALF_PRIME));
  quot = quot + mlkem_ct_gt_u32(rem, static_cast<u32>(BSSL_MLKEM_PRIME) +
                                         static_cast<u32>(BSSL_MLKEM_HALF_PRIME));
  return static_cast<u16>(quot & ((1u << bits) - 1u));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :decompress (L1077-L1089)
static u16 mlkem_decompress(u16 x, u32 bits) {
  u32 prod = static_cast<u32>(x) * static_cast<u32>(BSSL_MLKEM_PRIME);
  u32 lower = prod >> bits;
  u32 round_bit = (prod >> (bits - 1u)) & 1u;
  return static_cast<u16>(lower + round_bit);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_encode (L810-L820)
static void mlkem_scalar_encode_12(u8 *out384, const BSSL_MLKEM_SCALAR *s) {
  size_t off = 0ULL;
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 2ULL) {
    u16 s0 = s->c[i];
    u16 s1 = s->c[i + 1ULL];
    out384[off] = static_cast<u8>(s0 & 0xffu);
    out384[off + 1ULL] = static_cast<u8>((s0 >> 8) | ((s1 & 0x0fu) << 4));
    out384[off + 2ULL] = static_cast<u8>(s1 >> 4);
    off = off + 3ULL;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_decode_12 (L1013-L1028)
static i32 mlkem_scalar_decode_12(BSSL_MLKEM_SCALAR *out, const u8 *in384) {
  u32 bad = 0u;
  size_t off = 0ULL;
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 2ULL) {
    u16 b0 = static_cast<u16>(in384[off]);
    u16 b1 = static_cast<u16>(in384[off + 1ULL]);
    u16 b2 = static_cast<u16>(in384[off + 2ULL]);
    u16 s0 = static_cast<u16>(b0 | ((b1 & 0x0fu) << 8));
    u16 s1 = static_cast<u16>((b1 >> 4) | (b2 << 4));
    bad = bad | mlkem_ct_gt_u32(static_cast<u32>(s0) + 1u,
                                static_cast<u32>(BSSL_MLKEM_PRIME));
    bad = bad | mlkem_ct_gt_u32(static_cast<u32>(s1) + 1u,
                                static_cast<u32>(BSSL_MLKEM_PRIME));
    out->c[i] = s0;
    out->c[i + 1ULL] = s1;
    off = off + 3ULL;
  }
  return (bad == 0u) ? 1 : 0;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_encode (L790-L804)
static void mlkem_scalar_encode_10(u8 *out320, const BSSL_MLKEM_SCALAR *s) {
  size_t off = 0ULL;
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 4ULL) {
    u16 s0 = s->c[i];
    u16 s1 = s->c[i + 1ULL];
    u16 s2 = s->c[i + 2ULL];
    u16 s3 = s->c[i + 3ULL];
    out320[off] = static_cast<u8>(s0 & 0xffu);
    out320[off + 1ULL] = static_cast<u8>((s0 >> 8) | ((s1 & 0x3fu) << 2));
    out320[off + 2ULL] = static_cast<u8>((s1 >> 6) | ((s2 & 0x0fu) << 4));
    out320[off + 3ULL] = static_cast<u8>((s2 >> 4) | ((s3 & 0x03u) << 6));
    out320[off + 4ULL] = static_cast<u8>(s3 >> 2);
    off = off + 5ULL;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_decode (L925-L937)
static void mlkem_scalar_decode_10(BSSL_MLKEM_SCALAR *out, const u8 *in320) {
  size_t off = 0ULL;
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 4ULL) {
    u16 b0 = static_cast<u16>(in320[off]);
    u16 b1 = static_cast<u16>(in320[off + 1ULL]);
    u16 b2 = static_cast<u16>(in320[off + 2ULL]);
    u16 b3 = static_cast<u16>(in320[off + 3ULL]);
    u16 b4 = static_cast<u16>(in320[off + 4ULL]);
    out->c[i] = static_cast<u16>(b0 | ((b1 & 0x03u) << 8));
    out->c[i + 1ULL] = static_cast<u16>((b1 >> 2) | ((b2 & 0x0fu) << 6));
    out->c[i + 2ULL] = static_cast<u16>((b2 >> 4) | ((b3 & 0x3fu) << 4));
    out->c[i + 3ULL] = static_cast<u16>((b3 >> 6) | (b4 << 2));
    off = off + 5ULL;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_encode (L826-L834)
static void mlkem_scalar_encode_4(u8 *out128, const BSSL_MLKEM_SCALAR *s) {
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 2ULL) {
    out128[i >> 1] = static_cast<u8>((s->c[i] & 0x0fu) | ((s->c[i + 1ULL] & 0x0fu) << 4));
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_decode (L940-L949)
static void mlkem_scalar_decode_4(BSSL_MLKEM_SCALAR *out, const u8 *in128) {
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 2ULL) {
    u8 b = in128[i >> 1];
    out->c[i] = static_cast<u16>(b & 0x0fu);
    out->c[i + 1ULL] = static_cast<u16>(b >> 4);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_encode (L896-L905)
static void mlkem_scalar_encode_1(u8 *out32, const BSSL_MLKEM_SCALAR *s) {
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 8ULL) {
    u8 b = 0u;
    for (size_t j = 0ULL; j < 8ULL; j++) {
      b = static_cast<u8>(b | ((s->c[i + j] & 1u) << j));
    }
    out32[i >> 3] = b;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :scalar_decode (L1001-L1008)
static void mlkem_scalar_decode_1(BSSL_MLKEM_SCALAR *out, const u8 *in32) {
  for (size_t i = 0ULL; i < BSSL_MLKEM_DEGREE; i = i + 8ULL) {
    u8 b = in32[i >> 3];
    for (size_t j = 0ULL; j < 8ULL; j++) {
      out->c[i + j] = static_cast<u16>((b >> j) & 1u);
    }
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :encrypt_cpa (L1229-L1263)
static void mlkem_encrypt_cpa(u8 *out_ct, const BSSL_MLKEM768_PUB *pub,
                              const u8 *msg32, const u8 *rand32) {
  BSSL_MLKEM768_VEC secret;
  BSSL_MLKEM768_MULCACHE scache;
  BSSL_MLKEM768_VEC u;
  BSSL_MLKEM_SCALAR v;
  BSSL_MLKEM_SCALAR tmp;
  for (size_t i = 0ULL; i < BSSL_MLKEM768_RANK; i++) {
    mlkem_cbd_eta2_prf(&secret.v[i], rand32, static_cast<u8>(i));
    bssl_mlkem_scalar_ntt(&secret.v[i]);
  }
  mlkem_vec_mulcache_compute(&scache, &secret);
  mlkem_matrix_mult(&u, &pub->m, &secret, &scache, 0u);
  for (size_t i = 0ULL; i < BSSL_MLKEM768_RANK; i++) {
    bssl_mlkem_scalar_inverse_ntt(&u.v[i]);
    mlkem_cbd_eta2_prf(&tmp, rand32, static_cast<u8>(3ULL + i));
    mlkem_scalar_add(&u.v[i], &tmp);
    for (size_t k = 0ULL; k < BSSL_MLKEM_DEGREE; k++) {
      u.v[i].c[k] = mlkem_compress(u.v[i].c[k], 10u);
    }
    mlkem_scalar_encode_10(out_ct + i * 320ULL, &u.v[i]);
  }
  mlkem_scalar_inner_product(&v, &pub->t, &secret, &scache);
  bssl_mlkem_scalar_inverse_ntt(&v);
  mlkem_cbd_eta2_prf(&tmp, rand32, 6u);
  mlkem_scalar_add(&v, &tmp);
  mlkem_scalar_decode_1(&tmp, msg32);
  for (size_t k = 0ULL; k < BSSL_MLKEM_DEGREE; k++) {
    tmp.c[k] = mlkem_decompress(tmp.c[k], 1u);
  }
  mlkem_scalar_add(&v, &tmp);
  for (size_t k = 0ULL; k < BSSL_MLKEM_DEGREE; k++) {
    v.c[k] = mlkem_compress(v.c[k], 4u);
  }
  mlkem_scalar_encode_4(out_ct + 960ULL, &v);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&secret), 1536ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&scache), 768ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&u), 1536ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&v), 512ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&tmp), 512ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :decrypt_cpa (L1133-L1153)
static void mlkem_decrypt_cpa(u8 *out32, const BSSL_MLKEM768_PRIV *priv, const u8 *ct) {
  BSSL_MLKEM768_VEC u;
  BSSL_MLKEM768_MULCACHE ucache;
  BSSL_MLKEM_SCALAR v;
  BSSL_MLKEM_SCALAR mask;
  for (size_t i = 0ULL; i < BSSL_MLKEM768_RANK; i++) {
    mlkem_scalar_decode_10(&u.v[i], ct + i * 320ULL);
    for (size_t k = 0ULL; k < BSSL_MLKEM_DEGREE; k++) {
      u.v[i].c[k] = mlkem_decompress(u.v[i].c[k], 10u);
    }
    bssl_mlkem_scalar_ntt(&u.v[i]);
  }
  mlkem_vec_mulcache_compute(&ucache, &u);
  mlkem_scalar_decode_4(&v, ct + 960ULL);
  for (size_t k = 0ULL; k < BSSL_MLKEM_DEGREE; k++) {
    v.c[k] = mlkem_decompress(v.c[k], 4u);
  }
  mlkem_scalar_inner_product(&mask, &priv->s, &u, &ucache);
  bssl_mlkem_scalar_inverse_ntt(&mask);
  mlkem_scalar_sub(&v, &mask);
  for (size_t k = 0ULL; k < BSSL_MLKEM_DEGREE; k++) {
    v.c[k] = mlkem_compress(v.c[k], 1u);
  }
  mlkem_scalar_encode_1(out32, &v);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&u), 1536ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&ucache), 768ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&v), 512ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&mask), 512ULL);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :mlkem_generate_key_external_seed_no_self_test (L1176-L1213)
extern \"C\" i32 bssl_mlkem768_generate_key_seed(u8 *out_pk, BSSL_MLKEM768_PRIV *priv,
                                               const u8 *seed64) {
  if (out_pk == nullptr || priv == nullptr || seed64 == nullptr) return 0;
  u8 aug[33];
  u8 hashed[64];
  bssl_memcpy_u8(&aug[0], seed64, 32ULL);
  aug[32] = 3u;
  bssl_keccak_oneshot(&hashed[0], 64ULL, &aug[0], 33ULL, BSSL_KECCAK_SHA3_512);
  bssl_memcpy_u8(&priv->pub.rho[0], &hashed[0], 32ULL);
  mlkem_matrix_expand(&priv->pub.m, &priv->pub.rho[0]);
  for (size_t i = 0ULL; i < BSSL_MLKEM768_RANK; i++) {
    mlkem_cbd_eta2_prf(&priv->s.v[i], &hashed[32], static_cast<u8>(i));
    bssl_mlkem_scalar_ntt(&priv->s.v[i]);
  }
  BSSL_MLKEM768_MULCACHE scache;
  mlkem_vec_mulcache_compute(&scache, &priv->s);
  mlkem_matrix_mult(&priv->pub.t, &priv->pub.m, &priv->s, &scache, 1u);
  BSSL_MLKEM_SCALAR err_i;
  for (size_t i = 0ULL; i < BSSL_MLKEM768_RANK; i++) {
    mlkem_cbd_eta2_prf(&err_i, &hashed[32], static_cast<u8>(3ULL + i));
    bssl_mlkem_scalar_ntt(&err_i);
    mlkem_scalar_add(&priv->pub.t.v[i], &err_i);
    mlkem_scalar_encode_12(out_pk + i * 384ULL, &priv->pub.t.v[i]);
  }
  bssl_memcpy_u8(out_pk + 1152ULL, &priv->pub.rho[0], 32ULL);
  bssl_keccak_oneshot(&priv->pub.public_key_hash[0], 32ULL, out_pk,
                      BSSL_MLKEM768_PUBLIC_KEY_BYTES, BSSL_KECCAK_SHA3_256);
  bssl_memcpy_u8(&priv->fo_failure_secret[0], seed64 + 32ULL, 32ULL);
  bssl_memzero_u8(&aug[0], 33ULL);
  bssl_memzero_u8(&hashed[0], 64ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&scache), 768ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&err_i), 512ULL);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :mlkem_parse_public_key (L1303-L1325)
extern \"C\" i32 bssl_mlkem768_parse_public_key(BSSL_MLKEM768_PUB *pub, const u8 *in,
                                              size_t in_len) {
  if (pub == nullptr || in == nullptr || in_len != BSSL_MLKEM768_PUBLIC_KEY_BYTES) {
    return 0;
  }
  for (size_t i = 0ULL; i < BSSL_MLKEM768_RANK; i++) {
    if (!mlkem_scalar_decode_12(&pub->t.v[i], in + i * 384ULL)) return 0;
  }
  bssl_memcpy_u8(&pub->rho[0], in + 1152ULL, 32ULL);
  mlkem_matrix_expand(&pub->m, &pub->rho[0]);
  bssl_keccak_oneshot(&pub->public_key_hash[0], 32ULL, in,
                      BSSL_MLKEM768_PUBLIC_KEY_BYTES, BSSL_KECCAK_SHA3_256);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :mlkem_encap_external_entropy_no_self_test (L1421-L1437)
extern \"C\" i32 bssl_mlkem768_encap_entropy(u8 *out_ct, u8 *out_ss,
                                           const BSSL_MLKEM768_PUB *pub,
                                           const u8 *ent32) {
  if (out_ct == nullptr || out_ss == nullptr || pub == nullptr || ent32 == nullptr) {
    return 0;
  }
  u8 input[64];
  u8 kr[64];
  bssl_memcpy_u8(&input[0], ent32, BSSL_MLKEM_ENTROPY_BYTES);
  bssl_memcpy_u8(&input[BSSL_MLKEM_ENTROPY_BYTES], &pub->public_key_hash[0], 32ULL);
  bssl_keccak_oneshot(&kr[0], 64ULL, &input[0], 64ULL, BSSL_KECCAK_SHA3_512);
  mlkem_encrypt_cpa(out_ct, pub, ent32, &kr[32]);
  bssl_memcpy_u8(out_ss, &kr[0], 32ULL);
  bssl_memzero_u8(&input[0], 64ULL);
  bssl_memzero_u8(&kr[0], 64ULL);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/mlkem/mlkem.cc.inc
//   :mlkem_decap_no_self_test (L1267-L1291)
extern \"C\" i32 bssl_mlkem768_decap(u8 *out_ss, const u8 *ct, size_t ct_len,
                                   const BSSL_MLKEM768_PRIV *priv) {
  if (out_ss == nullptr || ct == nullptr || priv == nullptr ||
      ct_len != BSSL_MLKEM768_CIPHERTEXT_BYTES) {
    return 0;
  }
  u8 decrypted[64];
  u8 kr[64];
  u8 expected_ct[1088];
  u8 failure_key[32];
  mlkem_decrypt_cpa(&decrypted[0], priv, ct);
  bssl_memcpy_u8(&decrypted[32], &priv->pub.public_key_hash[0], 32ULL);
  bssl_keccak_oneshot(&kr[0], 64ULL, &decrypted[0], 64ULL, BSSL_KECCAK_SHA3_512);
  mlkem_encrypt_cpa(&expected_ct[0], &priv->pub, &decrypted[0], &kr[32]);

  BSSL_KECCAK_CTX kdf_ctx;
  bssl_keccak_init(&kdf_ctx, BSSL_KECCAK_SHAKE256);
  bssl_keccak_absorb(&kdf_ctx, &priv->fo_failure_secret[0], 32ULL);
  bssl_keccak_absorb(&kdf_ctx, ct, BSSL_MLKEM768_CIPHERTEXT_BYTES);
  bssl_keccak_squeeze(&kdf_ctx, &failure_key[0], 32ULL);

  u8 mask = mlkem_ct_memeq_mask(ct, &expected_ct[0], BSSL_MLKEM768_CIPHERTEXT_BYTES);
  u8 nmask = static_cast<u8>(~mask);
  for (size_t i = 0ULL; i < BSSL_MLKEM_SHARED_SECRET_BYTES; i++) {
    out_ss[i] = static_cast<u8>((kr[i] & mask) | (failure_key[i] & nmask));
  }
  bssl_memzero_u8(&decrypted[0], 64ULL);
  bssl_memzero_u8(&kr[0], 64ULL);
  bssl_memzero_u8(&expected_ct[0], 1088ULL);
  bssl_memzero_u8(&failure_key[0], 32ULL);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&kdf_ctx.state[0]), 200ULL);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_key_share.cc
//   :X25519MLKEM768KeyShare::Generate (L202-L216)
extern \"C\" i32 bssl_x25519_mlkem768_keygen(u8 *out_client_share1216,
                                           BSSL_X25519_MLKEM768_PRIV *out_priv,
                                           const u8 *seed96) {
  if (out_client_share1216 == nullptr || out_priv == nullptr || seed96 == nullptr) {
    return 0;
  }
  if (!bssl_mlkem768_generate_key_seed(out_client_share1216, &out_priv->mlkem_priv,
                                       seed96)) {
    return 0;
  }
  bssl_memcpy_u8(&out_priv->x25519_priv[0], seed96 + BSSL_MLKEM_SEED_BYTES, 32ULL);
  X25519_public_from_private(out_client_share1216 + BSSL_MLKEM768_PUBLIC_KEY_BYTES,
                             &out_priv->x25519_priv[0]);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_key_share.cc
//   :X25519MLKEM768KeyShare::Encap (L218-L256)
extern \"C\" i32 bssl_x25519_mlkem768_encap(u8 *out_server_share1120, u8 *out_shared64,
                                          BSSL_MLKEM768_PUB *scratch_pub,
                                          const u8 *peer_share, size_t peer_len,
                                          const u8 *ent64) {
  if (out_server_share1120 == nullptr || out_shared64 == nullptr ||
      scratch_pub == nullptr || peer_share == nullptr || ent64 == nullptr ||
      peer_len != BSSL_X25519_MLKEM768_CLIENT_SHARE_BYTES) {
    return 0;
  }
  if (!bssl_mlkem768_parse_public_key(scratch_pub, peer_share,
                                      BSSL_MLKEM768_PUBLIC_KEY_BYTES)) {
    return 0;
  }
  const u8 *x_priv = ent64 + BSSL_MLKEM_ENTROPY_BYTES;
  if (X25519(out_shared64 + BSSL_MLKEM_SHARED_SECRET_BYTES, x_priv,
             peer_share + BSSL_MLKEM768_PUBLIC_KEY_BYTES) != 1ULL) {
    bssl_memzero_u8(out_shared64, BSSL_X25519_MLKEM768_SHARED_BYTES);
    return 0;
  }
  if (!bssl_mlkem768_encap_entropy(out_server_share1120, out_shared64,
                                   scratch_pub, ent64)) {
    bssl_memzero_u8(out_shared64, BSSL_X25519_MLKEM768_SHARED_BYTES);
    return 0;
  }
  X25519_public_from_private(out_server_share1120 + BSSL_MLKEM768_CIPHERTEXT_BYTES,
                             x_priv);
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/ssl/ssl_key_share.cc
//   :X25519MLKEM768KeyShare::Decap (L258-L281)
extern \"C\" i32 bssl_x25519_mlkem768_decap(u8 *out_shared64, const u8 *server_share,
                                          size_t share_len,
                                          const BSSL_X25519_MLKEM768_PRIV *priv) {
  if (out_shared64 == nullptr || server_share == nullptr || priv == nullptr ||
      share_len != BSSL_X25519_MLKEM768_SERVER_SHARE_BYTES) {
    return 0;
  }
  if (!bssl_mlkem768_decap(out_shared64, server_share,
                           BSSL_MLKEM768_CIPHERTEXT_BYTES, &priv->mlkem_priv)) {
    bssl_memzero_u8(out_shared64, BSSL_X25519_MLKEM768_SHARED_BYTES);
    return 0;
  }
  if (X25519(out_shared64 + BSSL_MLKEM_SHARED_SECRET_BYTES, &priv->x25519_priv[0],
             server_share + BSSL_MLKEM768_CIPHERTEXT_BYTES) != 1ULL) {
    bssl_memzero_u8(out_shared64, BSSL_X25519_MLKEM768_SHARED_BYTES);
    return 0;
  }
  return 1;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
