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
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab

/-!
# Upstream BoringSSL Keccak-f[1600] & FIPS 202 Sponge (`Src.Crypto.Fipsmodule.Keccak.Keccak`)

Mirrors upstream `crypto/fipsmodule/keccak/keccak.cc.inc` & `internal.h` (`9` C++0 functions +
`.rodata` tables `k_keccak_rc`, `k_keccak_pi_idx`, `k_keccak_rho_rot`), 100% DOIT-safe (`0` div/rem,
`0` heap), exact `sizeof(BSSL_KECCAK_CTX) == 240` LP64 ABI parity with `BORINGSSL_keccak_st`:
- `keccak_rotl64`, `bssl_keccak_f1600` (zero-`stackalloc` 5-register `theta`, in-place `rho`/`pi`)
- `bssl_keccak_init`, `keccak_xor_bytes`, `keccak_read_bytes`, `bssl_keccak_absorb`
- `keccak_finalize` (zero-`stackalloc` lane XOR), `bssl_keccak_squeeze`, `bssl_keccak_oneshot`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak

open LeanQbe.T

public section

cpp0_header! "bssl_keccak.hpp" "
#ifndef BSSL_KECCAK_HPP
#define BSSL_KECCAK_HPP
#include \"bssl_tls13.hpp\"

static constexpr u32 BSSL_KECCAK_SHA3_256 = 0u;
static constexpr u32 BSSL_KECCAK_SHA3_384 = 1u;
static constexpr u32 BSSL_KECCAK_SHA3_512 = 2u;
static constexpr u32 BSSL_KECCAK_SHAKE128 = 3u;
static constexpr u32 BSSL_KECCAK_SHAKE256 = 4u;

static constexpr u32 BSSL_KECCAK_PHASE_ABSORB = 0u;
static constexpr u32 BSSL_KECCAK_PHASE_SQUEEZE = 1u;

struct BSSL_KECCAK_CTX {
  u64 state[25];
  u32 config;
  u32 phase;
  size_t required_out_len;
  size_t rate_bytes;
  size_t absorb_offset;
  size_t squeeze_offset;
};

#endif
"

cpp0_rodata! (wf := true, real_fnptr := true, expose := true) bssl_keccak "
#include \"bssl_keccak.hpp\"

static_assert(sizeof(BSSL_KECCAK_CTX) == 240ULL, \"BORINGSSL_keccak_st ABI parity\");
static_assert(offsetof(BSSL_KECCAK_CTX, config) == 200ULL, \"BSSL_KECCAK_CTX.config\");
static_assert(offsetof(BSSL_KECCAK_CTX, phase) == 204ULL, \"BSSL_KECCAK_CTX.phase\");
static_assert(offsetof(BSSL_KECCAK_CTX, required_out_len) == 208ULL, \"required_out_len\");
static_assert(offsetof(BSSL_KECCAK_CTX, rate_bytes) == 216ULL, \"rate_bytes\");
static_assert(offsetof(BSSL_KECCAK_CTX, absorb_offset) == 224ULL, \"absorb_offset\");
static_assert(offsetof(BSSL_KECCAK_CTX, squeeze_offset) == 232ULL, \"squeeze_offset\");

extern \"C\" {
void bssl_memzero_u8(u8 *dst, size_t n);
}

static const u64 k_keccak_rc[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL,
    0x8000000080008000ULL, 0x000000000000808bULL, 0x0000000080000001ULL,
    0x8000000080008081ULL, 0x8000000000008009ULL, 0x000000000000008aULL,
    0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL,
    0x8000000000008003ULL, 0x8000000000008002ULL, 0x8000000000000080ULL,
    0x000000000000800aULL, 0x800000008000000aULL, 0x8000000080008081ULL,
    0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL,
};

static const u8 k_keccak_pi_idx[24] = {
    10u, 7u,  11u, 17u, 18u, 3u,  5u,  16u, 8u,  21u, 24u, 4u,
    15u, 23u, 19u, 13u, 12u, 2u,  20u, 14u, 22u, 9u,  6u,  1u,
};

static const u8 k_keccak_rho_rot[24] = {
    1u,  3u,  6u,  10u, 15u, 21u, 28u, 36u, 45u, 55u, 2u,  14u,
    27u, 41u, 56u, 8u,  25u, 43u, 62u, 18u, 39u, 61u, 20u, 44u,
};

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :rotl_u64 (L32-L35)
static u64 keccak_rotl64(u64 x, u32 r) {
  return (x << r) | (x >> (64u - r));
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :keccak_f (L58-L70)
static u64 keccak_col_xor(const u64 *state, size_t x) {
  return state[x] ^ state[x + 5ULL] ^ state[x + 10ULL] ^ state[x + 15ULL] ^ state[x + 20ULL];
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :keccak_f (L58-L82)
static void keccak_theta(u64 *state) {
  u64 c0 = keccak_col_xor(state, 0ULL);
  u64 c1 = keccak_col_xor(state, 1ULL);
  u64 c2 = keccak_col_xor(state, 2ULL);
  u64 c3 = keccak_col_xor(state, 3ULL);
  u64 c4 = keccak_col_xor(state, 4ULL);
  u64 d0 = c4 ^ keccak_rotl64(c1, 1u);
  u64 d1 = c0 ^ keccak_rotl64(c2, 1u);
  u64 d2 = c1 ^ keccak_rotl64(c3, 1u);
  u64 d3 = c2 ^ keccak_rotl64(c4, 1u);
  u64 d4 = c3 ^ keccak_rotl64(c0, 1u);
  for (size_t y = 0ULL; y < 5ULL; y++) {
    size_t r = y * 5ULL;
    state[r] = state[r] ^ d0;
    state[r + 1ULL] = state[r + 1ULL] ^ d1;
    state[r + 2ULL] = state[r + 2ULL] ^ d2;
    state[r + 3ULL] = state[r + 3ULL] ^ d3;
    state[r + 4ULL] = state[r + 4ULL] ^ d4;
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :keccak_f (L94-L110)
static void keccak_chi(u64 *state) {
  for (size_t y = 0ULL; y < 5ULL; y++) {
    size_t r = y * 5ULL;
    u64 x0 = state[r];
    u64 x1 = state[r + 1ULL];
    u64 x2 = state[r + 2ULL];
    u64 x3 = state[r + 3ULL];
    u64 x4 = state[r + 4ULL];
    state[r] = x0 ^ ((~x1) & x2);
    state[r + 1ULL] = x1 ^ ((~x2) & x3);
    state[r + 2ULL] = x2 ^ ((~x3) & x4);
    state[r + 3ULL] = x3 ^ ((~x4) & x0);
    state[r + 4ULL] = x4 ^ ((~x0) & x1);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :keccak_f (L49-L152)
extern \"C\" void bssl_keccak_f1600(u64 *state) {
  for (size_t round = 0ULL; round < 24ULL; round++) {
    keccak_theta(state);
    u64 prev = state[1];
    for (size_t step = 0ULL; step < 24ULL; step++) {
      size_t idx = static_cast<size_t>(k_keccak_pi_idx[step]);
      u32 rot = static_cast<u32>(k_keccak_rho_rot[step]);
      u64 cur = state[idx];
      state[idx] = keccak_rotl64(prev, rot);
      prev = cur;
    }
    keccak_chi(state);
    state[0] = state[0] ^ k_keccak_rc[round];
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :keccak_init (L199-L238)
extern \"C\" i32 bssl_keccak_init(BSSL_KECCAK_CTX *ctx, u32 config) {
  size_t cap_bytes = 0ULL;
  size_t req_out = 0ULL;
  if (config == BSSL_KECCAK_SHA3_256) {
    cap_bytes = 64ULL;
    req_out = 32ULL;
  } else if (config == BSSL_KECCAK_SHA3_384) {
    cap_bytes = 96ULL;
    req_out = 48ULL;
  } else if (config == BSSL_KECCAK_SHA3_512) {
    cap_bytes = 128ULL;
    req_out = 64ULL;
  } else if (config == BSSL_KECCAK_SHAKE128) {
    cap_bytes = 32ULL;
    req_out = 0ULL;
  } else if (config == BSSL_KECCAK_SHAKE256) {
    cap_bytes = 64ULL;
    req_out = 0ULL;
  } else {
    return 0;
  }
  for (size_t i = 0ULL; i < 25ULL; i++) {
    ctx->state[i] = 0ULL;
  }
  ctx->config = config;
  ctx->phase = BSSL_KECCAK_PHASE_ABSORB;
  ctx->required_out_len = req_out;
  ctx->rate_bytes = 200ULL - cap_bytes;
  ctx->absorb_offset = 0ULL;
  ctx->squeeze_offset = 0ULL;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :BORINGSSL_keccak_absorb (L322-L367)
static void keccak_xor_bytes(u64 *state, size_t off, const u8 *in, size_t n) {
  for (size_t i = 0ULL; i < n; i++) {
    size_t pos = off + i;
    size_t lane = pos >> 3;
    u32 shift = static_cast<u32>((pos & 7ULL) << 3);
    state[lane] = state[lane] ^ (static_cast<u64>(in[i]) << shift);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :BORINGSSL_keccak_squeeze (L494-L526)
static void keccak_read_bytes(const u64 *state, size_t off, u8 *out, size_t n) {
  for (size_t i = 0ULL; i < n; i++) {
    size_t pos = off + i;
    size_t lane = pos >> 3;
    u32 shift = static_cast<u32>((pos & 7ULL) << 3);
    out[i] = static_cast<u8>((state[lane] >> shift) & 0xffULL);
  }
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :BORINGSSL_keccak_absorb (L322-L367)
extern \"C\" i32 bssl_keccak_absorb(BSSL_KECCAK_CTX *ctx, const u8 *in, size_t in_len) {
  if (ctx->phase != BSSL_KECCAK_PHASE_ABSORB) return 0;
  size_t rate = ctx->rate_bytes;
  if (ctx->absorb_offset != 0ULL) {
    size_t rem = rate - ctx->absorb_offset;
    size_t take = (in_len < rem) ? in_len : rem;
    keccak_xor_bytes(&ctx->state[0], ctx->absorb_offset, in, take);
    if (in_len < rem) {
      ctx->absorb_offset = ctx->absorb_offset + in_len;
      return 1;
    }
    bssl_keccak_f1600(&ctx->state[0]);
    in = in + rem;
    in_len = in_len - rem;
    ctx->absorb_offset = 0ULL;
  }
  while (in_len >= rate) {
    keccak_xor_bytes(&ctx->state[0], 0ULL, in, rate);
    bssl_keccak_f1600(&ctx->state[0]);
    in = in + rate;
    in_len = in_len - rate;
  }
  if (in_len > 0ULL) {
    keccak_xor_bytes(&ctx->state[0], 0ULL, in, in_len);
  }
  ctx->absorb_offset = in_len;
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :keccak_finalize (L438-L464)
static void keccak_finalize(BSSL_KECCAK_CTX *ctx) {
  u64 term = (ctx->config == BSSL_KECCAK_SHAKE128 || ctx->config == BSSL_KECCAK_SHAKE256)
                 ? 0x1fULL
                 : 0x06ULL;
  size_t pos0 = ctx->absorb_offset;
  size_t lane0 = pos0 >> 3;
  u32 sh0 = static_cast<u32>((pos0 & 7ULL) << 3);
  ctx->state[lane0] = ctx->state[lane0] ^ (term << sh0);
  size_t pos1 = ctx->rate_bytes - 1ULL;
  size_t lane1 = pos1 >> 3;
  u32 sh1 = static_cast<u32>((pos1 & 7ULL) << 3);
  ctx->state[lane1] = ctx->state[lane1] ^ (0x80ULL << sh1);
  bssl_keccak_f1600(&ctx->state[0]);
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :BORINGSSL_keccak_squeeze (L494-L526)
extern \"C\" i32 bssl_keccak_squeeze(BSSL_KECCAK_CTX *ctx, u8 *out, size_t out_len) {
  if (ctx->required_out_len != 0ULL) {
    if (ctx->phase == BSSL_KECCAK_PHASE_SQUEEZE || out_len != ctx->required_out_len) {
      return 0;
    }
  }
  if (ctx->phase == BSSL_KECCAK_PHASE_ABSORB) {
    keccak_finalize(ctx);
    ctx->phase = BSSL_KECCAK_PHASE_SQUEEZE;
  }
  size_t rate = ctx->rate_bytes;
  while (out_len > 0ULL) {
    if (ctx->squeeze_offset == rate) {
      bssl_keccak_f1600(&ctx->state[0]);
      ctx->squeeze_offset = 0ULL;
    }
    size_t rem = rate - ctx->squeeze_offset;
    size_t todo = (out_len < rem) ? out_len : rem;
    keccak_read_bytes(&ctx->state[0], ctx->squeeze_offset, out, todo);
    out = out + todo;
    out_len = out_len - todo;
    ctx->squeeze_offset = ctx->squeeze_offset + todo;
  }
  return 1;
}

// UPSTREAM: third_party/openssl/boringssl/src/crypto/fipsmodule/keccak/keccak.cc.inc
//   :BORINGSSL_keccak (L258-L266)
extern \"C\" i32 bssl_keccak_oneshot(u8 *out, size_t out_len, const u8 *in,
                                   size_t in_len, u32 config) {
  BSSL_KECCAK_CTX ctx;
  if (!bssl_keccak_init(&ctx, config)) return 0;
  if (ctx.required_out_len != 0ULL && out_len != ctx.required_out_len) return 0;
  i32 ok = bssl_keccak_absorb(&ctx, in, in_len);
  if (ok != 0) ok = bssl_keccak_squeeze(&ctx, out, out_len);
  bssl_memzero_u8(reinterpret_cast<u8 *>(&ctx.state[0]), 200ULL);
  return ok;
}
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
