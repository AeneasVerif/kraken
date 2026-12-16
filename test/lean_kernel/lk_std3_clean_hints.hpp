// Minimal `.olean` `Std3CleanExt` (1-bit-per-constant ByteArray bitvector),
// Mode 3A build-DAG induction, Mode 3B zero-trust linear hint verifier driver,
// and `~200 ns` top-level `const`-proof fast-path glue for `lk_full_kernel_shim.cpp`
// and `lk_std3_clean_cache_test.cpp`.
//
// Zero-trust rule: Mode 3B delegates all soundness checks strictly to verified
// LeanQbe ELF64 `lk_verify_module_clean_hints` (no host-side trust of hint bits!).

#ifndef LK_STD3_CLEAN_HINTS_HPP
#define LK_STD3_CLEAN_HINTS_HPP

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "lk_full_kernel_abi.h"

static constexpr uint32_t LK_STD3_CLEAN_EXT_MAGIC   = 0x43334B4Cu; // "LK3C"
static constexpr uint32_t LK_STD3_CLEAN_EXT_VERSION = 1u;
static constexpr size_t   LK_STD3_CLEAN_EXT_HDR_SZ  = 16u;

/* Minimal `.olean` `Std3CleanExt` payload: exact 1-bit-per-constant bitvector. */
struct LkStd3CleanExt {
  uint64_t num_consts;
  uint64_t num_bytes;
  uint8_t* bits;

  LkStd3CleanExt() noexcept : num_consts(0ULL), num_bytes(0ULL), bits(nullptr) {}
  ~LkStd3CleanExt() noexcept { reset(); }
  LkStd3CleanExt(const LkStd3CleanExt&) = delete;
  LkStd3CleanExt& operator=(const LkStd3CleanExt&) = delete;

  void reset() noexcept {
    if (bits) free(bits);
    bits = nullptr;
    num_consts = 0ULL;
    num_bytes = 0ULL;
  }

  bool init(uint64_t n) noexcept {
    reset();
    uint64_t nb = (n + 7ULL) >> 3ULL;
    if (nb > 0ULL) {
      bits = (uint8_t*)calloc((size_t)nb, 1u);
      if (!bits) return false;
    }
    num_consts = n;
    num_bytes = nb;
    return true;
  }

  bool set_bit(uint64_t idx, bool clean) noexcept {
    if (idx >= num_consts || !bits) return false;
    uint8_t mask = (uint8_t)(1u << (idx & 7ULL));
    if (clean) bits[idx >> 3ULL] |= mask;
    else bits[idx >> 3ULL] &= (uint8_t)(~mask);
    return true;
  }

  bool get_bit(uint64_t idx) const noexcept {
    if (idx >= num_consts || !bits) return false;
    return ((bits[idx >> 3ULL] >> (idx & 7ULL)) & 1u) != 0u;
  }

  /* Serialize into a `.olean` `ByteArray` payload (16-byte header + ceil(N/8) bytes). */
  bool encode(uint8_t* out, size_t out_cap, size_t* out_len) const noexcept {
    size_t need = LK_STD3_CLEAN_EXT_HDR_SZ + (size_t)num_bytes;
    if (out_len) *out_len = need;
    if (!out || out_cap < need) return false;
    uint32_t magic = LK_STD3_CLEAN_EXT_MAGIC;
    uint32_t ver = LK_STD3_CLEAN_EXT_VERSION;
    memcpy(out + 0u, &magic, 4u);
    memcpy(out + 4u, &ver, 4u);
    memcpy(out + 8u, &num_consts, 8u);
    if (num_bytes > 0ULL && bits) {
      memcpy(out + LK_STD3_CLEAN_EXT_HDR_SZ, bits, (size_t)num_bytes);
    }
    return true;
  }

  /* Fail-closed decoder from a `.olean` `ByteArray` payload. */
  bool decode(const uint8_t* buf, size_t len) noexcept {
    reset();
    if (!buf || len < LK_STD3_CLEAN_EXT_HDR_SZ) return false;
    uint32_t magic = 0u, ver = 0u;
    uint64_t n = 0ULL;
    memcpy(&magic, buf + 0u, 4u);
    memcpy(&ver, buf + 4u, 4u);
    memcpy(&n, buf + 8u, 8u);
    if (magic != LK_STD3_CLEAN_EXT_MAGIC || ver != LK_STD3_CLEAN_EXT_VERSION) return false;
    if (n > (1ULL << 26ULL)) return false;
    uint64_t nb = (n + 7ULL) >> 3ULL;
    if (len != LK_STD3_CLEAN_EXT_HDR_SZ + (size_t)nb) return false;
    if (!init(n)) return false;
    if (nb > 0ULL) memcpy(bits, buf + LK_STD3_CLEAN_EXT_HDR_SZ, (size_t)nb);
    return true;
  }
};

/* Mode 3A: Snapshot all `num_names` constant names in `env` into a 1-bit-per-constant
 * `LkStd3CleanExt` bitvector (reading verified ELF64 `lk_env_is_entry_clean`). */
static inline bool lk_std3_clean_ext_build_from_env(
    LkFkEnvBuf* env, const uint64_t* names, uint64_t num_names, LkStd3CleanExt* out_ext) noexcept {
  if (!env || !out_ext || (num_names > 0ULL && !names)) return false;
  if (!out_ext->init(num_names)) return false;
  if (lk_env_clean_valid(env) == 0u) return true; // all bits remain 0 (fail-closed)
  for (uint64_t i = 0ULL; i < num_names; i++) {
    bool is_clean = (lk_env_is_entry_clean(nullptr, env, names[i]) != 0u);
    out_ext->set_bit(i, is_clean);
  }
  return true;
}

/* Mode 3A: Modular build-DAG import across trusted build-DAG `.olean` `Std3CleanExt` records
 * (corresponds to `Spec/Std3CleanCache.moduleDag_preserves_Std3CleanInv`).
 * Every imported module's clean bits are applied iff `env` still has `clean_valid == 1`. */
struct LkStd3CleanModRecord {
  const uint64_t* const_names;
  uint64_t        num_consts;
  const uint8_t*  ext_bytes;
  size_t          ext_len;
};

static inline uint32_t lk_std3_clean_mode3a_import_dag(
    LkFkEnvBuf* env, const LkStd3CleanModRecord* mods, size_t num_mods) noexcept {
  if (!env || lk_env_clean_valid(env) == 0u) return 0u;
  if (num_mods > 0u && !mods) return 0u;
  uint32_t marked = 0u;
  for (size_t m = 0u; m < num_mods; m++) {
    LkStd3CleanExt ext;
    if (!ext.decode(mods[m].ext_bytes, mods[m].ext_len) ||
        ext.num_consts != mods[m].num_consts) {
      lk_env_invalidate_clean(env);
      return 0u;
    }
    for (uint64_t i = 0ULL; i < mods[m].num_consts; i++) {
      if (ext.get_bit(i)) {
        if (lk_env_set_entry_clean(nullptr, env, mods[m].const_names[i]) != 0u) {
          marked++;
        }
      }
    }
  }
  return marked;
}

/* Mode 3B: Zero-trust linear `.olean` hint verifier driver.
 * Unpacks an untrusted `LkStd3CleanExt` bitvector (`1 bit / block`) into `LkFkHintBlock[]`
 * and delegates 100% of verification to verified ELF64 `lk_verify_module_clean_hints`.
 * Returns number of verified clean blocks (0 if `clean_valid == 0` or invalid payload). */
static inline uint32_t lk_std3_clean_mode3b_verify_ext(
    void* rt, LkFkEnvBuf* env, const uint8_t* ext_bytes, size_t ext_len,
    LkFkHintBlock* blocks, uint64_t num_blocks) noexcept {
  if (!rt || !env || !blocks || lk_env_clean_valid(env) == 0u) return 0u;
  LkStd3CleanExt ext;
  if (!ext.decode(ext_bytes, ext_len) || ext.num_consts != num_blocks) {
    return 0u;
  }
  for (uint64_t i = 0ULL; i < num_blocks; i++) {
    blocks[i].hint = ext.get_bit(i) ? 1u : 0u;
  }
  return lk_verify_module_clean_hints(rt, nullptr, env, blocks, num_blocks);
}

/* ~200 ns top-level `const`-proof fast path wrapper over verified ELF64
 * `lk_env_const_proof_fastpath(rt, nullptr, lk_env, proof_o, expected_ty)`. */
static inline bool lk_std3_try_const_proof_fastpath(
    void* rt, LkFkEnvBuf* lk_env, uint64_t proof_o, uint64_t expected_ty,
    uint64_t* hit_counter = nullptr) noexcept {
  if (!lk_env || lk_env_clean_valid(lk_env) == 0u ||
      proof_o == 0ULL || (proof_o & 1ULL) != 0ULL ||
      expected_ty == 0ULL || (expected_ty & 1ULL) != 0ULL) {
    return false;
  }
  if (lk_env_const_proof_fastpath(rt, nullptr, lk_env, proof_o, expected_ty) != 0u) {
    if (hit_counter) __atomic_fetch_add(hit_counter, 1ULL, __ATOMIC_RELAXED);
    return true;
  }
  return false;
}

#endif // LK_STD3_CLEAN_HINTS_HPP
