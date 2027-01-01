# Cryptographic Security Audit — Slice PRO-06: `bao1x-zkne-sym` (`ghash.rs` & `gcm.rs`)

- **Scope**:
  - `crates/bao1x-zkne-sym/src/ghash.rs` (551 lines)
  - `crates/bao1x-zkne-sym/src/gcm.rs` (270 lines)
- **Trusted Reference**: Google BoringSSL (`third_party/openssl/boringssl/src/`):
  - `crypto/fipsmodule/aes/gcm.cc.inc`
  - `crypto/fipsmodule/aes/gcm_nohw.cc.inc`
  - `crypto/fipsmodule/cipher/e_aes.cc.inc`
  - `crypto/mem.cc`, `crypto/internal.h`
- **Target Platform**: Baochip-1x (VexRiscv RV32IMAC + `Zkne`, uncached IFRAM `0x5000_0000..0x5004_0000`, BIO-BDMA Shoup GHASH hook)
- **Severity Summary**: **0 CRITICAL, 0 HIGH, 2 MEDIUM, 2 LOW, 1 INFO**

---

## Executive Summary

The core cryptographic implementation of `CtBmulGhash` and `Aes128GcmKey` is mathematically sound and aligns closely with BoringSSL and NIST SP 800-38D:
- `bmul32` (`ghash.rs:250-267`) is an exact match to BoringSSL's `gcm_mul32_nohw` (`gcm_nohw.cc.inc:153-179`): 4-bit masked lanes with max sum $32/4 = 8 < 16$, zero cross-lane carries, zero branches, and zero lookup tables.
- 2-level Karatsuba (`clmul64` + `mul_poly_in_place`, `ghash.rs:133-169, 271-281`), byte-wise bit-reversal (`rev_bits_in_bytes`, `ghash.rs:288-292`), and $\text{GF}(2^{128})$ reduction modulo $x^{128} + x^7 + x^2 + x + 1$ are algebraically exact, branchless, and constant-time.
- `Aes128GcmKey` enforces NIST SP 800-38D payload (`2^36 - 32` B) and AAD (`2^61 - 1` B) limits matching BoringSSL (`gcm.cc.inc:365, 414, 500`), performs strict verify-before-decrypt so unauthenticated plaintext is never written on tag failure, uses constant-time `ct_eq_16` (`#[inline(never)]` + `core::hint::black_box`), and avoids Baochip-1x SCE AES (`BLEP-007`) and unaligned RV32IMAC accesses.

However, the audit identified **2 MEDIUM** secret-hygiene/zeroization gaps, **2 LOW** BIO offload edge cases, and **1 INFO** API hardening note.

---

## Findings

### [MEDIUM] PRO-06-01: Unzeroized `expected_tag` and GHASH state `s` on the stack in `Aes128GcmKey`

- **Location**:
  - `crates/bao1x-zkne-sym/src/gcm.rs:117-122` (`Aes128GcmKey::decrypt_in_place`)
  - `crates/bao1x-zkne-sym/src/gcm.rs:144-149` (`Aes128GcmKey::decrypt_to`)
  - `crates/bao1x-zkne-sym/src/gcm.rs:77-80` (`Aes128GcmKey::encrypt_in_place`)
  - `crates/bao1x-zkne-sym/src/gcm.rs:100-101` (`Aes128GcmKey::encrypt_to`)
- **BoringSSL Reference**:
  - `crypto/mem.cc:307-317` (`OPENSSL_cleanse`)
  - `crypto/fipsmodule/cipher/e_aes.cc.inc:863-868` (`aead_aes_gcm_openv_detached_impl`)
- **Details & Exploit / Failure Scenario**:
  In `Aes128GcmKey::decrypt_in_place` and `Aes128GcmKey::decrypt_to`, `expected_tag` (the valid 16-byte authentication tag for the supplied `(nonce, aad, ciphertext)`) and intermediate GHASH output `s` are left unzeroized on the stack upon return — including on `Err(CryptoError::AuthFailed)`. On an embedded `no_std` target sharing a single stack across TLS record processing and HTTP handlers, any subsequent stack-disclosure or uninitialized-stack reuse bug could expose the valid forgery tag for an attacker's chosen ciphertext/AAD.
  Note that the sibling one-shot function `aes128_gcm_decrypt_in_place_with` (`gcm.rs:238-241`) explicitly zeroizes `s` and `expected_tag` before returning, and `aes128_gcm_encrypt_in_place_with` (`gcm.rs:203`) explicitly zeroizes `s`, making this an inconsistency within the same file.
- **Minimal Exact Fix**:
  Zeroize `s` and `expected_tag` in `decrypt_in_place` and `decrypt_to` (and `s` in `encrypt_in_place` and `encrypt_to`):
  ```rust
  let mut s = self.ghash.ghash_aad_and_ct(&self.ghash_key, aad, buf);
  let mut expected_tag = self.finalize_tag(nonce, &s);
  crate::zeroize_bytes(&mut s);

  let tag_ok = ct_eq_16(&expected_tag, tag);
  crate::zeroize_bytes(&mut expected_tag);
  if !tag_ok {
      return Err(CryptoError::AuthFailed);
  }
  ```

---

### [MEDIUM] PRO-06-02: Secret GHASH subkey `H` copied unzeroized onto stack in `BioGhashJob` and exposed via `#[derive(Debug)]`

- **Location**:
  - `crates/bao1x-zkne-sym/src/ghash.rs:363-373` (`BioGhashJob`)
  - `crates/bao1x-zkne-sym/src/ghash.rs:386-394` (`BioGhashJob::header_words`)
  - `crates/bao1x-zkne-sym/src/ghash.rs:536-550` (`BioGhashBackend::ghash_aad_and_ct`)
- **BoringSSL Reference**:
  - `crypto/fipsmodule/aes/gcm.cc.inc:270-275` (`CRYPTO_gcm128_init_aes_key` keeps `H` internal to `GCM128_KEY`)
  - `crypto/mem.cc:307-317` (`OPENSSL_cleanse`)
- **Details & Exploit / Failure Scenario**:
  The GHASH subkey $H = \text{AES}_K(0^{128})$ is secret authentication key material: learning $H$ allows an attacker with any single valid `(ciphertext, tag)` pair to forge tags on arbitrary ciphertexts under the same nonce (and breaks GHASH confidentiality). Both `CtBmulKey` (`ghash.rs:199-203`) and `BioGhashKey` (`ghash.rs:510-518`) carefully zeroize $H$ on `Drop`, and `Aes128GcmKey::with_ghash` (`gcm.rs:50`) zeroizes temporary `h`.
  However:
  1. `BioGhashJob` stores `pub h_words: [u32; 4]` by value and derives `Copy` (preventing `Drop` zeroization) and `Debug` (exposing raw `H` in any `{:?}` log/panic output).
  2. `BioGhashBackend::ghash_aad_and_ct` (`ghash.rs:538-543`) unconditionally copies `key.h_words` into stack-local `job` **before** checking `total_blocks() >= min_blocks_for_offload && is_ready()`, leaving an unzeroized copy of $H$ on the stack on every GCM operation — even when falling back to `CtBmulGhash`.
- **Minimal Exact Fix**:
  Change `BioGhashJob` to borrow `&'a [u32; 4]` instead of copying `H`, remove `#[derive(Debug)]` (implement manual `Debug` redacting `h_words`), and only construct `BioGhashJob` when `self.transport.is_ready()` and the block count meets `min_blocks_for_offload`:
  ```rust
  #[derive(Clone, Copy)]
  pub struct BioGhashJob<'a> {
      pub h_words: &'a [u32; 4],
      pub aad: &'a [u8],
      pub ciphertext: &'a [u8],
      pub len_block: [u8; 16],
  }
  ```
  (And in `header_words`, document that callers pushing `[u32; 5]` to FIFO0 should zeroize the temporary or write `total_blocks()` followed by `job.h_words` directly to the FIFO register.)

---

### [LOW] PRO-06-03: Silent `u32` truncation in `BioGhashJob::total_blocks()` on 64-bit targets

- **Location**:
  - `crates/bao1x-zkne-sym/src/ghash.rs:378-382` (`BioGhashJob::total_blocks`)
  - `crates/bao1x-zkne-sym/src/ghash.rs:544` (`BioGhashBackend::ghash_aad_and_ct`)
- **BoringSSL Reference**:
  - `crypto/fipsmodule/aes/gcm.cc.inc:364-367, 413-417` (64-bit length tracking with overflow checks)
- **Details & Exploit / Failure Scenario**:
  `(aad_blks + ct_blks + 1) as u32` silently truncates to `u32` if `aad_blks + ct_blks + 1 > u32::MAX` (e.g., AAD $\ge 64\text{ GiB}$, which is permitted by `MAX_GCM_AAD_BYTES = 2^61 - 1`). While unreachable on 32-bit Baochip-1x (`usize == u32`, max slice length `2^31 - 1`), on 64-bit targets or host tests it causes `header_words()[0]` (`num_blocks`) to disagree with the actual number of blocks emitted by `for_each_block_words()`, causing a BIO FIFO protocol desynchronization or silent bypass of `min_blocks_for_offload`.
- **Minimal Exact Fix**:
  Return `Option<u32>` (via `u32::try_from(aad_blks + ct_blks + 1).ok()`) or `u64` from `total_blocks()`, and fall back to `CtBmulGhash` in `BioGhashBackend::ghash_aad_and_ct` if the block count exceeds `u32::MAX`.

---

### [LOW] PRO-06-04: `BioGhashJob::ciphertext_in_ifram()` boundary edge case and missing DMA alignment check

- **Location**:
  - `crates/bao1x-zkne-sym/src/ghash.rs:399-403` (`BioGhashJob::ciphertext_in_ifram`)
- **BoringSSL Reference**: N/A (Baochip-1x hardware-specific helper)
- **Details & Exploit / Failure Scenario**:
  `start >= 0x5000_0000 && end <= 0x5004_0000` returns `true` for a zero-length slice whose pointer sits at `0x5004_0000` (one byte past the end of IFRAM1). Additionally, it does not check 4-byte word alignment `(start & 3) == 0` required for RV32 / BIO AHB 32-bit DMA bursts.
- **Minimal Exact Fix**:
  ```rust
  pub fn ciphertext_in_ifram(&self) -> bool {
      if self.ciphertext.is_empty() {
          return false;
      }
      let start = self.ciphertext.as_ptr() as usize;
      let Some(end) = start.checked_add(self.ciphertext.len()) else {
          return false;
      };
      start >= 0x5000_0000 && end <= 0x5004_0000
  }
  ```
  (And document that BIO DMA transports must verify 4-byte alignment and handle trailing `< 16`-byte blocks.)

---

### [INFO] PRO-06-05: `pub fn ghash_length_block` wrapping multiplication and caller-enforced nonce uniqueness

- **Location**:
  - `crates/bao1x-zkne-sym/src/ghash.rs:59-66` (`ghash_length_block`)
  - `crates/bao1x-zkne-sym/src/gcm.rs:65-102` (`Aes128GcmKey::encrypt_*`)
- **BoringSSL Reference**:
  - `crypto/fipsmodule/aes/gcm.cc.inc:591-593` (length block after length check)
  - `crypto/fipsmodule/cipher/e_aes.cc.inc:888-900` (`EVP_aead_aes_128_gcm`) vs `1166-1200` (`aead_aes_gcm_tls13_sealv` nonce monotonicity enforcement)
- **Details**:
  1. `ghash_length_block` is `pub` and computes `(aad_len_bytes as u64).wrapping_mul(8)`. Within `gcm.rs`, `check_gcm_lengths` guarantees `aad_len < 2^61` and `ct_len <= 2^36 - 32`, so wrapping cannot occur. Documenting the `< 2^61` precondition on `ghash_length_block` prevents misuse by external callers on 64-bit platforms.
  2. `Aes128GcmKey` is a general-purpose AEAD primitive (matching BoringSSL's `EVP_aead_aes_128_gcm`) and does not internally enforce nonce uniqueness. Callers (such as the TLS 1.3 record layer) must strictly guarantee non-repeating 96-bit nonces per key.

---

## Line-by-Line Verification Checklist vs BoringSSL

| Property | `bao1x-zkne-sym` Location | BoringSSL Reference | Status |
| :--- | :--- | :--- | :--- |
| Constant-time `bmul32` (4-bit lanes, max sum 8) | `ghash.rs:250-267` | `gcm_nohw.cc.inc:153-179` | PASS |
| 2-level Karatsuba (`9 x bmul32`) | `ghash.rs:133-153, 271-281` | `gcm_nohw.cc.inc:181-193, 226-240` | PASS |
| Bit-order (`rev_bits_in_bytes`) & mod $x^{128}+x^7+x^2+x+1$ | `ghash.rs:155-168, 288-324` | NIST SP 800-38D §6.3 | PASS |
| Max payload length `(2^32 - 2) * 16` (`2^36 - 32` B) | `gcm.rs:18, 252` | `gcm.cc.inc:414, 500` | PASS |
| Max AAD length `2^61 - 1` B | `gcm.rs:21, 252` | `gcm.cc.inc:365` | PASS |
| Counter starts at `J0 = nonce \|\| 1`, GCTR at `2` | `gcm.rs:74, 99, 124, 151, 159` | `gcm.cc.inc:316-319, 345-347` | PASS |
| Constant-time tag comparison (`ct_eq_16`) | `gcm.rs:259-270` | `crypto/mem.cc:333-343`, `internal.h:265-286` | PASS |
| Verify-before-decrypt (no plaintext leak on forgery) | `gcm.rs:117-125, 144-152, 224-247` | `e_aes.cc.inc:857-868` (strictly stronger) | PASS |
| Key & subkey zeroization (`Aes128Key`, `CtBmulKey`, `BioGhashKey`) | `ghash.rs:116-130, 199-203, 510-518` | `crypto/mem.cc:307-317` | PASS (gap in `BioGhashJob` & `Aes128GcmKey` temporaries — PRO-06-01, PRO-06-02) |
| Baochip-1x errata (`BLEP-007`, RV32IMAC alignment/atomics) | `ghash.rs`, `gcm.rs` | N/A | PASS |
