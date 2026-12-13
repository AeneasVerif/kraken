/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.Rodata
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.BoringSsl.Spec
import LeanQbe.T.Examples.BoringSsl.Types
import LeanQbe.T.Examples.BoringSsl.LibCrypto
import LeanQbe.T.Examples.BoringSsl.Record
import LeanQbe.T.Examples.BoringSsl.KeySchedule
import LeanQbe.T.Examples.BoringSsl.Handshake
import LeanQbe.T.Examples.BoringSsl.FullMod
import LeanQbe.T.Examples.BoringSsl.ProofsCore
import LeanQbe.T.Examples.BoringSsl.ProofsHandshake
import LeanQbe.T.Examples.BoringSsl.Cert
import LeanQbe.T.Examples.BoringSsl.CertNative
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Types
meta import LeanQbe.T.Examples.BoringSsl.FullMod
meta import LeanQbe.T.Examples.BoringSsl.Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL TLS 1.3 Upstream Fidelity & 4-Way Parity Test (`BoringSslM3FidTest`)

Strict Strategy A arch-isolated C/C++ parity & `#assert_std3` test (`0` X64/Arm64 imports):
1. `checkEnvNoArm` + `checkEnvNoX64` compile-time arch-isolation gate.
2. Live C11 (`-std=c11`) & C++17 (`-std=c++17`) `_Static_assert` LP64 ABI oracle against
   `LeanQbe.T.Examples.BoringSsl.Types` (`SSL_HANDSHAKE` `2248` B, `SSL_TRANSCRIPT` `248` B,
   `SSL_AEAD_CTX` `608` B, `SSL_PROTOCOL_METHOD` `40` B, `EVP_MD` `56` B, `EVP_AEAD` `72` B).
3. Closed C++0 integration test module (`bsslDrvFullMod` linking `bsslTls13NativeMod`) exercising:
   - TLS 1.3 `HKDF-Expand-Label`, `EVP_MD`/`EVP_AEAD` `.data.rel.ro`, `CBS`/`CBB`, CT memeq/zero,
   - Record seal/open with inner content-type padding, bad-tag alert `-20`, key rotation cap `32`,
   - §4.4.3 `CertificateVerify` sig input, downgrade canary alert `-47`, HRR transcript
     `MessageHash`, full 1-RTT client flight to `BSSL_STATE_DONE`, `.data.rel.ro` dispatch,
     and `bssl_native_hs_probe` (`dead` absorption `-80` vs live `DONE` `1`).
4. 4-Way Differential Parity across `FlatInterpRo`, `FastInterp.RB64`, `PrintC` (C99 ASan+UBSan),
   and `PrintCpp` (C++20 sparse `Mem` & `-DTQBE_NATIVE_MEM=1` ASan+UBSan).
5. Kernel `#assert_std3` audit of `bsslTls13FullMod` / `Cert` / `CertNative` / DOIT & CT proofs.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslM3FidTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.ProofsCore
open LeanQbe.T.Examples.BoringSsl.ProofsHandshake
open LeanQbe.T.Examples.BoringSsl.Cert
open LeanQbe.T.Examples.BoringSsl.CertNative

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64/Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArm "BoringSslM3FidTest"
  checkEnvNoX64 "BoringSslM3FidTest"
end

/-! ## 2. Live C11 & C++17 LP64 Struct ABI Oracle -/

private def bsslAbiOracleC : String := "
#include <stddef.h>
#include <stdint.h>
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int32_t i32;
typedef int64_t i64;

struct CBS { const u8 *data; size_t len; };
struct cbb_buffer_st { u8 *buf; size_t len; size_t cap; u32 can_resize : 1; u32 error : 1; };
struct cbb_child_st {
  struct cbb_buffer_st *base; size_t offset; u8 pending_len_len; u32 pending_is_asn1 : 1;
};
union cbb_u_st { struct cbb_buffer_st base; struct cbb_child_st child; };
struct CBB { struct CBB *child; int8_t is_child; union cbb_u_st u; };
struct SHA256_CTX { u32 h[8]; u32 Nl; u32 Nh; u8 data[64]; u32 num; u32 md_len; };
struct SHA512_CTX {
  u64 h[8]; u64 Nl; u64 Nh; union { u64 d[16]; u8 p[128]; } u_p; unsigned num; unsigned md_len;
};
struct EVP_MD {
  int type; u32 md_size; u32 flags;
  void (*init)(void *);
  void (*update)(void *, const void *, size_t);
  void (*final_md)(void *, u8 *);
  void (*squeeze)(void *, u8 *, size_t);
  u32 block_size; u32 ctx_size;
};
struct EVP_MD_CTX { const struct EVP_MD *digest; void *md_data; void *pctx; u64 flags; };
struct CRYPTO_IOVEC { const u8 *in; u8 *out; size_t len; };
struct CRYPTO_IVEC { const u8 *in; size_t len; };
struct EVP_AEAD {
  u8 key_len; u8 nonce_len; u8 overhead; u8 max_overhead;
  i32 (*init)(void *, const u8 *, size_t, size_t);
  i32 (*init_with_direction)(void *, const u8 *, size_t, size_t, i32);
  void (*cleanup)(void *);
  i32 (*openv)(const u8 *, const struct CRYPTO_IOVEC *, size_t,
    const u8 *, const struct CRYPTO_IVEC *, size_t);
  i32 (*sealv)(const u8 *, const struct CRYPTO_IOVEC *, size_t,
    const u8 *, const struct CRYPTO_IVEC *, size_t);
  void *(*seal_scatter)(void);
  i32 (*open_gather)(void);
  u64 tag_len;
};
struct EVP_AEAD_CTX { const struct EVP_AEAD *aead; u8 state[560]; u64 tag_len; };
struct SSL_TRANSCRIPT {
  u8 *buffer; size_t buf_len; size_t buf_cap;
  const struct EVP_MD *hash; u8 hash_initialized; u8 sha256_state[208];
};
struct SSL_AEAD_CTX {
  u16 cipher_id; u16 version; u8 secret_len; u8 fixed_nonce_len;
  u8 variable_nonce_len; u8 xor_fixed_nonce; u64 seq;
  struct EVP_AEAD_CTX ctx; u8 fixed_nonce[12]; u32 _pad0;
};
struct SSL_HANDSHAKE;
struct SSL_PROTOCOL_METHOD {
  u8 is_dtls; u16 version;
  i32 (*expect_flight)(struct SSL_HANDSHAKE *);
  i32 (*set_read_state)(struct SSL_HANDSHAKE *, const u8 *, size_t);
  i32 (*set_write_state)(struct SSL_HANDSHAKE *, const u8 *, size_t);
  i32 (*do_handshake)(struct SSL_HANDSHAKE *, const u8 *, size_t, u8 *, size_t *);
};
struct SSL_X509_METHOD {
  i32 (*check_client_CA_list)(void *); void (*cert_clear)(void *);
  void (*cert_free)(void *); void (*session_clear)(void *);
  i32 (*verify_peer_cert)(struct SSL_HANDSHAKE *, const u8 *, size_t);
};
struct SSL_HANDSHAKE {
  u32 state; u32 wait; u16 cipher_id; u16 min_version; u16 max_version;
  u8 hash_len; u8 key_len; u8 in_handshake; u8 hrr_received;
  u8 cert_request_seen; u8 cert_verified; u8 finished_verified;
  u8 early_data_accepted; u8 need_peer_cert; u8 dead;
  u32 key_update_count; u32 last_alert;
  const struct SSL_PROTOCOL_METHOD *method;
  const struct SSL_X509_METHOD *x509_method;
  struct SSL_TRANSCRIPT transcript;
  struct SSL_AEAD_CTX read_aead;
  struct SSL_AEAD_CTX write_aead;
  u8 secret[48]; u8 early_traffic_secret[48];
  u8 client_handshake_secret[48]; u8 server_handshake_secret[48];
  u8 client_traffic_secret_0[48]; u8 server_traffic_secret_0[48];
  u8 exporter_secret[48]; u8 resumption_master_secret[48];
  u8 read_traffic_secret[48]; u8 write_traffic_secret[48];
  u8 expected_verify_data[48];
  u8 client_random[32]; u8 server_random[32];
  u8 ecdhe_private[32]; u8 ecdhe_public[32];
  u8 ecdhe_shared[32]; u8 peer_pubkey[32];
  u8 *work_buf; size_t work_cap;
};
#ifdef __cplusplus
#define SA(c, m) static_assert(c, m)
#else
#define SA(c, m) _Static_assert(c, m)
#endif
SA(sizeof(struct CBS) == 16, \"CBS\");
SA(sizeof(struct CBB) == 48, \"CBB\");
SA(sizeof(struct EVP_MD) == 56, \"EVP_MD\");
SA(sizeof(struct EVP_AEAD) == 72, \"EVP_AEAD\");
SA(sizeof(struct EVP_AEAD_CTX) == 576, \"EVP_AEAD_CTX\");
SA(sizeof(struct SSL_TRANSCRIPT) == 248, \"SSL_TRANSCRIPT\");
SA(sizeof(struct SSL_AEAD_CTX) == 608, \"SSL_AEAD_CTX\");
SA(sizeof(struct SSL_PROTOCOL_METHOD) == 40, \"SSL_PROTOCOL_METHOD\");
SA(sizeof(struct SSL_X509_METHOD) == 40, \"SSL_X509_METHOD\");
SA(sizeof(struct SSL_HANDSHAKE) == 2248, \"SSL_HANDSHAKE\");
SA(offsetof(struct SSL_HANDSHAKE, dead) == 23, \"dead\");
SA(offsetof(struct SSL_HANDSHAKE, method) == 32, \"method\");
SA(offsetof(struct SSL_HANDSHAKE, transcript) == 48, \"transcript\");
SA(offsetof(struct SSL_HANDSHAKE, read_aead) == 296, \"read_aead\");
SA(offsetof(struct SSL_HANDSHAKE, write_aead) == 904, \"write_aead\");
SA(offsetof(struct SSL_HANDSHAKE, work_cap) == 2240, \"work_cap\");
int main(void) { return 0; }
"

theorem bssl_handshake_struct_sizeof_2248 : SSL_HANDSHAKE.sizeof = 2248 := rfl

/-! ## 3. Closed C++0 End-to-End Integration Driver Module -/

run_cmd (elabCpp0RodataModule (some `bssl_drv) "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
void bssl_memzero_u8(u8 *dst, size_t n);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
void bssl_ct_zero_mask(u8 *buf, size_t n, u64 keep);
const EVP_MD *bssl_evp_sha256();
const EVP_MD *bssl_evp_sha384();
void bssl_cbs_init(CBS *cbs, const u8 *data, size_t len);
i32 bssl_cbs_get_u16(CBS *cbs, u16 *out);
i32 bssl_cbs_get_u24(CBS *cbs, u32 *out);
i32 bssl_cbb_init_fixed(CBB *cbb, u8 *buf, size_t cap);
i32 bssl_cbb_add_u16(CBB *cbb, u16 v);
i32 bssl_cbb_finish(CBB *cbb, u8 **out_data, size_t *out_len);
i32 bssl_tls13_hkdf_expand_label(u8 *out, size_t out_len, const EVP_MD *md,
                                 const CRYPTO_IVEC *secret, const CRYPTO_IVEC *label,
                                 const CRYPTO_IVEC *hash);
i32 bssl_hs_hkdf_extract(u16 cipher_id, u8 *out, const u8 *secret, size_t secret_len,
                         const u8 *salt, size_t salt_len);
i32 bssl_transcript_init(SSL_TRANSCRIPT *t, u8 *backing, size_t cap);
i32 bssl_transcript_init_hash(SSL_TRANSCRIPT *t, u16 cipher_id);
i32 bssl_transcript_update(SSL_TRANSCRIPT *t, const u8 *data, size_t len);
i32 bssl_transcript_get_hash(const SSL_TRANSCRIPT *t, u8 *out, size_t *out_len);
i32 bssl_tls13_init_key_schedule(SSL_HANDSHAKE *hs, const u8 *psk, size_t psk_len);
i32 bssl_tls13_advance_key_schedule(SSL_HANDSHAKE *hs, const u8 *in, size_t len);
i32 bssl_tls13_derive_handshake_secrets(SSL_HANDSHAKE *hs);
i32 bssl_tls13_set_read_state(SSL_HANDSHAKE *hs, const u8 *sec, size_t len);
i32 bssl_tls13_set_write_state(SSL_HANDSHAKE *hs, const u8 *sec, size_t len);
i32 bssl_tls13_rotate_traffic_key(SSL_HANDSHAKE *hs, i32 is_read);
i32 bssl_tls13_finished_mac(const SSL_HANDSHAKE *hs, u8 *out, size_t *out_len, i32 is_server);
i64 bssl_tls_seal_record(SSL_AEAD_CTX *actx, u64 ctype_and_pad,
                         const u8 *pt, size_t pt_len, u8 *out_rec, size_t *out_len);
i64 bssl_tls_open_record(SSL_AEAD_CTX *actx, const u8 *rec, size_t rec_len,
                         u8 *out_pt, size_t *out_len, u8 *out_type);
i32 bssl_tls13_cert_verify_sig_input(const SSL_HANDSHAKE *hs, i32 is_server,
                                      u8 *out146, size_t *out_len);
const SSL_PROTOCOL_METHOD *bssl_tls13_protocol_method();
i32 bssl_ssl_handshake_init(SSL_HANDSHAKE *hs, u16 cipher_id, u8 *tr_buf, size_t tr_cap,
                            const u8 *ch1, size_t ch1_len);
i32 bssl_ssl_run_handshake(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len,
                           u8 *out, size_t *out_len);
i64 bssl_native_hs_probe(const u8 *cfg, u8 *hs_scr, size_t *out_len_scr);
}

extern \"C\" u64 bssl_drv_crypto_kdf_impl(u8 *ws, CBB *cbb, CBS *cbs, SSL_TRANSCRIPT *tr,
                                       CRYPTO_IVEC *ivs, u8 **pp, size_t *lp, u16 *u16p,
                                       u64 mode) {
  (void)mode;
  u8 *buf = ws;
  u8 *buf2 = ws + 64;
  u8 *wire = ws + 128;
  u8 *sec = ws + 192;
  u8 *okm = ws + 256;
  u8 *tr_backing = ws + 320;
  u8 *digest = ws + 512;
  for (size_t i = 0; i < 32ULL; i++) buf[i] = static_cast<u8>(i + 1u);
  bssl_memcpy_u8(buf2, buf, 32ULL);
  if (bssl_ct_memeq(buf, buf2, 32ULL) != 1ULL) return 101ULL;
  buf2[17] ^= 1u;
  if (bssl_ct_memeq(buf, buf2, 32ULL) != 0ULL) return 102ULL;
  bssl_ct_zero_mask(buf2, 4ULL, 1ULL);
  if (buf2[0] != 1u) return 103ULL;
  bssl_ct_zero_mask(buf2, 4ULL, 0ULL);
  if (buf2[0] != 0u) return 104ULL;

  if (!bssl_cbb_init_fixed(cbb, wire, 16ULL)) return 105ULL;
  if (!bssl_cbb_add_u16(cbb, 0x0304u)) return 106ULL;
  *pp = nullptr;
  *lp = 0ULL;
  if (!bssl_cbb_finish(cbb, pp, lp) || *lp != 2ULL) return 107ULL;
  bssl_cbs_init(cbs, wire, *lp);
  *u16p = 0u;
  if (!bssl_cbs_get_u16(cbs, u16p) || *u16p != 0x0304u) return 108ULL;

  for (size_t i = 0; i < 32ULL; i++) sec[i] = static_cast<u8>(0xa0u + i);
  const EVP_MD *md256 = bssl_evp_sha256();
  const EVP_MD *md384 = bssl_evp_sha384();
  if (md256->md_size != 32u || md384->md_size != 48u) return 109ULL;

  ivs[0].in = sec; ivs[0].len = 32ULL;
  ivs[1].in = reinterpret_cast<const u8 *>(\"key\"); ivs[1].len = 3ULL;
  ivs[2].in = buf; ivs[2].len = 0ULL;
  if (!bssl_tls13_hkdf_expand_label(okm, 16ULL, md256, &ivs[0], &ivs[1], &ivs[2])) return 110ULL;
  if (bssl_tls13_hkdf_expand_label(okm, 300ULL, md256, &ivs[0], &ivs[1], &ivs[2]) != 0) {
    return 111ULL;
  }

  if (!bssl_transcript_init(tr, tr_backing, 128ULL)) return 112ULL;
  if (!bssl_transcript_update(tr, wire, 2ULL)) return 112ULL;
  if (!bssl_transcript_init_hash(tr, 0x1301u)) return 113ULL;
  *lp = 0ULL;
  if (!bssl_transcript_get_hash(tr, digest, lp) || *lp != 32ULL) return 114ULL;
  return 0x1111ULL;
}

extern \"C\" u64 bssl_drv_record_and_ks_impl(u8 *ws, SSL_HANDSHAKE *hs, size_t *lp, u8 *u8p,
                                           u64 mode) {
  (void)mode;
  u8 *tr_buf = ws;
  u8 *ch1 = ws + 256;
  u8 *share = ws + 320;
  u8 *pt = ws + 384;
  u8 *rec = ws + 448;
  u8 *pt_out = ws + 576;
  for (size_t i = 0; i < 8ULL; i++) ch1[i] = static_cast<u8>(i + 1u);
  if (!bssl_ssl_handshake_init(hs, 0x1301u, tr_buf, 256ULL, ch1, 8ULL)) return 201ULL;
  if (!bssl_transcript_init_hash(&hs->transcript, 0x1301u)) return 201ULL;
  if (!bssl_tls13_init_key_schedule(hs, nullptr, 0ULL)) return 202ULL;
  for (size_t i = 0; i < 32ULL; i++) share[i] = static_cast<u8>(0x55u + i);
  if (!bssl_tls13_advance_key_schedule(hs, share, 32ULL)) return 203ULL;
  if (!bssl_tls13_derive_handshake_secrets(hs)) return 204ULL;
  if (!bssl_tls13_set_write_state(hs, &hs->client_handshake_secret[0], 32ULL)) return 205ULL;
  if (!bssl_tls13_set_read_state(hs, &hs->client_handshake_secret[0], 32ULL)) return 206ULL;

  for (size_t i = 0; i < 12ULL; i++) pt[i] = static_cast<u8>(0x30u + i);
  *lp = 0ULL;
  u64 ctype_pad = (3ULL << 8) | 22ULL;
  if (bssl_tls_seal_record(&hs->write_aead, ctype_pad, pt, 12ULL, rec, lp) != 1) return 207ULL;
  size_t rec_len = *lp;
  *lp = 0ULL;
  *u8p = 0u;
  if (bssl_tls_open_record(&hs->read_aead, rec, rec_len, pt_out, lp, u8p) != 1) return 208ULL;
  if (*lp != 12ULL || *u8p != 22u) return 209ULL;
  if (bssl_ct_memeq(pt, pt_out, 12ULL) != 1ULL) return 210ULL;

  rec[12] ^= 0xffu;
  if (bssl_tls_open_record(&hs->read_aead, rec, rec_len, pt_out, lp, u8p) != -20) return 211ULL;

  for (size_t i = 0; i < 32ULL; i++) hs->read_traffic_secret[i] = share[i];
  if (mode == 0ULL) {
    for (size_t k = 0; k < 32ULL; k++) {
      if (bssl_tls13_rotate_traffic_key(hs, 1) != 1) return 212ULL;
    }
    if (bssl_tls13_rotate_traffic_key(hs, 1) != 0) return 213ULL;
  } else {
    if (bssl_tls13_rotate_traffic_key(hs, 1) != 1) return 212ULL;
  }
  return 0x2222ULL;
}

static const u8 k_drv_hrr_r[32] = {
  0xcfu, 0x21u, 0xadu, 0x74u, 0xe5u, 0x9au, 0x61u, 0x11u,
  0xbeu, 0x1du, 0x8cu, 0x02u, 0x1eu, 0x65u, 0xb8u, 0x91u,
  0xc2u, 0xa2u, 0x11u, 0x16u, 0x7au, 0xbbu, 0x8cu, 0x5eu,
  0x07u, 0x9eu, 0x09u, 0xe2u, 0xc8u, 0xa8u, 0x33u, 0x9cu
};

static void fill_sh_msg(u8 *sh, const u8 *rand32, const u8 *pub32, u8 has_ks) {
  sh[0] = 2u;
  size_t body_len = (has_ks != 0u) ? 86ULL : 52ULL;
  sh[1] = 0u; sh[2] = 0u; sh[3] = static_cast<u8>(body_len);
  sh[4] = 0x03u; sh[5] = 0x03u;
  bssl_memcpy_u8(sh + 6, rand32, 32ULL);
  sh[38] = 0u;
  sh[39] = 0x13u; sh[40] = 0x01u;
  sh[41] = 0u;
  u16 exts_len = (has_ks != 0u) ? 46u : 12u;
  sh[42] = 0u; sh[43] = static_cast<u8>(exts_len);
  sh[44] = 0u; sh[45] = 43u; sh[46] = 0u; sh[47] = 2u; sh[48] = 0x03u; sh[49] = 0x04u;
  sh[50] = 0u; sh[51] = 51u;
  if (has_ks != 0u) {
    sh[52] = 0u; sh[53] = 36u;
    sh[54] = 0u; sh[55] = 0x1du;
    sh[56] = 0u; sh[57] = 32u;
    bssl_memcpy_u8(sh + 58, pub32, 32ULL);
  } else {
    sh[52] = 0u; sh[53] = 2u;
    sh[54] = 0u; sh[55] = 0x1du;
  }
}

extern \"C\" u64 bssl_drv_handshake_fsm_impl(u8 *ws, SSL_HANDSHAKE *hs, size_t *lp, u64 mode) {
  u8 *tr_buf = ws;
  u8 *ch1 = ws + 1024;
  u8 *pub = ws + 1088;
  u8 *rand32 = ws + 1152;
  u8 *sh = ws + 1216;
  u8 *out_buf = ws + 1344;
  u8 *ee = ws + 1472;
  u8 *cert = ws + 1504;
  u8 *sig_in = ws + 1536;
  u8 *cv = ws + 1728;
  u8 *sf = ws + 1760;
  u8 *hs_scr = ws + 1824;
  for (size_t i = 0; i < 16ULL; i++) ch1[i] = static_cast<u8>(0x10u + i);

  if (mode == 0ULL) {
    if (!bssl_ssl_handshake_init(hs, 0x1301u, tr_buf, 1024ULL, ch1, 16ULL)) return 301ULL;
    for (size_t i = 0; i < 32ULL; i++) hs->ecdhe_private[i] = static_cast<u8>(i + 1u);
    bssl_memzero_u8(pub, 32ULL);
    pub[0] = 9u;
    for (size_t i = 0; i < 32ULL; i++) rand32[i] = static_cast<u8>(0x70u + i);
    fill_sh_msg(sh, rand32, pub, 1u);
    *lp = 0ULL;
    if (bssl_ssl_run_handshake(hs, sh, 90ULL, out_buf, lp) != 1) return 302ULL;
    if (hs->state != BSSL_STATE_READ_ENCRYPTED_EXTENSIONS) return 303ULL;

    ee[0] = 8u; ee[1] = 0u; ee[2] = 0u; ee[3] = 2u; ee[4] = 0u; ee[5] = 0u;
    if (bssl_ssl_run_handshake(hs, ee, 6ULL, out_buf, lp) != 1) return 304ULL;

    cert[0] = 11u; cert[1] = 0u; cert[2] = 0u; cert[3] = 10u;
    cert[4] = 0u; cert[5] = 0u; cert[6] = 0u; cert[7] = 6u;
    cert[8] = 0u; cert[9] = 0u; cert[10] = 1u; cert[11] = 0xabu;
    cert[12] = 0u; cert[13] = 0u;
    if (bssl_ssl_run_handshake(hs, cert, 14ULL, out_buf, lp) != 1) return 305ULL;
    if (hs->cert_verified != 1u) return 306ULL;

    *lp = 0ULL;
    if (!bssl_tls13_cert_verify_sig_input(hs, 1, sig_in, lp)) return 307ULL;
    if (*lp != 130ULL || sig_in[0] != 0x20u || sig_in[97] != 0u) return 308ULL;

    cv[0] = 15u; cv[1] = 0u; cv[2] = 0u; cv[3] = 8u;
    cv[4] = 0x04u; cv[5] = 0x03u; cv[6] = 0u; cv[7] = 4u;
    cv[8] = 1u; cv[9] = 2u; cv[10] = 3u; cv[11] = 4u;
    if (bssl_ssl_run_handshake(hs, cv, 12ULL, out_buf, lp) != 1) return 309ULL;

    sf[0] = 20u; sf[1] = 0u; sf[2] = 0u; sf[3] = 32u;
    *lp = 0ULL;
    if (!bssl_tls13_finished_mac(hs, sf + 4, lp, 1) || *lp != 32ULL) return 310ULL;
    if (bssl_ssl_run_handshake(hs, sf, 36ULL, out_buf, lp) != 1) return 311ULL;
    if (hs->state != BSSL_STATE_DONE || hs->finished_verified != 1u || *lp != 36ULL) {
      return 312ULL;
    }
    bssl_memzero_u8(hs_scr, 2248ULL);
    out_buf[0] = 0u; out_buf[1] = 14u;
    if (bssl_native_hs_probe(out_buf, hs_scr, lp) != 1) return 313ULL;
    out_buf[0] = 1u; out_buf[1] = 0u;
    if (bssl_native_hs_probe(out_buf, hs_scr, lp) != -80) return 314ULL;
    return 0x3333ULL;
  }
  if (!bssl_ssl_handshake_init(hs, 0x1301u, tr_buf, 1024ULL, ch1, 16ULL)) return 315ULL;
  bssl_memzero_u8(pub, 32ULL); pub[0] = 9u;
  for (size_t i = 0; i < 24ULL; i++) rand32[i] = 1u;
  rand32[24] = 0x44u; rand32[25] = 0x4fu; rand32[26] = 0x57u; rand32[27] = 0x4eu;
  rand32[28] = 0x47u; rand32[29] = 0x52u; rand32[30] = 0x44u; rand32[31] = 0x01u;
  fill_sh_msg(sh, rand32, pub, 1u);
  *lp = 0ULL;
  if (bssl_ssl_run_handshake(hs, sh, 90ULL, out_buf, lp) != -47) return 316ULL;
  if (!bssl_ssl_handshake_init(hs, 0x1301u, tr_buf, 1024ULL, ch1, 16ULL)) return 317ULL;
  fill_sh_msg(sh, &k_drv_hrr_r[0], pub, 0u);
  if (bssl_ssl_run_handshake(hs, sh, 56ULL, out_buf, lp) != 1) return 318ULL;
  if (hs->state != BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR || hs->hrr_received != 1u) return 319ULL;
  if (bssl_ssl_run_handshake(hs, sh, 56ULL, out_buf, lp) != -10) return 320ULL;
  return 0x4444ULL;
}
" (forceExpose := true) (emitWf := true) (realFnPtr := true))

private def bsslDrvKdfFn : Fn :=
  let body : Func [i64] [i64] := fun _ _ (mode, ()) =>
    .stackalloc 4096 16 (ts := [i64]) (fun ws done =>
      .stackalloc 48 16 (ts := [i64]) (fun cbb done1 =>
        .stackalloc 16 16 (ts := [i64]) (fun cbs done2 =>
          .stackalloc 248 16 (ts := [i64]) (fun tr done3 =>
            .stackalloc 48 16 (ts := [i64]) (fun ivs done4 =>
              .stackalloc 8 16 (ts := [i64]) (fun pp done5 =>
                .stackalloc 8 16 (ts := [i64]) (fun lp done6 =>
                  .stackalloc 8 16 (ts := [i64]) (fun u16p done7 =>
                    .call "bssl_drv_crypto_kdf_impl"
                      (as := [i64, i64, i64, i64, i64, i64, i64, i64, i64]) (bs := [i64])
                      (.var ws, .var cbb, .var cbs, .var tr, .var ivs,
                        .var pp, .var lp, .var u16p, .var mode, ()) fun (r, ()) =>
                      .jump done7 (.var r, ()))
                  fun (r, ()) => .jump done6 (.var r, ()))
                fun (r, ()) => .jump done5 (.var r, ()))
              fun (r, ()) => .jump done4 (.var r, ()))
            fun (r, ()) => .jump done3 (.var r, ()))
          fun (r, ()) => .jump done2 (.var r, ()))
        fun (r, ()) => .jump done1 (.var r, ()))
      fun (r, ()) => .jump done (.var r, ()))
    fun (r, ()) => .ret (.var r, ())
  { name := "bssl_drv_crypto_kdf", as := [i64], rs := [i64], body }

private def bsslDrvRecordKsFn : Fn :=
  let body : Func [i64] [i64] := fun _ _ (mode, ()) =>
    .stackalloc 4096 16 (ts := [i64]) (fun ws done =>
      .stackalloc 2248 16 (ts := [i64]) (fun hs done1 =>
        .stackalloc 8 16 (ts := [i64]) (fun lp done2 =>
          .stackalloc 8 16 (ts := [i64]) (fun u8p done3 =>
            .call "bssl_drv_record_and_ks_impl" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
              (.var ws, .var hs, .var lp, .var u8p, .var mode, ()) fun (r, ()) =>
              .jump done3 (.var r, ()))
          fun (r, ()) => .jump done2 (.var r, ()))
        fun (r, ()) => .jump done1 (.var r, ()))
      fun (r, ()) => .jump done (.var r, ()))
    fun (r, ()) => .ret (.var r, ())
  { name := "bssl_drv_record_and_ks", as := [i64], rs := [i64], body }

private def bsslDrvHandshakeFsmFn : Fn :=
  let body : Func [i64] [i64] := fun _ _ (mode, ()) =>
    .stackalloc 4096 16 (ts := [i64]) (fun ws done =>
      .stackalloc 2248 16 (ts := [i64]) (fun hs done1 =>
        .stackalloc 8 16 (ts := [i64]) (fun lp done2 =>
          .call "bssl_drv_handshake_fsm_impl" (as := [i64, i64, i64, i64]) (bs := [i64])
            (.var ws, .var hs, .var lp, .var mode, ()) fun (r, ()) =>
            .jump done2 (.var r, ()))
        fun (r, ()) => .jump done1 (.var r, ()))
      fun (r, ()) => .jump done (.var r, ()))
    fun (r, ()) => .ret (.var r, ())
  { name := "bssl_drv_handshake_fsm", as := [i64], rs := [i64], body }

private def bsslDrvFullMod : Module :=
  ⟨bsslTls13NativeMod.fns ++ bssl_drv_fns ++
      [bsslDrvKdfFn, bsslDrvRecordKsFn, bsslDrvHandshakeFsmFn],
   [], [], bsslTls13NativeMod.rodata ++ bssl_drv_rodata⟩

/-! ## 4. 4-Way Parity Execution (`FlatInterpRo`, `RB64`, `PrintC`, `PrintCpp`) -/

private def runFlat1 (M : Module) (fn : Sym) (a : BitVec 64) : Except String (BitVec 64) :=
  match interpModuleRoFullAuto M 500000 fn [i64] [i64] (a, ()) ∅ with
  | .ok (r, ()) _ => .ok r
  | .outOfFuel => .error "outOfFuel"
  | .ub => .error "ub"
  | _ => .error "exit"

private def checkFlatRoParity : IO Unit := do
  let chk (fn : Sym) (arg : BitVec 64) (exp : BitVec 64) : IO Unit := do
    match runFlat1 bsslDrvFullMod fn arg with
    | .ok v =>
      if v != exp then
        throw <| IO.userError s!"FlatInterpRo mismatch on {fn}({arg}): got {v}, expected {exp}"
    | .error e =>
      throw <| IO.userError s!"FlatInterpRo failed ({e}) on {fn}({arg})"
  chk "bssl_drv_crypto_kdf" 0#64 0x1111#64
  chk "bssl_drv_handshake_fsm" 1#64 0x4444#64

private def checkRB64Parity : IO Unit := do
  let roBase : UInt64 := 4096
  let (roBA, _, roSize) ← match materializeRodataBytes bsslDrvFullMod roBase with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"materializeRodataBytes failed: {e}"
  let spLo := FastInterp.stackAlignUp (4096 + roSize) 16
  let spInit := UInt64.ofNat (FastInterp.stackAlignUp (spLo + 131072) 16)
  let mem0 ← match initMemRo ByteArray.empty roBA roBase spInit with
    | .ok m => pure m
    | .error e => throw <| IO.userError s!"initMemRo failed: {e}"
  let prog ← match compileRo bsslDrvFullMod roBase spInit with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"compileRo failed: {repr e}"
  let pp := packProg prog
  if hchk : checkPacked prog pp = true then
    let chk (fn : Sym) (args : List UInt64) (exp : UInt64) : IO Unit := do
      let idx ← match prog.findFn fn with
        | some i => pure i
        | none => throw <| IO.userError s!"findFn missing: {fn}"
      let info ← match prog.fns[idx]? with
        | some inf => pure inf
        | none => throw <| IO.userError s!"fns[{idx}] missing"
      let s0 := initVMState info args mem0
      match VM.checkSafeHalts prog 2000000 s0 with
      | none => throw <| IO.userError s!"VM.checkSafeHalts failed on {fn}({args})"
      | some ⟨hs⟩ =>
        let (outs, _) := runPackedSafe prog pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
        match outs with
        | [r] =>
          if r != exp then
            throw <| IO.userError s!"RB64 mismatch on {fn}({args}): got {r}, expected {exp}"
        | rs =>
          throw <| IO.userError s!"RB64 arity mismatch on {fn}: {rs}"
    chk "bssl_drv_crypto_kdf" [0] 0x1111
    chk "bssl_drv_record_and_ks" [1] 0x2222
    chk "bssl_drv_handshake_fsm" [1] 0x4444
  else
    throw <| IO.userError "checkPacked failed"

private def drvMainC : String := "
int main(void) {
  uint64_t r1 = bssl_drv_crypto_kdf(0ULL);
  if (r1 != 0x1111ULL) return (int)(r1 & 0xffULL);
  uint64_t r2 = bssl_drv_record_and_ks(0ULL);
  if (r2 != 0x2222ULL) return (int)(r2 & 0xffULL);
  uint64_t r2b = bssl_drv_record_and_ks(1ULL);
  if (r2b != 0x2222ULL) return (int)(r2b & 0xffULL);
  uint64_t r3 = bssl_drv_handshake_fsm(0ULL);
  if (r3 != 0x3333ULL) return (int)(r3 & 0xffULL);
  uint64_t r4 = bssl_drv_handshake_fsm(1ULL);
  if (r4 != 0x4444ULL) return (int)(r4 & 0xffULL);
  return 0;
}
"

private def drvMainCpp : String := "
int main() {
  ::tqbe::Mem mem;
  if (bssl_drv_crypto_kdf(mem, ::tqbe::bits<64>(0)).data != 0x1111ULL) return 1;
  if (bssl_drv_record_and_ks(mem, ::tqbe::bits<64>(0)).data != 0x2222ULL) return 2;
  if (bssl_drv_record_and_ks(mem, ::tqbe::bits<64>(1)).data != 0x2222ULL) return 5;
  if (bssl_drv_handshake_fsm(mem, ::tqbe::bits<64>(0)).data != 0x3333ULL) return 3;
  if (bssl_drv_handshake_fsm(mem, ::tqbe::bits<64>(1)).data != 0x4444ULL) return 4;
  return 0;
}
"

private def findTool (envVar : String) (cands : List String) : IO (Option String) := do
  if let some fromEnv ← IO.getEnv envVar then
    let t := fromEnv.trimAscii.toString
    if !t.isEmpty then return some t
  for c in cands do
    let out ← IO.Process.output { cmd := "which", args := #[c] }
    if out.exitCode == 0 then
      return some out.stdout.trimAscii.toString
  return none

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed (rc={out.exitCode}):\n{out.stderr}\n{out.stdout}"
  return out.stdout

#eval show IO Unit from do
  checkRB64Parity
  let some cc ← findTool "CC" ["gcc", "clang", "cc"]
    | throw <| IO.userError "No C compiler found"
  let some cxx ← findTool "CXX" ["g++", "clang++"]
    | throw <| IO.userError "No C++ compiler found"
  let rtInc := "LeanQbe/T/Runtime"
  IO.FS.withTempDir fun dir => do
    let abiC := dir / "bssl_abi.c"
    let abiCpp := dir / "bssl_abi.cc"
    IO.FS.writeFile abiC bsslAbiOracleC
    IO.FS.writeFile abiCpp bsslAbiOracleC
    let _ ← runCmdChecked "C11 ABI" cc
      #["-std=c11", "-Wall", "-Wextra", "-Werror", abiC.toString, "-o", (dir / "abi_c").toString]
    let _ ← runCmdChecked "C11 ABI run" (dir / "abi_c").toString #[]
    let _ ← runCmdChecked "C++17 ABI" cxx
      #["-std=c++17", "-Wall", "-Wextra", "-Werror", abiCpp.toString,
        "-o", (dir / "abi_cc").toString]
    let _ ← runCmdChecked "C++17 ABI run" (dir / "abi_cc").toString #[]

    let cCode ← match PrintC.ppTModule bsslDrvFullMod with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"PrintC failed: {e}"
    let cSrc := dir / "bssl_drv.c"
    let cBin := dir / "bssl_drv_c"
    IO.FS.writeFile cSrc (cCode ++ "\n" ++ drvMainC)
    let _ ← runCmdChecked "PrintC build" cc
      #["-std=c99", "-O1", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        "-fsanitize=address,undefined", s!"-I{rtInc}", cSrc.toString, "-o", cBin.toString]
    let _ ← runCmdChecked "PrintC run" cBin.toString #[]

    let cppCode ← match PrintCpp.ppTModule bsslDrvFullMod with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"PrintCpp failed: {e}"
    let cppSrc := dir / "bssl_drv.cpp"
    IO.FS.writeFile cppSrc (cppCode ++ "\n" ++ drvMainCpp)
    for (tag, extra) in [("sparse", #[]), ("native", #["-DTQBE_NATIVE_MEM=1"])] do
      let binP := dir / s!"bssl_drv_cpp_{tag}"
      let _ ← runCmdChecked s!"PrintCpp {tag} build" cxx
        (#["-std=c++20", "-O1", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
           "-fsanitize=address,undefined", s!"-I{rtInc}"] ++ extra ++
         #[cppSrc.toString, "-o", binP.toString])
      let _ ← runCmdChecked s!"PrintCpp {tag} run" binP.toString #[]
  checkFlatRoParity

/-! ## 5. Kernel `#assert_std3` Audits -/

#assert_std3 bssl_handshake_struct_sizeof_2248
#assert_std3 bsslTls13FullMod_ok
#assert_std3 bsslTls13FullMod_no_callTables
#assert_std3 bsslTls13FullMod_uses_callInd
#assert_std3 bsslTls13FullMod_has_relocs
#assert_std3 bsslTls13ArmPureMod_noRelocs
#assert_std3 bssl_lc_core_doit
#assert_std3 bssl_lc_evp_doit
#assert_std3 bssl_rec_doit
#assert_std3 bssl_ct_memeq_ct
#assert_std3 bssl_memzero_u8_nonvacuous
#assert_std3 bssl_dead_absorbing_nonvacuous
#assert_std3 bssl_expect_flight_ct_nonvacuous
#assert_std3 bssl_x509_short_reject_nonvacuous
#assert_std3 bsslExpectFlight_armPure_callSpec
#assert_std3 bsslHsProbe_native_callSpec

end LeanQbeTest.T.BoringSslM3FidTest
