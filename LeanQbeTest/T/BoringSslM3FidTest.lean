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
import LeanQbe.T.Examples.BoringSsl.Spec.Ref
import LeanQbe.T.Examples.BoringSsl.Spec.Core
import LeanQbe.T.Examples.BoringSsl.Src.Header
import LeanQbe.T.Examples.BoringSsl.Src.Full
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
import LeanQbe.T.Examples.BoringSsl.Proofs.Ct
import LeanQbe.T.Examples.BoringSsl.Cert
import LeanQbe.T.Examples.BoringSsl.CertNative
import LeanQbe.T.Examples.BoringSsl.CertProtocol
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Examples.BoringSsl.Src.Full
meta import LeanQbe.T.Examples.BoringSsl.Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL TLS 1.3 Upstream Fidelity & 4-Way Parity Test (`BoringSslM3FidTest`)

Strict Strategy A arch-isolated C/C++ parity & `#assert_std3` test (`0` X64/Arm64 imports):
1. `checkEnvNoArm` + `checkEnvNoX64` compile-time arch-isolation gate.
2. Live C11 (`-std=c11`) & C++17 (`-std=c++17`) `_Static_assert` LP64 ABI oracle against
   `LeanQbe.T.Examples.BoringSsl.Src.Header` (`SSL_HANDSHAKE` `2752` B, `SSL_TRANSCRIPT` `248` B,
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
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Ct
open LeanQbe.T.Examples.BoringSsl.Cert
open LeanQbe.T.Examples.BoringSsl.CertNative
open LeanQbe.T.Examples.BoringSsl.CertProtocol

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
  u64 h[8]; u16 num; u16 md_len; u32 bytes_so_far_high; u64 bytes_so_far_low; u8 p[128];
};
struct EVP_MD {
  int type; u32 md_size; u32 flags;
  void (*init)(void *);
  void (*update)(void *, const void *, size_t);
  void (*final_md)(void *, u8 *);
  void (*squeeze)(void *, u8 *, size_t);
  u32 block_size; u32 ctx_size;
};
union evp_md_data_u { u8 md_data[240]; u64 alignment; };
struct EVP_MD_CTX {
  union evp_md_data_u u; const struct EVP_MD *digest; void *pctx; void *pctx_ops;
};
struct CRYPTO_IOVEC { u8 *out; const u8 *in; size_t len; };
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
  const struct EVP_MD *md; u32 active_hash_type; u32 error;
  size_t buffer_len; size_t buffer_cap; u8 *buffer; u8 hash[208];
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
  u8 trusted_root_pubkey[32]; u8 legacy_session_id[32];
  u8 has_trusted_root; u8 legacy_session_id_len;
  u16 hrr_group; u8 consec_ccs_count; u8 ch1_sent;
  u8 peer_alert_received; u8 hrr_had_cookie;
  u16 hrr_cookie_len; u8 hrr_cookie[126];
  u8 is_server; u8 key_update_pending; u8 empty_record_count; u8 warning_alert_count;
  u8 ccs_sent; u8 hs_has_unprocessed; u8 sni_len; u8 alpn_len;
  u16 selected_group; u16 negotiated_sig_alg; u16 ch_exts_sent_mask; u16 _pad_flags;
  u8 ecdhe_public_p256[65]; u8 peer_ecdhe_p256[65]; u8 _pad_p256[6];
  u8 sni[64]; u8 alpn[32];
  u8 *hs_buf; size_t hs_buf_len; size_t hs_buf_cap;
  u8 *read_buf; size_t read_buf_len; size_t read_buf_cap; size_t hs_read_off;
};
struct BSSL_BIO_MEM {
  u8 *buf; size_t cap; size_t rd; size_t wr; u32 flags; u32 eof;
};
struct BSSL_SERVER_CRED {
  const u8 *cert_der; size_t cert_der_len; u8 priv_seed[32]; u8 pubkey[32];
};
struct SSL_SERVER_CTX {
  struct SSL_HANDSHAKE hs; struct BSSL_SERVER_CRED cred;
  struct BSSL_BIO_MEM *rbio; struct BSSL_BIO_MEM *wbio;
  u32 srv_state; u32 send_ccs; u8 *in_buf; size_t in_len; size_t in_cap;
};
#ifdef __cplusplus
#define SA(c, m) static_assert(c, m)
#else
#define SA(c, m) _Static_assert(c, m)
#endif
SA(sizeof(struct CBS) == 16, \"CBS\");
SA(sizeof(struct CBB) == 48, \"CBB\");
SA(sizeof(struct EVP_MD) == 56, \"EVP_MD\");
SA(sizeof(struct EVP_MD_CTX) == 264, \"EVP_MD_CTX\");
SA(sizeof(struct EVP_AEAD) == 72, \"EVP_AEAD\");
SA(sizeof(struct EVP_AEAD_CTX) == 576, \"EVP_AEAD_CTX\");
SA(sizeof(struct SSL_TRANSCRIPT) == 248, \"SSL_TRANSCRIPT\");
SA(sizeof(struct SSL_AEAD_CTX) == 608, \"SSL_AEAD_CTX\");
SA(sizeof(struct SSL_PROTOCOL_METHOD) == 40, \"SSL_PROTOCOL_METHOD\");
SA(sizeof(struct SSL_X509_METHOD) == 40, \"SSL_X509_METHOD\");
SA(sizeof(struct SSL_HANDSHAKE) == 2752, \"SSL_HANDSHAKE\");
SA(sizeof(struct BSSL_BIO_MEM) == 40, \"BSSL_BIO_MEM\");
SA(sizeof(struct BSSL_SERVER_CRED) == 80, \"BSSL_SERVER_CRED\");
SA(sizeof(struct SSL_SERVER_CTX) == 2880, \"SSL_SERVER_CTX\");
SA(offsetof(struct SHA512_CTX, num) == 64, \"SHA512_CTX.num\");
SA(offsetof(struct SHA512_CTX, bytes_so_far_low) == 72, \"SHA512_CTX.low\");
SA(offsetof(struct SHA512_CTX, p) == 80, \"SHA512_CTX.p\");
SA(offsetof(struct SSL_TRANSCRIPT, buffer_len) == 16, \"SSL_TRANSCRIPT.buffer_len\");
SA(offsetof(struct SSL_TRANSCRIPT, buffer) == 32, \"SSL_TRANSCRIPT.buffer\");
SA(offsetof(struct SSL_TRANSCRIPT, hash) == 40, \"SSL_TRANSCRIPT.hash\");
SA(offsetof(struct SSL_HANDSHAKE, dead) == 23, \"dead\");
SA(offsetof(struct SSL_HANDSHAKE, method) == 32, \"method\");
SA(offsetof(struct SSL_HANDSHAKE, transcript) == 48, \"transcript\");
SA(offsetof(struct SSL_HANDSHAKE, read_aead) == 296, \"read_aead\");
SA(offsetof(struct SSL_HANDSHAKE, write_aead) == 904, \"write_aead\");
SA(offsetof(struct SSL_HANDSHAKE, work_cap) == 2240, \"work_cap\");
SA(offsetof(struct SSL_SERVER_CTX, rbio) == 2832, \"SSL_SERVER_CTX.rbio\");
SA(offsetof(struct SSL_SERVER_CTX, srv_state) == 2848, \"SSL_SERVER_CTX.srv_state\");
int main(void) { return 0; }
"

theorem bssl_handshake_struct_sizeof_2752 : SSL_HANDSHAKE.sizeof = 2752 := rfl

/-! ## 3. Closed C++0 End-to-End Integration Driver Module -/

cpp0_rodata! (wf := false, real_fnptr := true, expose := true) bssl_drv "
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
i32 bssl_ssl_set_trusted_root(SSL_HANDSHAKE *hs, const u8 *root_pk32);
i32 bssl_ssl_run_handshake(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len,
                           u8 *out, size_t *out_len);
i64 bssl_native_hs_probe(const u8 *cfg, u8 *hs_scr, size_t *out_len_scr);
const SSL_PROTOCOL_METHOD *bssl_tls13_server_protocol_method();
i32 bssl_bio_mem_init(BSSL_BIO_MEM *bio, u8 *buf, size_t cap);
i32 bssl_bio_mem_bwrite(void *b, const u8 *d, i32 l);
i32 bssl_bio_mem_bread(void *b, u8 *d, i32 l);
i64 bssl_bio_mem_ctrl(void *b, i32 cmd, i64 larg, void *parg);
i32 bssl_ed25519_sign(const u8 *priv_seed32, const u8 *msg, size_t msg_len, u8 *out_sig64);
i32 bssl_ed25519_verify(const u8 *pub32, const u8 *msg, size_t msg_len, const u8 *sig64);
i32 bssl_x509_verify_ed25519_der(const u8 *cert_der, size_t cert_len,
                                 const u8 *issuer_pub32, u8 *out_pub32);
i32 bssl_tls13_build_client_hello_rec(SSL_HANDSHAKE *hs, const u8 *sess_id, size_t sid_len,
                                      u8 *out_rec, size_t *out_rec_len, size_t out_cap);
i32 bssl_tls13_client_recv_record(SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
                                  u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_app_send_record(SSL_HANDSHAKE *hs, const u8 *pt, size_t pt_len,
                               u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_send_key_update(SSL_HANDSHAKE *hs, u8 req_upd,
                               u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_app_recv_record(SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
                               u8 *out_pt, size_t *out_len);
i32 bssl_tls13_server_init(SSL_SERVER_CTX *ctx, u8 *tr_buf, size_t tr_cap,
                           u8 *work_buf, size_t work_cap, const BSSL_SERVER_CRED *cred);
i32 bssl_tls13_server_step(SSL_SERVER_CTX *ctx, const u8 *in, size_t in_len,
                           u8 *out, size_t *out_len);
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
  if (bssl_tls13_hkdf_expand_label(okm, 8161ULL, md256, &ivs[0], &ivs[1], &ivs[2]) != 0) {
    return 111ULL;
  }

  if (!bssl_transcript_init(tr, tr_backing, 128ULL)) return 112ULL;
  if (!bssl_transcript_update(tr, wire, 2ULL)) return 112ULL;
  if (!bssl_transcript_init_hash(tr, 0x1301u)) return 113ULL;
  *lp = 0ULL;
  if (!bssl_transcript_get_hash(tr, digest, lp) || *lp != 32ULL) return 114ULL;

  BSSL_BIO_MEM *bio = reinterpret_cast<BSSL_BIO_MEM *>(ws + 640);
  u8 *bmem = ws + 704;
  u8 *bout = ws + 768;
  if (bssl_bio_mem_init(bio, bmem, 16ULL) != 1) return 115ULL;
  if (bssl_bio_mem_bread(bio, bout, 4) != -1) return 116ULL;
  if (bssl_bio_mem_bwrite(bio, wire, 2) != 2) return 117ULL;
  if (bssl_bio_mem_ctrl(bio, BSSL_BIO_CTRL_PENDING, 0, nullptr) != 2) return 118ULL;
  if (bssl_bio_mem_bread(bio, bout, 8) != 2 || bout[0] != 0x03u || bout[1] != 0x04u) {
    return 119ULL;
  }
  if (bssl_bio_mem_ctrl(bio, BSSL_BIO_CTRL_SET_CLOSE, 1, nullptr) != 1) return 120ULL;
  if (bssl_bio_mem_ctrl(bio, BSSL_BIO_CTRL_EOF, 0, nullptr) != 1) return 120ULL;
  if (bssl_bio_mem_bread(bio, bout, 4) != 0) return 120ULL;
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

static const u8 k_drv_ed25519_seed[32] = {
  0x9du, 0x61u, 0xb1u, 0x9du, 0xefu, 0xd5u, 0xa6u, 0x0bu,
  0xa8u, 0x44u, 0xafu, 0x49u, 0x2eu, 0xc2u, 0xccu, 0x44u,
  0x44u, 0x9cu, 0x56u, 0x97u, 0xb3u, 0x26u, 0x91u, 0x97u,
  0x03u, 0xbau, 0xc0u, 0x31u, 0xcau, 0xe7u, 0xf6u, 0x05u
};

static const u8 k_drv_ed25519_pub[32] = {
  0x74u, 0xeeu, 0xd9u, 0xbfu, 0x0cu, 0x48u, 0x92u, 0x1cu,
  0x83u, 0x13u, 0x18u, 0xe3u, 0xbcu, 0xa0u, 0x9au, 0x60u,
  0xa6u, 0xe7u, 0xbeu, 0x5cu, 0x60u, 0xedu, 0xffu, 0xd1u,
  0x6bu, 0x1fu, 0x53u, 0x7eu, 0x61u, 0x1fu, 0x45u, 0x1bu
};

static i32 drv_build_ed25519_x509(u8 *der, size_t *out_len) {
  size_t p = 0ULL;
  der[p] = 0x30u; der[p + 1] = 0x81u; der[p + 2] = 171u; p = p + 3ULL;
  size_t tbs_off = p;
  der[p] = 0x30u; der[p + 1] = 95u; p = p + 2ULL;
  der[p] = 0xa0u; der[p + 1] = 3u; der[p + 2] = 0x02u;
  der[p + 3] = 1u; der[p + 4] = 2u; p = p + 5ULL;
  der[p] = 0x02u; der[p + 1] = 1u; der[p + 2] = 1u; p = p + 3ULL;
  der[p] = 0x30u; der[p + 1] = 5u; der[p + 2] = 0x06u; der[p + 3] = 3u;
  der[p + 4] = 0x2bu; der[p + 5] = 0x65u; der[p + 6] = 0x70u; p = p + 7ULL;
  der[p] = 0x30u; der[p + 1] = 0u; p = p + 2ULL;
  der[p] = 0x30u; der[p + 1] = 30u;
  der[p + 2] = 0x17u; der[p + 3] = 13u;
  bssl_memcpy_u8(der + p + 4, reinterpret_cast<const u8 *>(\"260101000000Z\"), 13ULL);
  der[p + 17] = 0x17u; der[p + 18] = 13u;
  bssl_memcpy_u8(der + p + 19, reinterpret_cast<const u8 *>(\"360101000000Z\"), 13ULL);
  p = p + 32ULL;
  der[p] = 0x30u; der[p + 1] = 0u; p = p + 2ULL;
  der[p] = 0x30u; der[p + 1] = 42u;
  der[p + 2] = 0x30u; der[p + 3] = 5u; der[p + 4] = 0x06u; der[p + 5] = 3u;
  der[p + 6] = 0x2bu; der[p + 7] = 0x65u; der[p + 8] = 0x70u;
  der[p + 9] = 0x03u; der[p + 10] = 33u; der[p + 11] = 0u;
  bssl_memcpy_u8(der + p + 12, &k_drv_ed25519_pub[0], 32ULL);
  p = p + 44ULL;
  size_t tbs_len = p - tbs_off;
  der[p] = 0x30u; der[p + 1] = 5u; der[p + 2] = 0x06u; der[p + 3] = 3u;
  der[p + 4] = 0x2bu; der[p + 5] = 0x65u; der[p + 6] = 0x70u; p = p + 7ULL;
  der[p] = 0x03u; der[p + 1] = 65u; der[p + 2] = 0u; p = p + 3ULL;
  if (!bssl_ed25519_sign(&k_drv_ed25519_seed[0], der + tbs_off, tbs_len, der + p)) return 0;
  p = p + 64ULL;
  *out_len = p;
  return 1;
}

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
    if (!bssl_ssl_set_trusted_root(hs, &k_drv_ed25519_pub[0])) return 301ULL;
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

    u8 *der = cert + 11;
    *lp = 0ULL;
    if (!drv_build_ed25519_x509(der, lp) || *lp != 174ULL) return 305ULL;
    size_t der_len = *lp;
    size_t e_len = 3ULL + der_len + 2ULL;
    size_t body_len = 1ULL + 3ULL + e_len;
    cert[0] = 11u; cert[1] = 0u; cert[2] = 0u; cert[3] = static_cast<u8>(body_len);
    cert[4] = 0u;
    cert[5] = 0u; cert[6] = 0u; cert[7] = static_cast<u8>(e_len);
    cert[8] = 0u; cert[9] = 0u; cert[10] = static_cast<u8>(der_len);
    cert[11 + der_len] = 0u; cert[12 + der_len] = 0u;
    if (bssl_ssl_run_handshake(hs, cert, 4ULL + body_len, out_buf, lp) != 1) return 305ULL;
    if (hs->cert_verified != 1u) return 306ULL;
    if (bssl_ct_memeq(&hs->peer_pubkey[0], &k_drv_ed25519_pub[0], 32ULL) != 1ULL) return 306ULL;

    *lp = 0ULL;
    if (!bssl_tls13_cert_verify_sig_input(hs, 1, sig_in, lp)) return 307ULL;
    if (*lp != 130ULL || sig_in[0] != 0x20u || sig_in[97] != 0u) return 308ULL;

    cv[0] = 15u; cv[1] = 0u; cv[2] = 0u; cv[3] = 68u;
    cv[4] = 0x08u; cv[5] = 0x07u; cv[6] = 0u; cv[7] = 64u;
    if (!bssl_ed25519_sign(&k_drv_ed25519_seed[0], sig_in, 130ULL, cv + 8)) return 309ULL;
    if (bssl_ssl_run_handshake(hs, cv, 72ULL, out_buf, lp) != 1) return 309ULL;

    sf[0] = 20u; sf[1] = 0u; sf[2] = 0u; sf[3] = 32u;
    *lp = 0ULL;
    if (!bssl_tls13_finished_mac(hs, sf + 4, lp, 1) || *lp != 32ULL) return 310ULL;
    if (bssl_ssl_run_handshake(hs, sf, 36ULL, out_buf, lp) != 1) return 311ULL;
    if (hs->state != BSSL_STATE_DONE || hs->finished_verified != 1u || *lp != 36ULL) {
      return 312ULL;
    }
    bssl_memzero_u8(hs_scr, 2752ULL);
    out_buf[0] = 0u; out_buf[1] = 14u;
    if (bssl_native_hs_probe(out_buf, hs_scr, lp) != 1) return 313ULL;
    out_buf[0] = 1u; out_buf[1] = 0u;
    if (bssl_native_hs_probe(out_buf, hs_scr, lp) != -80) return 314ULL;
    return 0x3333ULL;
  }
  if (!bssl_ssl_handshake_init(hs, 0x1301u, tr_buf, 1024ULL, ch1, 16ULL)) return 315ULL;
  bssl_memzero_u8(pub, 32ULL); pub[0] = 9u;
  for (size_t i = 0; i < 32ULL; i++) rand32[i] = 1u;
  fill_sh_msg(sh, rand32, pub, 1u);
  sh[41] = 1u;
  *lp = 0ULL;
  if (bssl_ssl_run_handshake(hs, sh, 90ULL, out_buf, lp) != -50) return 316ULL;
  if (!bssl_ssl_handshake_init(hs, 0x1301u, tr_buf, 1024ULL, ch1, 16ULL)) return 317ULL;
  fill_sh_msg(sh, rand32, pub, 1u);
  sh[49] = 0x03u;
  if (bssl_ssl_run_handshake(hs, sh, 90ULL, out_buf, lp) != -70) return 317ULL;
  if (!bssl_ssl_handshake_init(hs, 0x1301u, tr_buf, 1024ULL, ch1, 16ULL)) return 317ULL;
  fill_sh_msg(sh, rand32, pub, 1u);
  sh[50] = 0u; sh[51] = 0x10u;
  if (bssl_ssl_run_handshake(hs, sh, 90ULL, out_buf, lp) != -110) return 317ULL;
  if (!bssl_ssl_handshake_init(hs, 0x1301u, tr_buf, 1024ULL, ch1, 16ULL)) return 317ULL;
  hs->selected_group = 0x0017u;
  fill_sh_msg(sh, &k_drv_hrr_r[0], pub, 0u);
  if (bssl_ssl_run_handshake(hs, sh, 56ULL, out_buf, lp) != 1) return 318ULL;
  if (hs->state != BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR || hs->hrr_received != 1u) return 319ULL;
  if (bssl_ssl_run_handshake(hs, sh, 56ULL, out_buf, lp) != -10) return 320ULL;
  return 0x4444ULL;
}
"

cpp0_rodata! (wf := false, real_fnptr := true, expose := true) bssl_drv_wb "
#include \"bssl_tls13.hpp\"

extern \"C\" {
void bssl_memcpy_u8(u8 *dst, const u8 *src, size_t n);
u64 bssl_ct_memeq(const u8 *a, const u8 *b, size_t n);
i32 bssl_ed25519_sign(const u8 *priv_seed32, const u8 *msg, size_t msg_len, u8 *out_sig64);
const SSL_PROTOCOL_METHOD *bssl_tls13_server_protocol_method();
i32 bssl_tls13_build_client_hello_rec(SSL_HANDSHAKE *hs, const u8 *sess_id, size_t sid_len,
                                      u8 *out_rec, size_t *out_rec_len, size_t out_cap);
i32 bssl_tls13_client_recv_record(SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
                                  u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_app_send_record(SSL_HANDSHAKE *hs, const u8 *pt, size_t pt_len,
                               u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_send_key_update(SSL_HANDSHAKE *hs, u8 req_upd,
                               u8 *out_rec, size_t *out_rec_len);
i32 bssl_tls13_app_recv_record(SSL_HANDSHAKE *hs, const u8 *rec, size_t rec_len,
                               u8 *out_pt, size_t *out_len);
i32 bssl_tls13_server_init(SSL_SERVER_CTX *ctx, u8 *tr_buf, size_t tr_cap,
                           u8 *work_buf, size_t work_cap, const BSSL_SERVER_CRED *cred);
i32 bssl_tls13_server_step(SSL_SERVER_CTX *ctx, const u8 *in, size_t in_len,
                           u8 *out, size_t *out_len);
i32 bssl_ssl_handshake_init(SSL_HANDSHAKE *hs, u16 cipher_id, u8 *tr_buf, size_t tr_cap,
                            const u8 *ch1, size_t ch1_len);
i32 bssl_ssl_set_trusted_root(SSL_HANDSHAKE *hs, const u8 *root_pk32);
}

static const u8 k_wb_ed25519_seed[32] = {
  0x9du, 0x61u, 0xb1u, 0x9du, 0xefu, 0xd5u, 0xa6u, 0x0bu,
  0xa8u, 0x44u, 0xafu, 0x49u, 0x2eu, 0xc2u, 0xccu, 0x44u,
  0x44u, 0x9cu, 0x56u, 0x97u, 0xb3u, 0x26u, 0x91u, 0x97u,
  0x03u, 0xbau, 0xc0u, 0x31u, 0xcau, 0xe7u, 0xf6u, 0x05u
};

static const u8 k_wb_ed25519_pub[32] = {
  0x74u, 0xeeu, 0xd9u, 0xbfu, 0x0cu, 0x48u, 0x92u, 0x1cu,
  0x83u, 0x13u, 0x18u, 0xe3u, 0xbcu, 0xa0u, 0x9au, 0x60u,
  0xa6u, 0xe7u, 0xbeu, 0x5cu, 0x60u, 0xedu, 0xffu, 0xd1u,
  0x6bu, 0x1fu, 0x53u, 0x7eu, 0x61u, 0x1fu, 0x45u, 0x1bu
};

static i32 wb_build_ed25519_x509(u8 *der, size_t *out_len) {
  size_t p = 0ULL;
  der[p] = 0x30u; der[p + 1] = 0x81u; der[p + 2] = 171u; p = p + 3ULL;
  size_t tbs_off = p;
  der[p] = 0x30u; der[p + 1] = 95u; p = p + 2ULL;
  der[p] = 0xa0u; der[p + 1] = 3u; der[p + 2] = 0x02u;
  der[p + 3] = 1u; der[p + 4] = 2u; p = p + 5ULL;
  der[p] = 0x02u; der[p + 1] = 1u; der[p + 2] = 1u; p = p + 3ULL;
  der[p] = 0x30u; der[p + 1] = 5u; der[p + 2] = 0x06u; der[p + 3] = 3u;
  der[p + 4] = 0x2bu; der[p + 5] = 0x65u; der[p + 6] = 0x70u; p = p + 7ULL;
  der[p] = 0x30u; der[p + 1] = 0u; p = p + 2ULL;
  der[p] = 0x30u; der[p + 1] = 30u;
  der[p + 2] = 0x17u; der[p + 3] = 13u;
  bssl_memcpy_u8(der + p + 4, reinterpret_cast<const u8 *>(\"260101000000Z\"), 13ULL);
  der[p + 17] = 0x17u; der[p + 18] = 13u;
  bssl_memcpy_u8(der + p + 19, reinterpret_cast<const u8 *>(\"360101000000Z\"), 13ULL);
  p = p + 32ULL;
  der[p] = 0x30u; der[p + 1] = 0u; p = p + 2ULL;
  der[p] = 0x30u; der[p + 1] = 42u;
  der[p + 2] = 0x30u; der[p + 3] = 5u; der[p + 4] = 0x06u; der[p + 5] = 3u;
  der[p + 6] = 0x2bu; der[p + 7] = 0x65u; der[p + 8] = 0x70u;
  der[p + 9] = 0x03u; der[p + 10] = 33u; der[p + 11] = 0u;
  bssl_memcpy_u8(der + p + 12, &k_wb_ed25519_pub[0], 32ULL);
  p = p + 44ULL;
  size_t tbs_len = p - tbs_off;
  der[p] = 0x30u; der[p + 1] = 5u; der[p + 2] = 0x06u; der[p + 3] = 3u;
  der[p + 4] = 0x2bu; der[p + 5] = 0x65u; der[p + 6] = 0x70u; p = p + 7ULL;
  der[p] = 0x03u; der[p + 1] = 65u; der[p + 2] = 0u; p = p + 3ULL;
  if (!bssl_ed25519_sign(&k_wb_ed25519_seed[0], der + tbs_off, tbs_len, der + p)) return 0;
  p = p + 64ULL;
  *out_len = p;
  return 1;
}

static i32 wb_setup(u8 *ws, SSL_HANDSHAKE *cli, SSL_SERVER_CTX *srv,
                    BSSL_SERVER_CRED *cred, size_t der_len) {
  cred->cert_der = ws + 8192; cred->cert_der_len = der_len;
  bssl_memcpy_u8(&cred->priv_seed[0], &k_wb_ed25519_seed[0], 32ULL);
  bssl_memcpy_u8(&cred->pubkey[0], &k_wb_ed25519_pub[0], 32ULL);
  if (bssl_tls13_server_init(srv, ws + 4096, 2048ULL, ws + 6144, 2048ULL, cred) != 1) return 503;
  if (!bssl_ssl_handshake_init(cli, 0x1302u, ws, 2048ULL, nullptr, 0ULL)) return 504;
  if (!bssl_ssl_set_trusted_root(cli, &k_wb_ed25519_pub[0])) return 504;
  cli->work_buf = ws + 2048; cli->work_cap = 2048ULL;
  for (size_t i = 0; i < 32ULL; i++) {
    cli->ecdhe_private[i] = static_cast<u8>(0x21u + i);
    cli->client_random[i] = static_cast<u8>(0x41u + i);
    srv->hs.ecdhe_private[i] = static_cast<u8>(0x61u + i);
    srv->hs.server_random[i] = static_cast<u8>(0x81u + i);
  }
  return 1;
}

static i32 wb_loop(SSL_HANDSHAKE *cli, SSL_SERVER_CTX *srv, const u8 *srv_wire,
                   size_t wire_len, u8 *cfin_rec, size_t *lp) {
  size_t pos = 0ULL;
  srv->in_len = 0ULL;
  while (pos < wire_len) {
    if (pos + 5ULL > wire_len) return 507;
    size_t rlen = 5ULL + (static_cast<size_t>(srv_wire[pos + 3]) << 8 |
                          static_cast<size_t>(srv_wire[pos + 4]));
    if (pos + rlen > wire_len) return 508;
    *lp = 0ULL;
    i32 rrc = bssl_tls13_client_recv_record(cli, srv_wire + pos, rlen, cfin_rec, lp);
    if (rrc < 0) return 100 - rrc;
    if (*lp > 0ULL) srv->in_len = *lp;
    pos = pos + rlen;
  }
  return 1;
}

static i32 wb_app_and_key_update(SSL_HANDSHAKE *cli, SSL_SERVER_CTX *srv,
                                 u8 *rec_buf, u8 *pt_buf, size_t *lp) {
  const u8 *msg1 = reinterpret_cast<const u8 *>(\"hello-from-cli\");
  *lp = 0ULL;
  if (bssl_tls13_app_send_record(cli, msg1, 14ULL, rec_buf, lp) != 1) return 513;
  size_t rec_len = *lp;
  *lp = 0ULL;
  if (bssl_tls13_app_recv_record(&srv->hs, rec_buf, rec_len, pt_buf, lp) != 1 || *lp != 14ULL) {
    return 514;
  }
  if (bssl_ct_memeq(pt_buf, msg1, 14ULL) != 1ULL) return 515;

  *lp = 0ULL;
  if (bssl_tls13_send_key_update(cli, 1u, rec_buf, lp) != 1) return 516;
  size_t ku_len = *lp;
  *lp = 0ULL;
  if (bssl_tls13_app_recv_record(&srv->hs, rec_buf, ku_len, pt_buf, lp) != 2 || *lp == 0ULL) {
    return 517;
  }
  size_t ack_len = *lp;
  *lp = 0ULL;
  if (bssl_tls13_app_recv_record(cli, pt_buf, ack_len, rec_buf, lp) != 2 || *lp != 0ULL) {
    return 518;
  }
  const u8 *msg2 = reinterpret_cast<const u8 *>(\"post-keyupdate\");
  *lp = 0ULL;
  if (bssl_tls13_app_send_record(&srv->hs, msg2, 14ULL, rec_buf, lp) != 1) return 519;
  rec_len = *lp;
  *lp = 0ULL;
  if (bssl_tls13_app_recv_record(cli, rec_buf, rec_len, pt_buf, lp) != 1 || *lp != 14ULL) {
    return 520;
  }
  if (bssl_ct_memeq(pt_buf, msg2, 14ULL) != 1ULL) return 521;
  return 1;
}

extern \"C\" u64 bssl_drv_wire_loopback_impl(u8 *ws, SSL_HANDSHAKE *cli, SSL_SERVER_CTX *srv,
                                             BSSL_SERVER_CRED *cred, size_t *lp) {
  u8 *der = ws + 8192;
  u8 *ch_rec = ws + 8448;
  u8 *srv_wire = ws + 9216;
  u8 *cfin_rec = ws + 13568;
  u8 *pt_buf = ws + 14080;
  *lp = 0ULL;
  if (!wb_build_ed25519_x509(der, lp)) return 501ULL;
  i32 s0 = wb_setup(ws, cli, srv, cred, *lp);
  if (s0 != 1) return static_cast<u64>(s0);
  if (bssl_tls13_server_protocol_method()->do_handshake(&srv->hs, ch_rec, 0ULL, srv_wire, lp) !=
      -static_cast<i32>(BSSL_AD_DECODE_ERROR)) {
    return 502ULL;
  }
  s0 = wb_setup(ws, cli, srv, cred, cred->cert_der_len);
  if (s0 != 1) return static_cast<u64>(s0);
  *lp = 0ULL;
  if (bssl_tls13_build_client_hello_rec(cli, nullptr, 0ULL, ch_rec, lp, 512ULL) != 1) return 505ULL;
  size_t ch_len = *lp;
  *lp = 0ULL;
  if (bssl_tls13_server_step(srv, ch_rec, ch_len, srv_wire, lp) != 1) return 506ULL;
  i32 lrc = wb_loop(cli, srv, srv_wire, *lp, cfin_rec, lp);
  if (lrc != 1) return static_cast<u64>(lrc);
  if (cli->state != BSSL_STATE_DONE || srv->in_len == 0ULL) return 510ULL;
  size_t cpos = 0ULL;
  while (cpos < srv->in_len) {
    if (cpos + 5ULL > srv->in_len) return 511ULL;
    size_t clen = 5ULL + (static_cast<size_t>(cfin_rec[cpos + 3]) << 8 |
                          static_cast<size_t>(cfin_rec[cpos + 4]));
    if (cpos + clen > srv->in_len) return 511ULL;
    *lp = 0ULL;
    i32 src = bssl_tls13_server_step(srv, cfin_rec + cpos, clen, pt_buf, lp);
    if (src < 0) return 511ULL;
    cpos = cpos + clen;
  }
  if (srv->hs.state != BSSL_STATE_DONE) return 512ULL;
  i32 arc = wb_app_and_key_update(cli, srv, cfin_rec, pt_buf, lp);
  if (arc != 1) return static_cast<u64>(arc);
  return 0x5555ULL;
}
"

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
      .stackalloc 2752 16 (ts := [i64]) (fun hs done1 =>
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
    .stackalloc 4608 16 (ts := [i64]) (fun ws done =>
      .stackalloc 2752 16 (ts := [i64]) (fun hs done1 =>
        .stackalloc 8 16 (ts := [i64]) (fun lp done2 =>
          .call "bssl_drv_handshake_fsm_impl" (as := [i64, i64, i64, i64]) (bs := [i64])
            (.var ws, .var hs, .var lp, .var mode, ()) fun (r, ()) =>
            .jump done2 (.var r, ()))
        fun (r, ()) => .jump done1 (.var r, ()))
      fun (r, ()) => .jump done (.var r, ()))
    fun (r, ()) => .ret (.var r, ())
  { name := "bssl_drv_handshake_fsm", as := [i64], rs := [i64], body }

private def bsslDrvWireLoopbackFn : Fn :=
  let body : Func [i64] [i64] := fun _ _ (_mode, ()) =>
    .stackalloc 20480 16 (ts := [i64]) (fun ws done =>
      .stackalloc 2752 16 (ts := [i64]) (fun cli done1 =>
        .stackalloc 2880 16 (ts := [i64]) (fun srv done2 =>
          .stackalloc 80 16 (ts := [i64]) (fun cred done3 =>
            .stackalloc 8 16 (ts := [i64]) (fun lp done4 =>
              .call "bssl_drv_wire_loopback_impl" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                (.var ws, .var cli, .var srv, .var cred, .var lp, ()) fun (r, ()) =>
                .jump done4 (.var r, ()))
            fun (r, ()) => .jump done3 (.var r, ()))
          fun (r, ()) => .jump done2 (.var r, ()))
        fun (r, ()) => .jump done1 (.var r, ()))
      fun (r, ()) => .jump done (.var r, ()))
    fun (r, ()) => .ret (.var r, ())
  { name := "bssl_drv_wire_loopback", as := [i64], rs := [i64], body }

private def bsslDrvFullMod : Module :=
  ⟨bsslTls13NativeMod.fns ++ bssl_drv_fns ++ bssl_drv_wb_fns ++
      [bsslDrvKdfFn, bsslDrvRecordKsFn, bsslDrvHandshakeFsmFn, bsslDrvWireLoopbackFn],
   [], [], bsslTls13NativeMod.rodata ++ bssl_drv_rodata ++ bssl_drv_wb_rodata⟩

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
  uint64_t r5 = bssl_drv_wire_loopback(0ULL);
  if (r5 != 0x5555ULL) return (int)(r5 & 0xffULL);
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
  if (bssl_drv_wire_loopback(mem, ::tqbe::bits<64>(0)).data != 0x5555ULL) return 6;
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

#assert_std3 bssl_handshake_struct_sizeof_2752
#assert_std3 bsslTls13FullMod_calls_ro_wf_ok
#assert_std3 bsslTls13FullMod_no_callTables
#assert_std3 bsslTls13FullMod_uses_callInd
#assert_std3 bsslTls13FullMod_has_relocs
#assert_std3 bsslTls13NativeMod_strat_ok
#assert_std3 bssl_lc_core_doit
#assert_std3 bssl_lc_evp_doit
#assert_std3 bssl_rec_doit
#assert_std3 bsslTls13FullMod_doit
#assert_std3 bssl_ct_memeq_ct
#assert_std3 bssl_tls13_expect_flight_ct
#assert_std3 bssl_memzero_u8_nonvacuous
#assert_std3 bssl_obs_ct_nonvacuous
#assert_std3 bssl_fail_closed_ct_nonvacuous
#assert_std3 bssl_tls_seal_record_nonvacuous
#assert_std3 bssl_tls_open_record_valid_padded_nonvacuous
#assert_std3 bssl_ssl_run_handshake_wp
#assert_std3 bssl_x509_verify_peer_cert_wp
#assert_std3 bsslExpectFlight_native_callSpec
#assert_std3 bsslHsProbe_native_callSpec
#assert_std3 bsslTlsRecord_seal_open_roundtrip

end LeanQbeTest.T.BoringSslM3FidTest
