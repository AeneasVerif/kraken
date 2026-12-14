/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Upstream BoringSSL LP64 Struct Layouts & Header Definitions (`BoringSsl.Types`)

Registers `"bssl_tls13.hpp"` via `cpp0_header!` and generates `c0_record_bytes!` layout views
via `cpp0_record_bytes!` for upstream-faithful BoringSSL LP64 data structures:
- `CBS` (`16` B) & `CBB` (`48` B, `cbb_buffer_st` `32` B / `cbb_child_st` `24` B)
- `SHA256_CTX` (`112` B) & `SHA512_CTX` (`208` B)
- `EVP_MD` (`56` B), `EVP_MD_CTX` (`264` B), `EVP_AEAD` (`72` B), `EVP_AEAD_CTX` (`576` B)
- `BIO_METHOD` (`72` B), `CRYPTO_IOVEC` (`24` B), `CRYPTO_IVEC` (`16` B)
- `SSL_TRANSCRIPT` (`248` B), `SSL_AEAD_CTX` (`608` B), `SSL_PROTOCOL_METHOD` (`40` B),
  `SSL_X509_METHOD` (`40` B), and `SSL_HANDSHAKE` (`2752` B).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Types

open LeanQbe.T

public section

cpp0_header! "bssl_tls13.hpp" "
#ifndef BSSL_TLS13_HPP
#define BSSL_TLS13_HPP

// ---- Upstream BoringSSL Crypto Bytestring / Builder (ssl/ & crypto/bytestring/) ----
struct CBS {
  const u8 *data;
  size_t len;
};

struct cbb_buffer_st {
  u8 *buf;
  size_t len;
  size_t cap;
  u32 can_resize : 1;
  u32 error : 1;
};

struct cbb_child_st {
  cbb_buffer_st *base;
  size_t offset;
  u8 pending_len_len;
  u32 pending_is_asn1 : 1;
};

union cbb_u_st {
  cbb_buffer_st base;
  cbb_child_st child;
};

struct CBB {
  CBB *child;
  i8 is_child;
  cbb_u_st u;
};

// ---- Upstream Digest Contexts & Methods (crypto/fipsmodule/digest/internal.h) ----
struct SHA256_CTX {
  u32 h[8];
  u32 Nl;
  u32 Nh;
  u8 data[64];
  u32 num;
  u32 md_len;
};

struct SHA512_CTX {
  u64 h[8];
  u16 num;
  u16 md_len;
  u32 bytes_so_far_high;
  u64 bytes_so_far_low;
  u8 p[128];
};

union bssl_hash_ctx_u {
  SHA256_CTX sha256;
  SHA512_CTX sha512;
  u8 raw[208];
};

struct EVP_MD {
  i32 type;
  u32 md_size;
  u32 flags;
  void (*init)(u8 *ctx);
  void (*update)(u8 *ctx, const u8 *data, size_t count);
  void (*final_md)(u8 *md, u8 *ctx);
  void (*squeeze)(u8 *out, u8 *ctx, size_t len);
  u32 block_size;
  u32 ctx_size;
};

union evp_md_data_u {
  u8 md_data[240];
  u64 alignment;
};

struct EVP_MD_CTX {
  evp_md_data_u u;
  const EVP_MD *digest;
  void *pctx;
  void *pctx_ops;
};

// ---- Upstream AEAD Contexts & Methods (crypto/fipsmodule/cipher/internal.h) ----
struct CRYPTO_IOVEC {
  u8 *out;
  const u8 *in;
  size_t len;
};

struct CRYPTO_IVEC {
  const u8 *in;
  size_t len;
};

struct EVP_AEAD {
  u8 key_len;
  u8 nonce_len;
  u8 overhead;
  u8 max_tag_len;
  i32 (*init)(u8 *ctx, const u8 *key, size_t key_len, size_t tag_len);
  i32 (*init_with_direction)(u8 *ctx, const u8 *key, size_t key_len,
                             size_t tag_len, i32 dir);
  void (*cleanup)(u8 *ctx);
  i32 (*openv)(const u8 *ctx, const CRYPTO_IOVEC *iovecs, size_t num_iovecs,
               const u8 *nonce, const CRYPTO_IVEC *ad, size_t num_ad);
  i32 (*sealv)(const u8 *ctx, const CRYPTO_IOVEC *iovecs, size_t num_iovecs,
               const u8 *nonce, const CRYPTO_IVEC *ad, size_t num_ad);
  i32 (*openv_detached)(const u8 *ctx, const CRYPTO_IOVEC *iovecs, size_t num_iovecs,
                        const u8 *nonce, const u8 *tag, size_t tag_len);
  i32 (*get_iv)(const u8 *ctx, const u8 **out_iv, size_t *out_len);
  size_t (*tag_len)(const u8 *ctx, size_t in_len, size_t extra_in_len);
};

struct EVP_AEAD_CTX {
  const EVP_AEAD *aead;
  u64 state[70];
  u8 tag_len;
};

// ---- Upstream BIO_METHOD (crypto/bio/internal.h:42-52) ----
struct BIO_METHOD {
  i32 type;
  i32 (*bwrite)(void *bio, const u8 *data, i32 len);
  i32 (*bwrite_ex)(void *bio, const u8 *data, size_t len, size_t *written);
  i32 (*bread)(void *bio, u8 *data, i32 len);
  i32 (*bgets)(void *bio, u8 *buf, i32 len);
  i64 (*ctrl)(void *bio, i32 cmd, i64 larg, void *parg);
  i32 (*create)(void *bio);
  i32 (*destroy)(void *bio);
  i64 (*callback_ctrl)(void *bio, i32 cmd, void *fp);
};

// -- frontend-blocked [C0PP-GAP-003]: fixed arrays replace Span/UniquePtr
// ---- Upstream SSL_TRANSCRIPT / SSL_AEAD_CTX / SSL_HANDSHAKE (ssl/internal.h) ----
struct SSL_TRANSCRIPT {
  const EVP_MD *md;
  u32 active_hash_type;
  u32 error;
  size_t buffer_len;
  size_t buffer_cap;
  u8 *buffer;
  bssl_hash_ctx_u hash;
};

struct SSL_AEAD_CTX {
  u16 cipher_id;
  u16 version;
  u8 secret_len;
  u8 fixed_nonce_len;
  u8 variable_nonce_len;
  u8 xor_fixed_nonce;
  u64 seq;
  EVP_AEAD_CTX ctx;
  u8 fixed_nonce[12];
  u32 _pad0;
};

struct SSL_HANDSHAKE;

struct SSL_PROTOCOL_METHOD {
  u8 is_dtls;
  u16 version;
  i32 (*expect_flight)(SSL_HANDSHAKE *hs);
  i32 (*set_read_state)(SSL_HANDSHAKE *hs, const u8 *secret, size_t len);
  i32 (*set_write_state)(SSL_HANDSHAKE *hs, const u8 *secret, size_t len);
  i32 (*do_handshake)(SSL_HANDSHAKE *hs, const u8 *in, size_t in_len,
                      u8 *out, size_t *out_len);
};

struct SSL_X509_METHOD {
  i32 (*check_client_CA_list)(void *hs);
  void (*cert_clear)(void *cert);
  void (*cert_free)(void *cert);
  void (*session_clear)(void *sess);
  i32 (*verify_peer_cert)(SSL_HANDSHAKE *hs, const u8 *cert_der, size_t len);
};

// Client handshake states (`ssl/tls13_client.cc` `enum client_hs_state_t`)
static constexpr u32 BSSL_STATE_READ_SERVER_HELLO = 0u;
static constexpr u32 BSSL_STATE_SEND_SECOND_CLIENT_HELLO = 1u;
static constexpr u32 BSSL_STATE_READ_SERVER_HELLO_AFTER_HRR = 2u;
static constexpr u32 BSSL_STATE_READ_ENCRYPTED_EXTENSIONS = 3u;
static constexpr u32 BSSL_STATE_READ_CERTIFICATE_REQUEST = 4u;
static constexpr u32 BSSL_STATE_READ_SERVER_CERTIFICATE = 5u;
static constexpr u32 BSSL_STATE_READ_SERVER_CERTIFICATE_VERIFY = 6u;
static constexpr u32 BSSL_STATE_READ_SERVER_FINISHED = 7u;
static constexpr u32 BSSL_STATE_SEND_END_OF_EARLY_DATA = 8u;
static constexpr u32 BSSL_STATE_SEND_CLIENT_ENCRYPTED_EXTENSIONS = 9u;
static constexpr u32 BSSL_STATE_SEND_CLIENT_CERTIFICATE = 10u;
static constexpr u32 BSSL_STATE_SEND_CLIENT_CERTIFICATE_VERIFY = 11u;
static constexpr u32 BSSL_STATE_SEND_CLIENT_FINISHED = 12u;
static constexpr u32 BSSL_STATE_FINISH_FLIGHT = 13u;
static constexpr u32 BSSL_STATE_DONE = 14u;
static constexpr u32 BSSL_STATE_DEAD = 255u;

// `enum ssl_hs_wait_t` (`ssl/internal.h:1691-1708`)
static constexpr u32 BSSL_WAIT_ERROR = 0u;
static constexpr u32 BSSL_WAIT_OK = 1u;
static constexpr u32 BSSL_WAIT_READ_SERVER_HELLO = 2u;
static constexpr u32 BSSL_WAIT_READ_MESSAGE = 3u;
static constexpr u32 BSSL_WAIT_FLUSH = 4u;
static constexpr u32 BSSL_WAIT_CERT_SELECTION = 5u;
static constexpr u32 BSSL_WAIT_X509_LOOKUP = 6u;

// RFC 8446 / BoringSSL AlertDescription (`include/openssl/ssl3.h`)
static constexpr u32 BSSL_AD_CLOSE_NOTIFY = 0u;
static constexpr u32 BSSL_AD_UNEXPECTED_MESSAGE = 10u;
static constexpr u32 BSSL_AD_BAD_RECORD_MAC = 20u;
static constexpr u32 BSSL_AD_RECORD_OVERFLOW = 22u;
static constexpr u32 BSSL_AD_HANDSHAKE_FAILURE = 40u;
static constexpr u32 BSSL_AD_BAD_CERTIFICATE = 42u;
static constexpr u32 BSSL_AD_UNSUPPORTED_CERTIFICATE = 43u;
static constexpr u32 BSSL_AD_CERTIFICATE_REVOKED = 44u;
static constexpr u32 BSSL_AD_CERTIFICATE_EXPIRED = 45u;
static constexpr u32 BSSL_AD_CERTIFICATE_UNKNOWN = 46u;
static constexpr u32 BSSL_AD_ILLEGAL_PARAMETER = 47u;
static constexpr u32 BSSL_AD_UNKNOWN_CA = 48u;
static constexpr u32 BSSL_AD_DECODE_ERROR = 50u;
static constexpr u32 BSSL_AD_DECRYPT_ERROR = 51u;
static constexpr u32 BSSL_AD_PROTOCOL_VERSION = 70u;
static constexpr u32 BSSL_AD_INSUFFICIENT_SECURITY = 71u;
static constexpr u32 BSSL_AD_INTERNAL_ERROR = 80u;
static constexpr u32 BSSL_AD_INAPPROPRIATE_FALLBACK = 86u;
static constexpr u32 BSSL_AD_USER_CANCELED = 90u;
static constexpr u32 BSSL_AD_MISSING_EXTENSION = 109u;
static constexpr u32 BSSL_AD_UNSUPPORTED_EXTENSION = 110u;
static constexpr u32 BSSL_AD_UNRECOGNIZED_NAME = 112u;
static constexpr u32 BSSL_AD_CERTIFICATE_REQUIRED = 116u;
static constexpr u32 BSSL_AD_NO_APPLICATION_PROTOCOL = 120u;

static constexpr u32 BSSL_MAX_KEY_UPDATES = 32u;
static constexpr u32 BSSL_MAX_EMPTY_RECORDS = 32u;
static constexpr u32 BSSL_MAX_WARNING_ALERTS = 4u;
static constexpr size_t BSSL_MAX_INNER_PLAINTEXT = 16385ULL;
static constexpr size_t BSSL_MAX_CIPHERTEXT_RECORD = 16640ULL;
static constexpr size_t BSSL_MAX_ENCRYPTED_RECORD = 16704ULL;

static constexpr u16 BSSL_EXT_BIT_SNI = 0x0001u;
static constexpr u16 BSSL_EXT_BIT_SUPPORTED_GROUPS = 0x0002u;
static constexpr u16 BSSL_EXT_BIT_SIG_ALGS = 0x0004u;
static constexpr u16 BSSL_EXT_BIT_ALPN = 0x0008u;
static constexpr u16 BSSL_EXT_BIT_SUPPORTED_VERSIONS = 0x0010u;
static constexpr u16 BSSL_EXT_BIT_COOKIE = 0x0020u;
static constexpr u16 BSSL_EXT_BIT_KEY_SHARE = 0x0040u;
static constexpr u16 BSSL_EXT_BIT_PSK_MODES = 0x0080u;

struct SSL_HANDSHAKE {
  u32 state;
  u32 wait;
  u16 cipher_id;
  u16 min_version;
  u16 max_version;
  u8 hash_len;
  u8 key_len;
  u8 in_handshake;
  u8 hrr_received;
  u8 cert_request_seen;
  u8 cert_verified;
  u8 finished_verified;
  u8 early_data_accepted;
  u8 need_peer_cert;
  u8 dead;
  u32 key_update_count;
  u32 last_alert;
  const SSL_PROTOCOL_METHOD *method;
  const SSL_X509_METHOD *x509_method;
  SSL_TRANSCRIPT transcript;
  SSL_AEAD_CTX read_aead;
  SSL_AEAD_CTX write_aead;
  u8 secret[48];
  u8 early_traffic_secret[48];
  u8 client_handshake_secret[48];
  u8 server_handshake_secret[48];
  u8 client_traffic_secret_0[48];
  u8 server_traffic_secret_0[48];
  u8 exporter_secret[48];
  u8 resumption_master_secret[48];
  u8 read_traffic_secret[48];
  u8 write_traffic_secret[48];
  u8 expected_verify_data[48];
  u8 client_random[32];
  u8 server_random[32];
  u8 ecdhe_private[32];
  u8 ecdhe_public[32];
  u8 ecdhe_shared[32];
  u8 peer_pubkey[32];
  u8 *work_buf;
  size_t work_cap;
  u8 trusted_root_pubkey[32];
  u8 legacy_session_id[32];
  u8 has_trusted_root;
  u8 legacy_session_id_len;
  u16 hrr_group;
  u8 consec_ccs_count;
  u8 ch1_sent;
  u8 peer_alert_received;
  u8 hrr_had_cookie;
  u16 hrr_cookie_len;
  u8 hrr_cookie[126];
  u8 is_server;
  u8 key_update_pending;
  u8 empty_record_count;
  u8 warning_alert_count;
  u8 ccs_sent;
  u8 hs_has_unprocessed;
  u8 sni_len;
  u8 alpn_len;
  u16 selected_group;
  u16 negotiated_sig_alg;
  u16 ch_exts_sent_mask;
  u16 _pad_flags;
  u8 ecdhe_public_p256[65];
  u8 peer_ecdhe_p256[65];
  u8 _pad_p256[6];
  u8 sni[64];
  u8 alpn[32];
  u8 *hs_buf;
  size_t hs_buf_len;
  size_t hs_buf_cap;
  u8 *read_buf;
  size_t read_buf_len;
  size_t read_buf_cap;
  size_t hs_read_off;
};

static constexpr i32 BSSL_BIO_CTRL_RESET = 1;
static constexpr i32 BSSL_BIO_CTRL_EOF = 2;
static constexpr i32 BSSL_BIO_CTRL_SET_CLOSE = 9;
static constexpr i32 BSSL_BIO_CTRL_PENDING = 10;
static constexpr i32 BSSL_BIO_CTRL_FLUSH = 11;

static constexpr u16 BSSL_SIGN_ECDSA_SECP256R1_SHA256 = 0x0403u;
static constexpr u16 BSSL_SIGN_RSA_PSS_RSAE_SHA256 = 0x0804u;
static constexpr u16 BSSL_SIGN_ED25519 = 0x0807u;
static constexpr u16 BSSL_GROUP_SECP256R1 = 0x0017u;
static constexpr u16 BSSL_GROUP_X25519 = 0x001du;

// Server TLS 1.3 states (`ssl/tls13_server.cc`: `enum server_hs_state_t`)
static constexpr u32 BSSL_SRV_READ_CLIENT_HELLO = 0u;
static constexpr u32 BSSL_SRV_READ_CLIENT_HELLO_AFTER_HRR = 1u;
static constexpr u32 BSSL_SRV_SEND_SERVER_HELLO = 2u;
static constexpr u32 BSSL_SRV_SEND_SERVER_FLIGHT = 3u;
static constexpr u32 BSSL_SRV_READ_CLIENT_FINISHED = 4u;
static constexpr u32 BSSL_SRV_DONE = 5u;
static constexpr u32 BSSL_SRV_DEAD = 255u;

struct BSSL_BIO_MEM {
  u8 *buf;
  size_t cap;
  size_t rd;
  size_t wr;
  u32 flags;
  u32 eof;
};

struct BSSL_SERVER_CRED {
  const u8 *cert_der;
  size_t cert_der_len;
  u8 priv_seed[32];
  u8 pubkey[32];
};

struct SSL_SERVER_CTX {
  SSL_HANDSHAKE hs;
  BSSL_SERVER_CRED cred;
  BSSL_BIO_MEM *rbio;
  BSSL_BIO_MEM *wbio;
  u32 srv_state;
  u32 send_ccs;
  u8 *in_buf;
  size_t in_len;
  size_t in_cap;
};

#endif
"

cpp0_record_bytes! (real_fnptr := true)
  [CBS, cbb_buffer_st, cbb_child_st, CBB, SHA256_CTX, SHA512_CTX,
   EVP_MD, EVP_MD_CTX, CRYPTO_IOVEC, CRYPTO_IVEC, EVP_AEAD, EVP_AEAD_CTX,
   BIO_METHOD, SSL_TRANSCRIPT, SSL_AEAD_CTX, SSL_PROTOCOL_METHOD,
   SSL_X509_METHOD, SSL_HANDSHAKE, BSSL_BIO_MEM, BSSL_SERVER_CRED,
   SSL_SERVER_CTX] "
#include \"bssl_tls13.hpp\"

static_assert(sizeof(CBS) == 16ULL, \"CBS must be 16 bytes\");
static_assert(offsetof(CBS, data) == 0ULL, \"CBS.data\");
static_assert(offsetof(CBS, len) == 8ULL, \"CBS.len\");

static_assert(sizeof(cbb_buffer_st) == 32ULL, \"cbb_buffer_st\");
static_assert(sizeof(cbb_child_st) == 24ULL, \"cbb_child_st\");
static_assert(sizeof(CBB) == 48ULL, \"CBB must be 48 bytes\");
static_assert(offsetof(CBB, child) == 0ULL, \"CBB.child\");
static_assert(offsetof(CBB, is_child) == 8ULL, \"CBB.is_child\");
static_assert(offsetof(CBB, u) == 16ULL, \"CBB.u\");

static_assert(sizeof(SHA256_CTX) == 112ULL, \"SHA256_CTX\");
static_assert(offsetof(SHA256_CTX, data) == 40ULL, \"SHA256_CTX.data\");
static_assert(offsetof(SHA256_CTX, num) == 104ULL, \"SHA256_CTX.num\");

static_assert(sizeof(SHA512_CTX) == 208ULL, \"SHA512_CTX\");
static_assert(offsetof(SHA512_CTX, num) == 64ULL, \"SHA512_CTX.num\");
static_assert(offsetof(SHA512_CTX, p) == 80ULL, \"SHA512_CTX.p\");

static_assert(sizeof(EVP_MD) == 56ULL, \"EVP_MD must be 56 bytes\");
static_assert(offsetof(EVP_MD, init) == 16ULL, \"EVP_MD.init\");
static_assert(offsetof(EVP_MD, update) == 24ULL, \"EVP_MD.update\");
static_assert(offsetof(EVP_MD, final_md) == 32ULL, \"EVP_MD.final_md\");
static_assert(offsetof(EVP_MD, squeeze) == 40ULL, \"EVP_MD.squeeze\");
static_assert(offsetof(EVP_MD, block_size) == 48ULL, \"EVP_MD.block_size\");
static_assert(offsetof(EVP_MD, ctx_size) == 52ULL, \"EVP_MD.ctx_size\");

static_assert(sizeof(EVP_MD_CTX) == 264ULL, \"EVP_MD_CTX must be 264 bytes\");
static_assert(offsetof(EVP_MD_CTX, digest) == 240ULL, \"EVP_MD_CTX.digest\");
static_assert(offsetof(EVP_MD_CTX, pctx) == 248ULL, \"EVP_MD_CTX.pctx\");
static_assert(offsetof(EVP_MD_CTX, pctx_ops) == 256ULL, \"EVP_MD_CTX.pctx_ops\");

static_assert(sizeof(CRYPTO_IOVEC) == 24ULL, \"CRYPTO_IOVEC must be 24 bytes\");
static_assert(offsetof(CRYPTO_IOVEC, out) == 0ULL, \"CRYPTO_IOVEC.out\");
static_assert(offsetof(CRYPTO_IOVEC, in) == 8ULL, \"CRYPTO_IOVEC.in\");
static_assert(offsetof(CRYPTO_IOVEC, len) == 16ULL, \"CRYPTO_IOVEC.len\");

static_assert(sizeof(EVP_AEAD) == 72ULL, \"EVP_AEAD must be 72 bytes\");
static_assert(offsetof(EVP_AEAD, init) == 8ULL, \"EVP_AEAD.init\");
static_assert(offsetof(EVP_AEAD, cleanup) == 24ULL, \"EVP_AEAD.cleanup\");
static_assert(offsetof(EVP_AEAD, openv) == 32ULL, \"EVP_AEAD.openv\");
static_assert(offsetof(EVP_AEAD, sealv) == 40ULL, \"EVP_AEAD.sealv\");
static_assert(offsetof(EVP_AEAD, tag_len) == 64ULL, \"EVP_AEAD.tag_len\");

static_assert(sizeof(EVP_AEAD_CTX) == 576ULL, \"EVP_AEAD_CTX must be 576 bytes\");
static_assert(offsetof(EVP_AEAD_CTX, state) == 8ULL, \"EVP_AEAD_CTX.state\");
static_assert(offsetof(EVP_AEAD_CTX, tag_len) == 568ULL, \"EVP_AEAD_CTX.tag_len\");

static_assert(sizeof(BIO_METHOD) == 72ULL, \"BIO_METHOD must be 72 bytes\");
static_assert(offsetof(BIO_METHOD, bwrite) == 8ULL, \"BIO_METHOD.bwrite\");
static_assert(offsetof(BIO_METHOD, bwrite_ex) == 16ULL, \"BIO_METHOD.bwrite_ex\");
static_assert(offsetof(BIO_METHOD, bread) == 24ULL, \"BIO_METHOD.bread\");
static_assert(offsetof(BIO_METHOD, ctrl) == 40ULL, \"BIO_METHOD.ctrl\");
static_assert(offsetof(BIO_METHOD, destroy) == 56ULL, \"BIO_METHOD.destroy\");
static_assert(offsetof(BIO_METHOD, callback_ctrl) == 64ULL, \"BIO_METHOD.callback_ctrl\");

static_assert(sizeof(SSL_TRANSCRIPT) == 248ULL, \"SSL_TRANSCRIPT\");
static_assert(offsetof(SSL_TRANSCRIPT, hash) == 40ULL, \"SSL_TRANSCRIPT.hash\");

static_assert(sizeof(SSL_AEAD_CTX) == 608ULL, \"SSL_AEAD_CTX\");
static_assert(offsetof(SSL_AEAD_CTX, seq) == 8ULL, \"SSL_AEAD_CTX.seq\");
static_assert(offsetof(SSL_AEAD_CTX, ctx) == 16ULL, \"SSL_AEAD_CTX.ctx\");
static_assert(offsetof(SSL_AEAD_CTX, fixed_nonce) == 592ULL, \"SSL_AEAD_CTX.fixed_nonce\");

static_assert(sizeof(SSL_PROTOCOL_METHOD) == 40ULL, \"SSL_PROTOCOL_METHOD\");
static_assert(sizeof(SSL_X509_METHOD) == 40ULL, \"SSL_X509_METHOD\");
static_assert(sizeof(BSSL_BIO_MEM) == 40ULL, \"BSSL_BIO_MEM\");
static_assert(sizeof(BSSL_SERVER_CRED) == 80ULL, \"BSSL_SERVER_CRED\");
static_assert(sizeof(SSL_SERVER_CTX) == 2880ULL, \"SSL_SERVER_CTX\");
static_assert(offsetof(SSL_SERVER_CTX, cred) == 2752ULL, \"SSL_SERVER_CTX.cred\");
static_assert(offsetof(SSL_SERVER_CTX, rbio) == 2832ULL, \"SSL_SERVER_CTX.rbio\");
static_assert(offsetof(SSL_SERVER_CTX, wbio) == 2840ULL, \"SSL_SERVER_CTX.wbio\");
static_assert(offsetof(SSL_SERVER_CTX, srv_state) == 2848ULL, \"SSL_SERVER_CTX.srv_state\");
static_assert(offsetof(SSL_SERVER_CTX, send_ccs) == 2852ULL, \"SSL_SERVER_CTX.send_ccs\");
static_assert(sizeof(SSL_HANDSHAKE) == 2752ULL, \"SSL_HANDSHAKE\");
static_assert(offsetof(SSL_HANDSHAKE, has_trusted_root) == 2312ULL,
              \"SSL_HANDSHAKE.has_trusted_root\");
static_assert(offsetof(SSL_HANDSHAKE, is_server) == 2448ULL, \"SSL_HANDSHAKE.is_server\");
static_assert(offsetof(SSL_HANDSHAKE, hs_buf) == 2696ULL, \"SSL_HANDSHAKE.hs_buf\");
"

/-- Upstream LP64 `sizeof` parity theorems checked in kernel (`by rfl`). -/
theorem bssl_lp64_structs_sizeof :
    CBS.sizeof = 16 ∧
    cbb_buffer_st.sizeof = 32 ∧
    cbb_child_st.sizeof = 24 ∧
    CBB.sizeof = 48 ∧
    SHA256_CTX.sizeof = 112 ∧
    SHA512_CTX.sizeof = 208 ∧
    EVP_MD.sizeof = 56 ∧
    EVP_MD_CTX.sizeof = 264 ∧
    EVP_AEAD.sizeof = 72 ∧
    EVP_AEAD_CTX.sizeof = 576 ∧
    BIO_METHOD.sizeof = 72 ∧
    SSL_TRANSCRIPT.sizeof = 248 ∧
    SSL_AEAD_CTX.sizeof = 608 ∧
    SSL_PROTOCOL_METHOD.sizeof = 40 ∧
    SSL_X509_METHOD.sizeof = 40 ∧
    BSSL_BIO_MEM.sizeof = 40 ∧
    BSSL_SERVER_CRED.sizeof = 80 ∧
    SSL_HANDSHAKE.sizeof = 2752 ∧
    SSL_SERVER_CTX.sizeof = 2880 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#assert_std3 bssl_lp64_structs_sizeof

end

end LeanQbe.T.Examples.BoringSsl.Types
