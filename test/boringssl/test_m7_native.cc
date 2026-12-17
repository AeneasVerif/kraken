// Standalone Native M7 End-to-End Test Suite (`test_m7_native.cc`).
// Links directly against LeanQbe-compiled x86-64 ELF64 `bssl_m7_x64.o` (or
// `libssl_verified_x64.a` + `libcrypto_verified_x64.a`) with `-std=c++20 -Wall
// -Wextra -Werror -fsanitize=address,undefined` and exercises all 7 M7 tracks:
//   1. NIST P-384 SEC1 keygen & ECDH (RFC 5903 §8.2 KAT + negative rejections)
//   2. ECDSA-P256 SHA-256 sign/verify & DER codec (RFC 6979 Appendix A.2.5 KAT)
//   3. FIPS 202 Keccak, FIPS 203 ML-KEM-768 (all 4 BoringSSL FIPS KATs + unreduced
//      `ek` rejection), & hybrid X25519MLKEM768
//   4. RSA-PSS 2048-bit SHA-256 SPKI parsing & TLS 1.3 CV verify (Wycheproof KATs)
//   5. WebPKI X.509 time/name/DNS/IPv4/IPv6/dup-TLV/cert-parse/sig-verify
//   6. M7-B 80B-stack TLS 1.3 record layer, BIO-driven client<->server handshake,
//      SSL_peek/read/write/key_update/2-stage shutdown over `bssl_bio_s_mem_bio`,
//      `BIO_f_ssl`, & mandatory CSPRNG fail-closed checks
//   7. TLS 1.3 PSK resumption, NST, & mTLS (RFC 8448 §3/§4 exact KATs + negatives)

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

namespace lqbe {
using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i8 = int8_t;
using i16 = int16_t;
using i32 = int32_t;
using i64 = int64_t;

#include "bssl_tls13.hpp"
#include "bssl_webpki.hpp"
#include "bssl_tls13_m7b.hpp"
#include "bssl_keccak.hpp"
#include "bssl_mlkem.hpp"
#include "bssl_psk_mtls.hpp"
#include "bssl_rsa_pss_types.hpp"
}  // namespace lqbe

extern "C" {
// ---- Track 1: NIST P-384 SEC1 ----
uint64_t p384_keygen_sec1(const uint8_t *scalar_be48, uint64_t slen,
                          uint8_t *out_sec1_97, uint64_t olen);
uint64_t p384_ecdh_sec1(const uint8_t *scalar_be48, uint64_t slen,
                        const uint8_t *peer_sec1_97, uint64_t plen,
                        uint8_t *out_x_be48, uint64_t olen);

// ---- Track 2: ECDSA-P256 SHA-256 ----
int32_t bssl_ecdsa_p256_pubkey_valid(const uint8_t *pub_sec1_65);
int32_t bssl_ecdsa_sig_der_encode(const uint8_t *rs64, uint8_t *out_der,
                                  size_t out_cap, size_t *out_len);
int32_t bssl_ecdsa_sig_der_decode(const uint8_t *der, size_t der_len,
                                  uint8_t *out_rs64);
int32_t bssl_ecdsa_sign_p256_sha256(const uint8_t *priv_d_be32,
                                    const uint8_t *msg, size_t msg_len,
                                    const uint8_t *entropy32,
                                    uint8_t *out_der, size_t *out_der_len);
int32_t bssl_ecdsa_verify_p256_sha256(const uint8_t *pub_sec1_65,
                                      const uint8_t *msg, size_t msg_len,
                                      const uint8_t *sig_der,
                                      size_t sig_der_len);

// ---- Track 3: FIPS 202 Keccak, FIPS 203 ML-KEM-768, & X25519MLKEM768 ----
int32_t bssl_keccak_oneshot(uint8_t *out, size_t out_len, const uint8_t *in,
                            size_t in_len, uint32_t config);
int32_t bssl_mlkem768_generate_key_seed(uint8_t *out_pk,
                                        lqbe::BSSL_MLKEM768_PRIV *priv,
                                        const uint8_t *seed64);
int32_t bssl_mlkem768_parse_public_key(lqbe::BSSL_MLKEM768_PUB *pub,
                                       const uint8_t *in, size_t in_len);
int32_t bssl_mlkem768_encap_entropy(uint8_t *out_ct, uint8_t *out_ss,
                                    const lqbe::BSSL_MLKEM768_PUB *pub,
                                    const uint8_t *ent32);
int32_t bssl_mlkem768_decap(uint8_t *out_ss, const uint8_t *ct, size_t ct_len,
                            const lqbe::BSSL_MLKEM768_PRIV *priv);
int32_t bssl_x25519_mlkem768_keygen(uint8_t *out_client_share1216,
                                    lqbe::BSSL_X25519_MLKEM768_PRIV *out_priv,
                                    const uint8_t *seed96);
int32_t bssl_x25519_mlkem768_encap(uint8_t *out_server_share1120,
                                   uint8_t *out_shared64,
                                   lqbe::BSSL_MLKEM768_PUB *scratch_pub,
                                   const uint8_t *peer_share, size_t peer_len,
                                   const uint8_t *ent64);
int32_t bssl_x25519_mlkem768_decap(uint8_t *out_shared64,
                                   const uint8_t *server_share,
                                   size_t share_len,
                                   const lqbe::BSSL_X25519_MLKEM768_PRIV *priv);

// ---- Track 4: RSA-PSS & SPKI DER ----
int32_t bssl_rsa_parse_spki_der(const uint8_t *spki_der, size_t spki_len,
                                lqbe::BSSL_RSA_PUBKEY *out_pub);
int32_t bssl_rsa_pss_verify_tls13_cv(const lqbe::BSSL_RSA_PUBKEY *pub,
                                     uint16_t sig_alg, const uint8_t *cv_input,
                                     size_t cv_input_len, const uint8_t *sig,
                                     size_t sig_len);

// ---- Track 5: WebPKI X.509 ----
int32_t bssl_utc_time14_from_posix(int64_t epoch_sec, uint8_t *out14);
int32_t bssl_x509_name_eq_canon(const lqbe::CBS *a_seq, const lqbe::CBS *b_seq);
int32_t bssl_x509_dns_match_rfc6125(const uint8_t *pat, size_t pat_len,
                                    const uint8_t *host, size_t host_len);
int32_t bssl_x509_parse_ipv4(const uint8_t *s, size_t len, uint8_t *out4);
int32_t bssl_x509_parse_ipv6(const uint8_t *s, size_t len, uint8_t *out16);
int32_t bssl_x509_san_matches_host(const lqbe::CBS *san_seq_in,
                                   const uint8_t *host, size_t host_len);
int32_t bssl_x509_san_matches_ip(const lqbe::CBS *san_seq_in, const uint8_t *ip,
                                 size_t ip_len);
int32_t bssl_tls_check_no_dup_u16_tlv(const uint8_t *buf, size_t len);
int32_t bssl_x509_parse_cert(const uint8_t *cert_der, size_t cert_len,
                             lqbe::BSSL_X509_PARSED *out);
int32_t bssl_x509_verify_cert_sig(const uint8_t *cert_der,
                                  const lqbe::BSSL_X509_PARSED *cert,
                                  uint8_t issuer_key_type,
                                  const uint8_t *issuer_pub65);

// ---- Track 6: M7-B TlsRecord, BIO_s_mem, BIO_f_ssl, & BIO-Driven SSL_* ----
int32_t bssl_aead_ctx_init(lqbe::SSL_AEAD_CTX *actx, uint16_t cipher_id,
                           const uint8_t *key, size_t key_len,
                           const uint8_t *iv, size_t iv_len);
void bssl_aead_ctx_cleanup(lqbe::SSL_AEAD_CTX *actx);
int64_t bssl_tls_seal_record_m7b(lqbe::SSL_AEAD_CTX *actx,
                                 uint64_t ctype_and_pad, const uint8_t *pt,
                                 size_t pt_len, uint8_t *out_rec,
                                 size_t *out_len_cap);
int64_t bssl_tls_open_record_m7b(lqbe::SSL_AEAD_CTX *actx, const uint8_t *rec,
                                 size_t rec_len, uint8_t *out_pt,
                                 size_t *out_len_cap, uint8_t *out_type);
int32_t bssl_bio_mem_init(lqbe::BSSL_BIO_MEM *bio, uint8_t *buf, size_t cap);
int32_t bssl_bio_init(lqbe::BSSL_BIO *bio, const lqbe::BIO_METHOD *method,
                      void *ptr);
const lqbe::BIO_METHOD *bssl_bio_s_mem_bio();
const lqbe::BIO_METHOD *bssl_bio_f_ssl();
int32_t bssl_ssl_init(lqbe::BSSL_SSL *ssl);
void bssl_ssl_set_bio(lqbe::BSSL_SSL *ssl, lqbe::BSSL_BIO *rbio,
                      lqbe::BSSL_BIO *wbio);
int32_t bssl_ssl_set_rand(lqbe::BSSL_SSL *ssl, lqbe::bssl_rand_fn fn,
                          void *ctx);
int32_t bssl_ssl_set_max_send_fragment(lqbe::BSSL_SSL *ssl, size_t max_frag);
int32_t bssl_ssl_set_arena(lqbe::BSSL_SSL *ssl, uint8_t *arena,
                           size_t arena_cap);
int32_t bssl_ssl_set_connect_state(lqbe::BSSL_SSL *ssl);
int32_t bssl_ssl_set_accept_state(lqbe::BSSL_SSL *ssl,
                                  const lqbe::BSSL_SERVER_CRED *cred);
int32_t bssl_ssl_do_handshake(lqbe::BSSL_SSL *ssl);
int32_t bssl_ssl_peek(lqbe::BSSL_SSL *ssl, uint8_t *buf, int32_t num);
int32_t bssl_ssl_read(lqbe::BSSL_SSL *ssl, uint8_t *buf, int32_t num);
int32_t bssl_ssl_write(lqbe::BSSL_SSL *ssl, const uint8_t *buf, int32_t num);
int32_t bssl_ssl_key_update(lqbe::BSSL_SSL *ssl, int32_t request_type);
int32_t bssl_ssl_shutdown(lqbe::BSSL_SSL *ssl);
int32_t bssl_ssl_get_shutdown(const lqbe::BSSL_SSL *ssl);
int32_t bssl_ssl_get_error(const lqbe::BSSL_SSL *ssl, int32_t ret_code);
int32_t bssl_ssl_pending(const lqbe::BSSL_SSL *ssl);
int32_t bssl_ssl_is_init_finished(const lqbe::BSSL_SSL *ssl);
int32_t bssl_ssl_set_trusted_root(lqbe::SSL_HANDSHAKE *hs,
                                  const uint8_t *root_pk32);
uint64_t ed25519_derive_pubkey_bytes(const uint8_t *seed, uint64_t slen,
                                     const uint8_t *u0, uint64_t l0,
                                     uint8_t *out_pub, uint64_t out_cap);

// ---- Track 7: TLS 1.3 PSK Resumption, NST, & mTLS ----
void bssl_session_init(lqbe::BSSL_SSL_SESSION *sess);
int32_t bssl_transcript_init(lqbe::SSL_TRANSCRIPT *tr, uint8_t *buf,
                             size_t cap);
int32_t bssl_transcript_init_hash(lqbe::SSL_TRANSCRIPT *tr, uint16_t cipher_id);
int32_t bssl_transcript_update(lqbe::SSL_TRANSCRIPT *tr, const uint8_t *data,
                               size_t len);
int32_t bssl_tls13_derive_resumption_master_secret(uint16_t cipher_id,
                                                   const uint8_t *master_secret,
                                                   const uint8_t *ch_cf_hash,
                                                   uint8_t *out_rms,
                                                   size_t *out_len);
int32_t bssl_tls13_derive_session_psk(uint16_t cipher_id,
                                      const uint8_t *res_master,
                                      const uint8_t *nonce, size_t nonce_len,
                                      uint8_t *out_psk, size_t *out_len);
int32_t bssl_tls13_compute_psk_binder_from_hash(uint16_t cipher_id,
                                                const uint8_t *psk,
                                                size_t psk_len,
                                                const uint8_t *trunc_hash,
                                                uint8_t *out_binder,
                                                size_t *out_len);
int32_t bssl_tls13_compute_psk_binder(const lqbe::SSL_TRANSCRIPT *prior_tr,
                                      const lqbe::BSSL_SSL_SESSION *sess,
                                      const uint8_t *ch_msg,
                                      size_t ch_trunc_len, uint8_t *out_binder,
                                      size_t *out_len);
int32_t bssl_tls13_verify_psk_binder(const lqbe::SSL_TRANSCRIPT *prior_tr,
                                     const lqbe::BSSL_SSL_SESSION *sess,
                                     const uint8_t *ch_msg, size_t ch_trunc_len,
                                     const uint8_t *binder, size_t binder_len);
int32_t bssl_tls13_build_new_session_ticket(const lqbe::BSSL_SSL_SESSION *sess,
                                            uint32_t max_early_data,
                                            uint8_t *out_msg, size_t *out_len,
                                            size_t out_cap);
int32_t bssl_tls13_parse_new_session_ticket(const uint8_t *msg, size_t msg_len,
                                            uint16_t cipher_id,
                                            const uint8_t *res_master,
                                            lqbe::BSSL_SSL_SESSION *out_sess);
int32_t bssl_tls13_build_ch_psk_ext(const lqbe::SSL_TRANSCRIPT *prior_tr,
                                    const lqbe::BSSL_SSL_SESSION *sess,
                                    uint32_t ticket_age_ms, uint8_t *ch_buf,
                                    size_t *ch_len, size_t ch_cap);
int32_t bssl_tls13_parse_ch_psk_exts(const uint8_t *exts, size_t exts_len,
                                     lqbe::BSSL_PSK_CH_INFO *out_info);
int32_t bssl_tls13_build_cert_request(const uint16_t *sig_algs,
                                      size_t num_sig_algs, uint8_t *out_msg,
                                      size_t *out_len, size_t out_cap);
int32_t bssl_tls13_parse_cert_request(const uint8_t *msg, size_t msg_len,
                                      uint16_t *out_sig_algs,
                                      size_t max_sig_algs,
                                      size_t *out_num_algs);
int32_t bssl_tls13_build_client_cert(const lqbe::BSSL_CLIENT_CRED *cred,
                                     uint8_t *out_msg, size_t *out_len,
                                     size_t out_cap);
int32_t bssl_tls13_build_client_cert_verify(const lqbe::SSL_HANDSHAKE *hs,
                                            const lqbe::BSSL_CLIENT_CRED *cred,
                                            uint16_t sig_alg, uint8_t *out_msg,
                                            size_t *out_len, size_t out_cap);
int32_t bssl_tls13_srv_read_client_cert(lqbe::SSL_HANDSHAKE *hs,
                                        const uint8_t *msg, size_t msg_len,
                                        uint8_t require_client_cert,
                                        uint8_t *out_has_cert);
int32_t bssl_tls13_srv_read_client_cert_verify(lqbe::SSL_HANDSHAKE *hs,
                                               const uint8_t *msg,
                                               size_t msg_len);
const lqbe::SSL_X509_METHOD *bssl_default_x509_method();
}

namespace {

static int g_checks = 0;

#define CHECK(cond)                                                          \
  do {                                                                       \
    g_checks++;                                                              \
    if (!(cond)) {                                                           \
      std::fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond); \
      std::exit(1);                                                          \
    }                                                                        \
  } while (0)

static std::vector<uint8_t> from_hex(const char *s) {
  std::vector<uint8_t> out;
  auto val = [](char c) -> int {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
  };
  for (size_t i = 0; s[i] != '\0';) {
    if (s[i] == ' ' || s[i] == '\n') {
      i++;
      continue;
    }
    int hi = val(s[i]);
    int lo = val(s[i + 1]);
    if (hi < 0 || lo < 0) std::abort();
    out.push_back(static_cast<uint8_t>((hi << 4) | lo));
    i += 2;
  }
  return out;
}

static bool eq_hex(const uint8_t *buf, size_t len, const char *hex) {
  auto exp = from_hex(hex);
  return exp.size() == len && std::memcmp(buf, exp.data(), len) == 0;
}

static void write_u16_be(uint8_t *p, uint16_t v) {
  p[0] = static_cast<uint8_t>((v >> 8) & 0xffu);
  p[1] = static_cast<uint8_t>(v & 0xffu);
}

static void write_u24_be(uint8_t *p, size_t v) {
  p[0] = static_cast<uint8_t>((v >> 16) & 0xffu);
  p[1] = static_cast<uint8_t>((v >> 8) & 0xffu);
  p[2] = static_cast<uint8_t>(v & 0xffu);
}

// Self-signed Ed25519 X.509 v3 certificate (438 B) for RFC 8032 test seed #1:
//   CN=example.com, SAN=[DNS:example.com, DNS:*.test.example, IP:192.0.2.1,
//   IP:2001:db8::1], BasicConstraints=critical,CA:TRUE,
//   KeyUsage=critical,digitalSignature,keyCertSign, EKU=serverAuth,clientAuth.
static const char kEd25519SeedHex[] =
    "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60";
static const char kEd25519PubHex[] =
    "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a";
static const char kEd25519CertDerHex[] =
    "308201b230820164a00302010202147bd2e3c816012050035e6b7a027b1b5527"
    "ef36d8300506032b657030163114301206035504030c0b6578616d706c652e63"
    "6f6d301e170d3236313231373036333232375a170d3336313231343036333232"
    "375a30163114301206035504030c0b6578616d706c652e636f6d302a30050603"
    "2b6570032100d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af02"
    "1a68f707511aa381c33081c0301d0603551d0e041604145b27aa5589179770e4"
    "7575b162a1ded97b8bfc6d301f0603551d230418301680145b27aa5589179770"
    "e47575b162a1ded97b8bfc6d303e0603551d1104373035820b6578616d706c65"
    "2e636f6d820e2a2e746573742e6578616d706c658704c0000201871020010db8"
    "000000000000000000000001300f0603551d130101ff040530030101ff300e06"
    "03551d0f0101ff040403020284301d0603551d250416301406082b0601050507"
    "030106082b06010505070302300506032b65700341005a24fa844d11d8cb439e"
    "f6e2646d96d32c70f245ea24c8a8c59b8002a1776be79f9f7e56fb745f3d01a4"
    "abe366c4c23f902c3620d84ea8cb21fefa68339b970d";

// ============================================================================
// Track 1: NIST P-384 SEC1 Keygen & ECDH (RFC 5903 §8.2 Group 20)
// ============================================================================
static void test_track1_p384() {
  auto i_priv = from_hex(
      "099f3c7034d4a2c699884d73a375a67f7624ef7c6b3c0f16"
      "0647b67414dce655e35b538041e649ee3faef896783ab194");
  auto r_priv = from_hex(
      "41cb0779b4bdb85d47846725fbec3c9430fab46cc8dc5060"
      "855cc9bda0aa2942e0308312916b8ed2960e4bd55a7448fc");
  auto exp_i_pub = from_hex(
      "04"
      "667842d7d180ac2cde6f74f37551f55755c7645c20ef73e3"
      "1634fe72b4c55ee6de3ac808acb4bdb4c88732aee95f41aa"
      "9482ed1fc0eeb9cafc4984625ccfc23f65032149e0e144ad"
      "a024181535a0f38eeb9fcff3c2c947dae69b4c634573a81c");
  auto exp_r_pub = from_hex(
      "04"
      "e558dbef53eecde3d3fccfc1aea08a89a987475d12fd950d"
      "83cfa41732bc509d0d1ac43a0336def96fda41d0774a3571"
      "dcfbec7aacf3196472169e838430367f66eebe3c6e70c416"
      "dd5f0c68759dd1fff83fa40142209dff5eaad96db9e6386c");
  auto exp_shared = from_hex(
      "11187331c279962d93d604243fd592cb9d0a926f422e4718"
      "7521287e7156c5c4d603135569b9e9d09cf5d4a270f59746");

  uint8_t i_pub[97], r_pub[97], sh_ir[48], sh_ri[48];
  CHECK(p384_keygen_sec1(i_priv.data(), 48, i_pub, 97) == 1ULL);
  CHECK(std::memcmp(i_pub, exp_i_pub.data(), 97) == 0);
  CHECK(p384_keygen_sec1(r_priv.data(), 48, r_pub, 97) == 1ULL);
  CHECK(std::memcmp(r_pub, exp_r_pub.data(), 97) == 0);

  CHECK(p384_ecdh_sec1(i_priv.data(), 48, r_pub, 97, sh_ir, 48) == 1ULL);
  CHECK(std::memcmp(sh_ir, exp_shared.data(), 48) == 0);
  CHECK(p384_ecdh_sec1(r_priv.data(), 48, i_pub, 97, sh_ri, 48) == 1ULL);
  CHECK(std::memcmp(sh_ri, exp_shared.data(), 48) == 0);

  // Negative checks: off-curve peer, bad prefix, zero scalar, scalar == n384
  uint8_t bad_pub[97];
  std::memcpy(bad_pub, r_pub, 97);
  bad_pub[96] ^= 0x01u;  // off-curve point
  CHECK(p384_ecdh_sec1(i_priv.data(), 48, bad_pub, 97, sh_ir, 48) == 0ULL);

  std::memcpy(bad_pub, r_pub, 97);
  bad_pub[0] = 0x02u;  // compressed prefix rejected
  CHECK(p384_ecdh_sec1(i_priv.data(), 48, bad_pub, 97, sh_ir, 48) == 0ULL);

  uint8_t zero48[48] = {0};
  CHECK(p384_keygen_sec1(zero48, 48, i_pub, 97) == 0ULL);
  CHECK(p384_ecdh_sec1(zero48, 48, r_pub, 97, sh_ir, 48) == 0ULL);

  auto n384_be = from_hex(
      "ffffffffffffffffffffffffffffffffffffffffffffffff"
      "c7634d81f4372ddf581a0db248b0a77aecec196accc52973");
  CHECK(p384_keygen_sec1(n384_be.data(), 48, i_pub, 97) == 0ULL);
  CHECK(p384_ecdh_sec1(n384_be.data(), 48, r_pub, 97, sh_ir, 48) == 0ULL);
  std::printf("[PASS] Track 1: NIST P-384 SEC1 RFC 5903 §8.2 KAT + negatives\n");
}

// ============================================================================
// Track 2: ECDSA-P256 SHA-256 (RFC 6979 Appendix A.2.5 KAT)
// ============================================================================
static void test_track2_ecdsa_p256() {
  auto priv = from_hex(
      "c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721");
  auto pub = from_hex(
      "04"
      "60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"
      "7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299");
  auto exp_sample_rs = from_hex(
      "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716"
      "f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8");
  auto exp_test_rs = from_hex(
      "f1abb023518351cd71d881567b1ea663ed3efcf6c5132b354f28d3b0b7d38367"
      "019f4113742a2b14bd25926b49c649155f267e60d3814b4c0cc84250e46f0083");

  CHECK(bssl_ecdsa_p256_pubkey_valid(pub.data()) == 1);

  const uint8_t msg_sample[] = {'s', 'a', 'm', 'p', 'l', 'e'};
  uint8_t der[72];
  size_t der_len = 0;
  CHECK(bssl_ecdsa_sign_p256_sha256(priv.data(), msg_sample, sizeof(msg_sample),
                                    nullptr, der, &der_len) == 1);
  CHECK(der_len == 72ULL);

  uint8_t decoded_rs[64];
  CHECK(bssl_ecdsa_sig_der_decode(der, der_len, decoded_rs) == 1);
  CHECK(std::memcmp(decoded_rs, exp_sample_rs.data(), 64) == 0);

  uint8_t re_der[72];
  size_t re_len = 0;
  CHECK(bssl_ecdsa_sig_der_encode(decoded_rs, re_der, sizeof(re_der), &re_len) == 1);
  CHECK(re_len == der_len && std::memcmp(re_der, der, der_len) == 0);

  CHECK(bssl_ecdsa_verify_p256_sha256(pub.data(), msg_sample, sizeof(msg_sample),
                                      der, der_len) == 1);

  // Second RFC 6979 A.2.5 vector ("test", 71-byte DER)
  const uint8_t msg_test[] = {'t', 'e', 's', 't'};
  CHECK(bssl_ecdsa_sign_p256_sha256(priv.data(), msg_test, sizeof(msg_test),
                                    nullptr, der, &der_len) == 1);
  CHECK(der_len == 71ULL);
  CHECK(bssl_ecdsa_sig_der_decode(der, der_len, decoded_rs) == 1);
  CHECK(std::memcmp(decoded_rs, exp_test_rs.data(), 64) == 0);
  CHECK(bssl_ecdsa_verify_p256_sha256(pub.data(), msg_test, sizeof(msg_test),
                                      der, der_len) == 1);

  // Negative: tampered signature & wrong message rejected
  der[der_len - 1] ^= 0x01u;
  CHECK(bssl_ecdsa_verify_p256_sha256(pub.data(), msg_test, sizeof(msg_test),
                                      der, der_len) == 0);
  std::printf("[PASS] Track 2: ECDSA-P256 RFC 6979 A.2.5 sign/verify/DER KAT\n");
}

// ============================================================================
// Track 3: FIPS 202 Keccak, FIPS 203 ML-KEM-768 (4 KATs), & X25519MLKEM768
// ============================================================================
static void test_track3_keccak_mlkem() {
  // FIPS 202 empty-input & "abc" KATs
  uint8_t md[64];
  CHECK(bssl_keccak_oneshot(md, 32, nullptr, 0, lqbe::BSSL_KECCAK_SHA3_256) == 1);
  CHECK(eq_hex(md, 32,
               "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"));
  CHECK(bssl_keccak_oneshot(md, 48, nullptr, 0, lqbe::BSSL_KECCAK_SHA3_384) == 1);
  CHECK(eq_hex(md, 48,
               "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61"
               "995e71bbee983a2ac3713831264adb47fb6bd1e058d5f004"));
  CHECK(bssl_keccak_oneshot(md, 64, nullptr, 0, lqbe::BSSL_KECCAK_SHA3_512) == 1);
  CHECK(eq_hex(md, 64,
               "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
               "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"));
  CHECK(bssl_keccak_oneshot(md, 32, nullptr, 0, lqbe::BSSL_KECCAK_SHAKE128) == 1);
  CHECK(eq_hex(md, 32,
               "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"));
  CHECK(bssl_keccak_oneshot(md, 32, nullptr, 0, lqbe::BSSL_KECCAK_SHAKE256) == 1);
  CHECK(eq_hex(md, 32,
               "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"));
  const uint8_t abc[3] = {'a', 'b', 'c'};
  CHECK(bssl_keccak_oneshot(md, 32, abc, 3, lqbe::BSSL_KECCAK_SHA3_256) == 1);
  CHECK(eq_hex(md, 32,
               "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"));

  // All 4 BoringSSL FIPS 203 ML-KEM-768 self-test KATs
  auto ent32 = from_hex(
      "c8773404b3e53e317bab4108a8889c90befb380f638970bcdc33eb2de2996b1a");
  uint8_t seed64[64] = {0};
  std::memcpy(seed64, ent32.data(), 32);

  // Heap-allocate large ML-KEM structs to keep test stack minimal under ASan
  auto priv = std::vector<lqbe::BSSL_MLKEM768_PRIV>(1);
  auto pub = std::vector<lqbe::BSSL_MLKEM768_PUB>(1);
  uint8_t pk[lqbe::BSSL_MLKEM768_PUBLIC_KEY_BYTES];
  uint8_t ct[lqbe::BSSL_MLKEM768_CIPHERTEXT_BYTES];
  uint8_t ss[32], ss_dec[32], ss_rej[32];

  // KAT 1: KeyGen
  CHECK(bssl_mlkem768_generate_key_seed(pk, priv.data(), seed64) == 1);
  CHECK(bssl_keccak_oneshot(md, 32, pk, sizeof(pk), lqbe::BSSL_KECCAK_SHA3_256) == 1);
  CHECK(eq_hex(md, 32,
               "7a0ef07f2bc44881c2b7c16e4bc733a39bf1cf63775207e19fa96bce02bf068d"));
  CHECK(eq_hex(priv[0].pub.public_key_hash, 32,
               "7a0ef07f2bc44881c2b7c16e4bc733a39bf1cf63775207e19fa96bce02bf068d"));

  // KAT 2: Parse public key + Encap
  CHECK(bssl_mlkem768_parse_public_key(pub.data(), pk, sizeof(pk)) == 1);
  CHECK(bssl_mlkem768_encap_entropy(ct, ss, pub.data(), ent32.data()) == 1);
  CHECK(bssl_keccak_oneshot(md, 32, ct, sizeof(ct), lqbe::BSSL_KECCAK_SHA3_256) == 1);
  CHECK(eq_hex(md, 32,
               "026ba2263d0305f1a714cbf72ee4b3f2e172961ffc514a1eac5ba33cc23ec04c"));
  CHECK(eq_hex(ss, 32,
               "7d9f1cb4ae04d75fa6575ae0e429b573a974b7a125bdfb8a6e0f19bae116ae81"));

  // KAT 3: Valid Decap
  CHECK(bssl_mlkem768_decap(ss_dec, ct, sizeof(ct), priv.data()) == 1);
  CHECK(std::memcmp(ss_dec, ss, 32) == 0);

  // KAT 4: Implicit rejection Decap (exact BoringSSL fips::decap_self_test vector)
  auto ct_rej = from_hex(
      "d8c9397c3130d8ecb411a68efcc89a553cb7e6817e0288bd0691609bf5576af8"
      "739e52a803f097b422b70223cd3ea10320666e2020cb42ecb6c2142ce7a8883d"
      "d2269cf7b34f002761c610b2723439f17903cc06d2e42957912f0d4519302747"
      "ccbabe19011abbd8cb74ca4afa322fb8bb5c192abf310a82f3297430a4954c42"
      "598cb3cbfea9b42e607164516df9735bf5599bf5d99d3f863a506c238c96c05e"
      "7c4843ec08f5f77e6b5484b26c52d52b3885f44036092fe6d09ee6b6967ae1c3"
      "f7fa89c6756f65ea4a6d5533e2c630fb7bbdcb334dd6841b287760bf4b82d0b0"
      "c5880c5100225ed9412e7e43a69d345d2480ad7fd3aec75a517406c06f04ae9b"
      "796e35fa0df3daa4fa384aeeb3a487a727e2022a2927cfca4a2001153d12c7cc"
      "749917a67b04d7ea6488a354b5c2a3ea6994b9c345f82b3ce5c125f6c982e345"
      "25ca713d731099a5b579dc618f043c616b904d83a30db4bab73b81cabb591646"
      "f4757caa0f90ec37a450a841b433d2b728e1da74363aa696760667d38edad529"
      "241abe82836b3a90c186342dd8a3a57ee6ca3fc5bfba2414d2fc3f978cca59a5"
      "52f18c628d8a7d1b357679983957531f78827dcd9cabb312528687bf01125845"
      "37751ae003bd674c76fa0659a21f48737f0c90c182c0982f6a1c6f6c9870168e"
      "8c5b60924259d6b2137a11b6151b0750527386bc3aff667157f8897a3a95c5a1"
      "314815c9e04b41b6075a708811cedca784238596d8209f8942bc0bd0d9119f2f"
      "7137a2109895a71f99488e5b40659f084e041635c856a102a1af0e5baf02662e"
      "c8a549e7a46b03e242b337762c89007683b393dc7856c902f1d392e51436ba37"
      "1d8687815f30167fdb76e2463d32e847355b683970a3c2b8b36ed0226b399cd9"
      "a39369bccbe0bc821bfb9f72174072ebb297316618489ae53a2a41133efcfbb4"
      "b0966e533718bb261dbe330f068b8cb1fc8c24198d7d765235757136617d753a"
      "319a16052d51636f0764fd80162da33a15caaa76ec2f9147b229610480208d3c"
      "31a64f8bc8c071bb0aecbcdfdc918cb980b767a97f30184ed368275015ad8c6a"
      "abc9bead414bcd23739f7758e3d82e16cba0178951315301a8f19b61c30a5b0c"
      "7036481bae17511fc77bced445ffeab05f48074f79265cb6ce4cc402d13188a9"
      "c0536a426f9c32aa86ec25a75b3168c9a9d82c70a00231528a2cc00abe8c596c"
      "724221cb44070227a071a37fe3972470474d10fc5483dc440936234a26956096"
      "a4111b189d019c8cd737600802efe381f3485c9cac4fb6c766d6da25784aca91"
      "f11675698b09630d74495733e12387c50e85271e5afa3fa882bc49c79915e12f"
      "043688d4a19ae5b37095854376b97d3b9c61f330594e2ac63f523581436172c0"
      "8998671e6fecc62a9a1436344c9ffb2ed1d24e6bb9c95674beaba47c488407f6"
      "04b1890b137913b531d62c4047bdba37b1657cb3a3451e0f416207f91e25a578"
      "47d2a64b207b9b390709f39e09fbac87b6b59bd809a3d669b33a8709b019b3c1");
  CHECK(ct_rej.size() == lqbe::BSSL_MLKEM768_CIPHERTEXT_BYTES);
  CHECK(bssl_mlkem768_decap(ss_rej, ct_rej.data(), ct_rej.size(), priv.data()) == 1);
  CHECK(eq_hex(ss_rej, 32,
               "a3192a8c88fc996d2df9858d2c55363993f0494d7ec0be5a567b8a4243a5745d"));

  // Negative: FIPS 203 §7.2 unreduced encapsulation key (coeff[0] = 3329 = 0x0d01)
  uint8_t bad_pk[lqbe::BSSL_MLKEM768_PUBLIC_KEY_BYTES] = {0};
  bad_pk[0] = 0x01u;
  bad_pk[1] = 0x0du;
  CHECK(bssl_mlkem768_parse_public_key(pub.data(), bad_pk, sizeof(bad_pk)) == 0);

  // Hybrid X25519MLKEM768 round-trip
  auto hyb_priv = std::vector<lqbe::BSSL_X25519_MLKEM768_PRIV>(1);
  uint8_t seed96[96], ent64[64];
  for (size_t i = 0; i < 96; i++) seed96[i] = static_cast<uint8_t>(0x11u + i);
  for (size_t i = 0; i < 64; i++) ent64[i] = static_cast<uint8_t>(0x71u + i);
  uint8_t cli_share[lqbe::BSSL_X25519_MLKEM768_CLIENT_SHARE_BYTES];
  uint8_t srv_share[lqbe::BSSL_X25519_MLKEM768_SERVER_SHARE_BYTES];
  uint8_t sh_srv[64], sh_cli[64];
  CHECK(bssl_x25519_mlkem768_keygen(cli_share, hyb_priv.data(), seed96) == 1);
  CHECK(bssl_x25519_mlkem768_encap(srv_share, sh_srv, pub.data(), cli_share,
                                   sizeof(cli_share), ent64) == 1);
  CHECK(bssl_x25519_mlkem768_decap(sh_cli, srv_share, sizeof(srv_share),
                                   hyb_priv.data()) == 1);
  CHECK(std::memcmp(sh_srv, sh_cli, 64) == 0);
  // Reject wrong length
  CHECK(bssl_x25519_mlkem768_encap(srv_share, sh_srv, pub.data(), cli_share,
                                   sizeof(cli_share) - 1, ent64) == 0);
  std::printf("[PASS] Track 3: FIPS 202 + all 4 FIPS 203 ML-KEM-768 KATs + X25519MLKEM768\n");
}

// ============================================================================
// Track 4: RSA-PSS 2048-bit SHA-256 (Wycheproof Positive & Negative KATs)
// ============================================================================
static void test_track4_rsa_pss() {
  // Wycheproof rsa_pss_2048_sha256_mgf1_32_test.json (tc 1 valid, tc 3 valid, tc 62 invalid)
  auto spki = from_hex(
      "30820122300d06092a864886f70d01010105000382010f003082010a02820101"
      "00a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224"
      "e637f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac88450"
      "97b5ab393189db92512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c9"
      "8e254a2fe9765313a03eff8f17e1a029397a1fa26a8dce26f490ed81299615d9"
      "814c22da610428e09c7d9658594266f5c021d0fceca08d945a12be82de4d1ece"
      "6b4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a"
      "1969816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1"
      "a45d12569a62807d3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9"
      "d50203010001");
  auto sig_empty_ok = from_hex(
      "4f01e0c12b08625ecac89a69231906edf826380f37c959a96690d046316d68ff"
      "ce9d5c471694fcebfc6b45534864689256e4fc81c78e583f675d0c94b4496474"
      "51e81beff01a11a516d5e5ce3f1a910437cb8a3a5096b19fb15f4524a35b23d8"
      "9cdba12cf5b71aac1047b28c562df7c5542c34ce23a182cf7e0e231934b17294"
      "799d44877a1d68ef1b8f073619b7618e6b7c22db20030d98cf591ffc3d4da5f5"
      "8613ecd5ecfc3b40a1d02f40891ca43695cd4c088b05a8054c89c595a47e2748"
      "16f35384226f74459ee63e25a1bfc03c360490552ec38343f8ace502f065303b"
      "00bc0ec320711b211fde92e57feb9013c3609342495ec0d7cabdec21e54acc38");
  auto msg_test = from_hex("54657374");  // "Test"
  auto sig_test_ok = from_hex(
      "401eb03cdb47ca88033e3030f6bdecbac8f5c8fc1dd6a13d23d379ed9a2b3098"
      "91d13d74fea9d21d159b9e6d8f37efa2489962e24555f56dd434ff1d31ce4f9f"
      "5abd3f22cbea8b691d6a11e44efb83e2bca155e6a164325e0fde2a8865afd5c9"
      "f51161a9d615f62af7ec2e31b3e5ab649c164490d31d88cfae35b84aea792569"
      "0f929a144b6d2f48e8fb894a52deecd1b9a6496990c4ecf1588699a42cacd10c"
      "53af350514e4291ea9a058e77f101e32c1c0cefa61d945f7bc931f8bd19e7ba3"
      "169358a60e5a8b0123bc3199b9fdcafe8e519c41ba675491a27b85e44ef2d772"
      "77c10fe107293c8290186913bc9a99b640d8da041b64f31eab1d35920985f4a5");
  auto msg_bad = from_hex("313233343030");  // "123400"
  auto sig_bad = from_hex(
      "67d1d1c0a398148625317c3f5e44b738bdf461c27a59594b39ebb2aebef233c7"
      "809379e54411411b82d2e7ac88f989b58373d532c758baea121878ce97594417"
      "38d121881c1fa2d04421f02dd565b12770d844611ed1873a0b64d822709a6b78"
      "d6d3892b294404bce6711001d6c3a54546c76a1d17819674b0be904497a233b4"
      "66fe4becc832dee740f9ab79e5b9f5db0b0f9aac0084ba05cebf42303b5ca2ad"
      "95e3d61b29ed6475545c02e93e7b0e118af92f5cddb1faeb2cbc23c9e69c120e"
      "29df7fe31991e887b3b29e77688c60e80be65cccf3d7861a7a14c39e6a6e5645"
      "568e2cc5e4a17b75db1dd415aadb45e112a9b582b2ff6e82a43d7a7347b7b56d");

  lqbe::BSSL_RSA_PUBKEY pub{};
  CHECK(bssl_rsa_parse_spki_der(spki.data(), spki.size(), &pub) == 1);
  CHECK(pub.n_bits == 2048u && pub.n_limbs == 32u && pub.e == 65537ULL);

  CHECK(bssl_rsa_pss_verify_tls13_cv(&pub, lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA256_ID,
                                     nullptr, 0, sig_empty_ok.data(),
                                     sig_empty_ok.size()) == 1);
  CHECK(bssl_rsa_pss_verify_tls13_cv(&pub, lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA256_ID,
                                     msg_test.data(), msg_test.size(),
                                     sig_test_ok.data(), sig_test_ok.size()) == 1);
  // Negative Wycheproof vector + bit-flipped valid signature + trailing byte SPKI
  CHECK(bssl_rsa_pss_verify_tls13_cv(&pub, lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA256_ID,
                                     msg_bad.data(), msg_bad.size(),
                                     sig_bad.data(), sig_bad.size()) == 0);
  sig_test_ok[255] ^= 0x01u;
  CHECK(bssl_rsa_pss_verify_tls13_cv(&pub, lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA256_ID,
                                     msg_test.data(), msg_test.size(),
                                     sig_test_ok.data(), sig_test_ok.size()) == 0);
  auto bad_spki = spki;
  bad_spki.push_back(0x00u);
  CHECK(bssl_rsa_parse_spki_der(bad_spki.data(), bad_spki.size(), &pub) == 0);
  std::printf("[PASS] Track 4: RSA-PSS 2048-bit SHA-256 Wycheproof KATs + SPKI DER\n");
}

// ============================================================================
// Track 5: WebPKI X.509 (Time, Name Canon, DNS RFC 6125, IPv4/IPv6, Cert, Sig)
// ============================================================================
static void test_track5_webpki() {
  // 5a. POSIX epoch -> UTC YYYYMMDDHHMMSS
  uint8_t t14[14];
  CHECK(bssl_utc_time14_from_posix(0LL, t14) == 1);
  CHECK(std::memcmp(t14, "19700101000000", 14) == 0);
  CHECK(bssl_utc_time14_from_posix(1709164800LL, t14) == 1);  // 2024-02-29 00:00:00 (leap day)
  CHECK(std::memcmp(t14, "20240229000000", 14) == 0);

  // 5b. DNS wildcard RFC 6125 matching
  auto dns = [](const char *p, const char *h) {
    return bssl_x509_dns_match_rfc6125(reinterpret_cast<const uint8_t *>(p),
                                       std::strlen(p),
                                       reinterpret_cast<const uint8_t *>(h),
                                       std::strlen(h));
  };
  CHECK(dns("*.example.com", "Foo.Example.COM") == 1);
  CHECK(dns("*.example.com", "a.b.example.com") == 0);  // multi-label rejected
  CHECK(dns("*.example.com", "example.com") == 0);
  CHECK(dns("f*.example.com", "foo.example.com") == 0);  // partial wildcard rejected
  CHECK(dns("*.com", "foo.com") == 0);                   // single-label suffix rejected

  // 5c. IPv4 & IPv6 literal parsers
  uint8_t ip4[4], ip6[16];
  const char *v4s = "192.0.2.1";
  CHECK(bssl_x509_parse_ipv4(reinterpret_cast<const uint8_t *>(v4s),
                             std::strlen(v4s), ip4) == 1);
  CHECK(ip4[0] == 192u && ip4[1] == 0u && ip4[2] == 2u && ip4[3] == 1u);
  const char *v4bad = "192.0.02.1";  // leading zero rejected
  CHECK(bssl_x509_parse_ipv4(reinterpret_cast<const uint8_t *>(v4bad),
                             std::strlen(v4bad), ip4) == 0);

  const char *v6s = "2001:db8::1";
  CHECK(bssl_x509_parse_ipv6(reinterpret_cast<const uint8_t *>(v6s),
                             std::strlen(v6s), ip6) == 1);
  CHECK(eq_hex(ip6, 16, "20010db8000000000000000000000001"));
  const char *v6bad = "2001::db8::1";  // double :: rejected
  CHECK(bssl_x509_parse_ipv6(reinterpret_cast<const uint8_t *>(v6bad),
                             std::strlen(v6bad), ip6) == 0);

  // 5d. Duplicate u16 TLV detector (O(n^2), zero stack)
  const uint8_t tlv_ok[] = {0x00, 0x0a, 0x00, 0x01, 0xff, 0x00, 0x2b, 0x00, 0x00};
  const uint8_t tlv_dup[] = {0x00, 0x0a, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00};
  CHECK(bssl_tls_check_no_dup_u16_tlv(tlv_ok, sizeof(tlv_ok)) == 1);
  CHECK(bssl_tls_check_no_dup_u16_tlv(tlv_dup, sizeof(tlv_dup)) ==
        -static_cast<int32_t>(lqbe::BSSL_AD_ILLEGAL_PARAMETER));

  // 5e. Parse & verify self-signed Ed25519 X.509 v3 cert + canonical Name + SAN
  auto cert_der = from_hex(kEd25519CertDerHex);
  auto root_pk = from_hex(kEd25519PubHex);
  lqbe::BSSL_X509_PARSED parsed{};
  CHECK(bssl_x509_parse_cert(cert_der.data(), cert_der.size(), &parsed) == 1);
  CHECK(parsed.version == 2u);
  CHECK(parsed.sig_alg == lqbe::BSSL_KEY_TYPE_ED25519);
  CHECK(parsed.spki_key_type == lqbe::BSSL_KEY_TYPE_ED25519);
  CHECK(std::memcmp(parsed.pubkey, root_pk.data(), 32) == 0);
  CHECK(parsed.seen_bc == 1u && parsed.bc_ca == 1u);
  CHECK(parsed.seen_san == 1u && parsed.seen_eku == 1u);
  CHECK((parsed.eku_mask & lqbe::BSSL_EKU_SERVER_AUTH) != 0u);
  CHECK(bssl_x509_name_eq_canon(&parsed.issuer, &parsed.subject) == 1);
  const char *h_ok = "sub.test.example";
  const char *h_bad = "other.example";
  CHECK(bssl_x509_san_matches_host(&parsed.san_seq,
                                   reinterpret_cast<const uint8_t *>(h_ok),
                                   std::strlen(h_ok)) == 1);
  CHECK(bssl_x509_san_matches_host(&parsed.san_seq,
                                   reinterpret_cast<const uint8_t *>(h_bad),
                                   std::strlen(h_bad)) == 0);
  CHECK(bssl_x509_san_matches_ip(&parsed.san_seq, ip4, 4) == 1);
  CHECK(bssl_x509_san_matches_ip(&parsed.san_seq, ip6, 16) == 1);

  uint8_t issuer_pub65[65] = {0};
  std::memcpy(issuer_pub65, root_pk.data(), 32);
  CHECK(bssl_x509_verify_cert_sig(cert_der.data(), &parsed,
                                  lqbe::BSSL_KEY_TYPE_ED25519, issuer_pub65) == 1);
  // Tampered cert byte fails signature verification
  auto bad_cert = cert_der;
  bad_cert[parsed.tbs_off + 10] ^= 0x01u;
  CHECK(bssl_x509_verify_cert_sig(bad_cert.data(), &parsed,
                                  lqbe::BSSL_KEY_TYPE_ED25519, issuer_pub65) == 0);
  std::printf("[PASS] Track 5: WebPKI X.509 time/DNS/IPv4/IPv6/Name/SAN/Cert/Sig\n");
}

// ============================================================================
// Track 6: M7-B 80B-Stack Record Layer, BIO-Driven SSL_*, & CSPRNG Guards
// ============================================================================
struct DetRngState {
  uint64_t counter;
};

static int32_t det_csprng(void *ctx, uint8_t *out, size_t len) {
  auto *st = reinterpret_cast<DetRngState *>(ctx);
  for (size_t i = 0; i < len; i++) {
    st->counter = st->counter * 6364136223846793005ULL + 1442695040888963407ULL;
    out[i] = static_cast<uint8_t>((st->counter >> 56) ^ (i + 1u));
  }
  return 1;
}

static int32_t failing_csprng(void *, uint8_t *, size_t) { return 0; }
static int32_t zero_csprng(void *, uint8_t *out, size_t len) {
  std::memset(out, 0, len);
  return 1;
}
static int32_t hrr_sentinel_csprng(void *, uint8_t *out, size_t len) {
  static const uint8_t kHrr[32] = {
      0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c,
      0x02, 0x1e, 0x65, 0xb8, 0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb,
      0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c};
  for (size_t i = 0; i < len; i++) out[i] = kHrr[i % 32];
  return 1;
}

static void test_track6_m7b_ssl_bio() {
  // 6a. Zero-stack-bloat bssl_tls_{seal,open}_record_m7b (explicit out_cap + in-place)
  lqbe::SSL_AEAD_CTX wctx{}, rctx{};
  uint8_t key16[16], iv12[12];
  for (size_t i = 0; i < 16; i++) key16[i] = static_cast<uint8_t>(0x30u + i);
  for (size_t i = 0; i < 12; i++) iv12[i] = static_cast<uint8_t>(0x80u + i);
  CHECK(bssl_aead_ctx_init(&wctx, 0x1301u, key16, 16, iv12, 12) == 1);
  CHECK(bssl_aead_ctx_init(&rctx, 0x1301u, key16, 16, iv12, 12) == 1);

  const uint8_t msg[] = "M7-B 80B stack TLS 1.3 record test!";
  uint8_t rec[128], pt_out[128];
  size_t rec_cap = 10;  // intentionally too small -> must fail cleanly
  CHECK(bssl_tls_seal_record_m7b(&wctx, 0x17ULL | (4ULL << 8), msg, sizeof(msg),
                                 rec, &rec_cap) ==
        -static_cast<int64_t>(lqbe::BSSL_AD_INTERNAL_ERROR));
  rec_cap = sizeof(rec);
  CHECK(bssl_tls_seal_record_m7b(&wctx, 0x17ULL | (4ULL << 8), msg, sizeof(msg),
                                 rec, &rec_cap) == 1);
  size_t pt_cap = sizeof(pt_out);
  uint8_t ctype = 0;
  CHECK(bssl_tls_open_record_m7b(&rctx, rec, rec_cap, pt_out, &pt_cap, &ctype) == 1);
  CHECK(ctype == 0x17u && pt_cap == sizeof(msg));
  CHECK(std::memcmp(pt_out, msg, sizeof(msg)) == 0);
  // Exact in-place open (`out_pt == rec + 5`)
  rec_cap = sizeof(rec);
  CHECK(bssl_tls_seal_record_m7b(&wctx, 0x17ULL, msg, sizeof(msg), rec, &rec_cap) == 1);
  pt_cap = sizeof(rec) - 5;
  CHECK(bssl_tls_open_record_m7b(&rctx, rec, rec_cap, rec + 5, &pt_cap, &ctype) == 1);
  CHECK(ctype == 0x17u && pt_cap == sizeof(msg));
  CHECK(std::memcmp(rec + 5, msg, sizeof(msg)) == 0);
  bssl_aead_ctx_cleanup(&wctx);
  bssl_aead_ctx_cleanup(&rctx);

  // 6b. Fail-closed CSPRNG callback negative tests (null / failing / all-zero / HRR sentinel)
  auto cert_der = from_hex(kEd25519CertDerHex);
  auto seed = from_hex(kEd25519SeedHex);
  lqbe::BSSL_SERVER_CRED cred{};
  std::memcpy(cred.priv_seed, seed.data(), 32);
  auto pub_vec = from_hex(kEd25519PubHex);
  std::memcpy(cred.pubkey, pub_vec.data(), 32);
  cred.cert_der = cert_der.data();
  cred.cert_der_len = cert_der.size();

  std::vector<uint8_t> neg_arena(131072), bio_buf(65536);
  lqbe::BSSL_BIO_MEM neg_mem{};
  lqbe::BSSL_BIO neg_bio{};
  CHECK(bssl_bio_mem_init(&neg_mem, bio_buf.data(), bio_buf.size()) == 1);
  CHECK(bssl_bio_init(&neg_bio, bssl_bio_s_mem_bio(), &neg_mem) == 1);

  for (int mode = 0; mode < 4; mode++) {
    auto neg_ssl = std::vector<lqbe::BSSL_SSL>(1);
    CHECK(bssl_ssl_init(neg_ssl.data()) == 1);
    CHECK(bssl_ssl_set_arena(neg_ssl.data(), neg_arena.data(), neg_arena.size()) == 1);
    bssl_ssl_set_bio(neg_ssl.data(), &neg_bio, &neg_bio);
    if (mode < 3) {
      CHECK(bssl_ssl_set_connect_state(neg_ssl.data()) == 1);
      if (mode == 1) CHECK(bssl_ssl_set_rand(neg_ssl.data(), &failing_csprng, nullptr) == 1);
      if (mode == 2) CHECK(bssl_ssl_set_rand(neg_ssl.data(), &zero_csprng, nullptr) == 1);
    } else {
      CHECK(bssl_ssl_set_accept_state(neg_ssl.data(), &cred) == 1);
      CHECK(bssl_ssl_set_rand(neg_ssl.data(), &hrr_sentinel_csprng, nullptr) == 1);
    }
    int32_t rc = bssl_ssl_do_handshake(neg_ssl.data());
    CHECK(rc == -1);
    CHECK(bssl_ssl_get_error(neg_ssl.data(), rc) == lqbe::BSSL_ERROR_SSL);
  }

  // 6c. Full in-memory client <-> server TLS 1.3 handshake over `bssl_bio_s_mem_bio`
  std::vector<uint8_t> c2s_buf(65536), s2c_buf(65536);
  std::vector<uint8_t> cli_arena(131072), srv_arena(131072);
  lqbe::BSSL_BIO_MEM c2s_mem{}, s2c_mem{};
  lqbe::BSSL_BIO c2s_bio{}, s2c_bio{};
  CHECK(bssl_bio_mem_init(&c2s_mem, c2s_buf.data(), c2s_buf.size()) == 1);
  CHECK(bssl_bio_mem_init(&s2c_mem, s2c_buf.data(), s2c_buf.size()) == 1);
  CHECK(bssl_bio_init(&c2s_bio, bssl_bio_s_mem_bio(), &c2s_mem) == 1);
  CHECK(bssl_bio_init(&s2c_bio, bssl_bio_s_mem_bio(), &s2c_mem) == 1);

  auto cli = std::vector<lqbe::BSSL_SSL>(1);
  auto srv = std::vector<lqbe::BSSL_SSL>(1);
  DetRngState cli_rng{0x123456789abcdef1ULL};
  DetRngState srv_rng{0xfedcba9876543217ULL};

  CHECK(bssl_ssl_init(cli.data()) == 1);
  CHECK(bssl_ssl_set_arena(cli.data(), cli_arena.data(), cli_arena.size()) == 1);
  CHECK(bssl_ssl_set_connect_state(cli.data()) == 1);
  CHECK(bssl_ssl_set_rand(cli.data(), &det_csprng, &cli_rng) == 1);
  CHECK(bssl_ssl_set_trusted_root(&cli[0].srv.hs, cred.pubkey) == 1);
  CHECK(bssl_ssl_set_max_send_fragment(cli.data(), 64) == 1);
  bssl_ssl_set_bio(cli.data(), &s2c_bio, &c2s_bio);

  CHECK(bssl_ssl_init(srv.data()) == 1);
  CHECK(bssl_ssl_set_arena(srv.data(), srv_arena.data(), srv_arena.size()) == 1);
  CHECK(bssl_ssl_set_accept_state(srv.data(), &cred) == 1);
  CHECK(bssl_ssl_set_rand(srv.data(), &det_csprng, &srv_rng) == 1);
  bssl_ssl_set_bio(srv.data(), &c2s_bio, &s2c_bio);

  bool saw_want_read = false;
  for (int iter = 0; iter < 16; iter++) {
    if (!bssl_ssl_is_init_finished(cli.data())) {
      int32_t rc = bssl_ssl_do_handshake(cli.data());
      if (rc < 0) {
        CHECK(bssl_ssl_get_error(cli.data(), rc) == lqbe::BSSL_ERROR_WANT_READ);
        saw_want_read = true;
      } else {
        CHECK(rc == 1);
      }
    }
    if (!bssl_ssl_is_init_finished(srv.data())) {
      int32_t rc = bssl_ssl_do_handshake(srv.data());
      if (rc < 0) {
        CHECK(bssl_ssl_get_error(srv.data(), rc) == lqbe::BSSL_ERROR_WANT_READ);
        saw_want_read = true;
      } else {
        CHECK(rc == 1);
      }
    }
    if (bssl_ssl_is_init_finished(cli.data()) && bssl_ssl_is_init_finished(srv.data())) {
      break;
    }
  }
  CHECK(saw_want_read);
  CHECK(bssl_ssl_is_init_finished(cli.data()) == 1);
  CHECK(bssl_ssl_is_init_finished(srv.data()) == 1);

  // 6d. Multi-fragment SSL_write + SSL_peek + SSL_pending + chunked SSL_read
  uint8_t tx[200], peek_buf[32], rx[200];
  for (size_t i = 0; i < sizeof(tx); i++) tx[i] = static_cast<uint8_t>((i * 37u) ^ 0x5au);
  CHECK(bssl_ssl_write(cli.data(), tx, static_cast<int32_t>(sizeof(tx))) ==
        static_cast<int32_t>(sizeof(tx)));

  int32_t pk_n = bssl_ssl_peek(srv.data(), peek_buf, 16);
  CHECK(pk_n == 16 && std::memcmp(peek_buf, tx, 16) == 0);
  CHECK(bssl_ssl_pending(srv.data()) == 64);  // first 64B fragment buffered

  size_t rx_off = 0;
  while (rx_off < sizeof(tx)) {
    int32_t r = bssl_ssl_read(srv.data(), rx + rx_off, 17);
    CHECK(r > 0);
    rx_off += static_cast<size_t>(r);
  }
  CHECK(std::memcmp(rx, tx, sizeof(tx)) == 0);

  // 6e. BIO_f_ssl filter smoke test (`BIO_C_SET_SSL`, `bwrite`, `bread`)
  lqbe::BSSL_BIO ssl_filter{};
  CHECK(bssl_bio_init(&ssl_filter, bssl_bio_f_ssl(), nullptr) == 1);
  CHECK(ssl_filter.method->ctrl(&ssl_filter, lqbe::BSSL_BIO_C_SET_SSL, 1, srv.data()) == 1);
  const uint8_t pong[4] = {'P', 'O', 'N', 'G'};
  CHECK(ssl_filter.method->bwrite(&ssl_filter, pong, 4) == 4);
  uint8_t pong_rx[4] = {0};
  CHECK(bssl_ssl_read(cli.data(), pong_rx, 4) == 4);
  CHECK(std::memcmp(pong_rx, pong, 4) == 0);

  // 6f. Post-handshake KeyUpdate (requesting peer ACK) + bidirectional encrypted echo
  CHECK(bssl_ssl_key_update(cli.data(), 1) == 1);
  const uint8_t ku_msg[8] = {'K', 'U', '-', 'E', 'P', 'O', 'C', 'H'};
  CHECK(bssl_ssl_write(cli.data(), ku_msg, 8) == 8);
  uint8_t ku_rx[8] = {0};
  CHECK(bssl_ssl_read(srv.data(), ku_rx, 8) == 8);
  CHECK(std::memcmp(ku_rx, ku_msg, 8) == 0);
  CHECK(bssl_ssl_write(srv.data(), ku_msg, 8) == 8);
  CHECK(bssl_ssl_read(cli.data(), ku_rx, 8) == 8);
  CHECK(std::memcmp(ku_rx, ku_msg, 8) == 0);

  // 6g. Two-stage RFC 8446 SSL_shutdown
  CHECK(bssl_ssl_shutdown(cli.data()) == 0);
  CHECK(bssl_ssl_get_shutdown(cli.data()) == lqbe::BSSL_SENT_SHUTDOWN);
  uint8_t eof_byte = 0;
  int32_t zrc = bssl_ssl_read(srv.data(), &eof_byte, 1);
  CHECK(zrc == 0);
  CHECK(bssl_ssl_get_error(srv.data(), zrc) == lqbe::BSSL_ERROR_ZERO_RETURN);
  CHECK(bssl_ssl_shutdown(srv.data()) == 1);
  CHECK(bssl_ssl_shutdown(cli.data()) == 1);
  CHECK(bssl_ssl_get_shutdown(cli.data()) ==
        (lqbe::BSSL_SENT_SHUTDOWN | lqbe::BSSL_RECEIVED_SHUTDOWN));
  std::printf("[PASS] Track 6: M7-B 80B-stack records, BIO SSL_* HS/read/peek/write/KU/shutdown + CSPRNG\n");
}

// ============================================================================
// Track 7: TLS 1.3 PSK Resumption, NST, & mTLS (RFC 8448 §3/§4 KAT)
// ============================================================================
static void test_track7_psk_mtls() {
  // 7a. RFC 8448 §3/§4 resumption PSK, NST, ClientHello PSK binder, & resumption master secret
  auto sec3_res_master = from_hex(
      "7df235f2031d2a051287d02b0241b0bfdaf86cc856231f2d5aba46c434ec196c");
  auto sec3_psk_exp = from_hex(
      "4ecd0eb6ec3b4d87f5d6028f922ca4c5851a277fd41311c9e62d2c9492e1c4f3");
  auto sec4_ch_trunc_hash = from_hex(
      "63224b2e4573f2d3454ca84b9d009a04f6be9e05711a8396473aefa01e924a14");
  auto sec4_binder_exp = from_hex(
      "3add4fb2d8fdf822a0ca3cf7678ef5e88dae990141c5924d57bb6fa31b9e5f9d");
  auto sec3_ticket = from_hex(
      "2c035d829359ee5ff7af4ec900000000262a6494dc486d2c8a34cb33fa90bf1b"
      "0070ad3c498883c9367c09a2be785abc55cd226097a3a982117283f82a03a143"
      "efd3ff5dd36d64e861be7fd61d2827db279cce145077d454a3664d4e6da4d29e"
      "e03725a6a4dafcd0fc67d2aea70529513e3da2677fa5906c5b3f7d8f92f228bd"
      "a40dda721470f9fbf297b5aea617646fac5c03272e970727c621a79141ef5f7d"
      "e6505e5bfbc388e93343694093934ae4d357");
  auto sec4_ch_trunc = from_hex(
      "010001fc03031bc3ceb6bbe39cff938355b5a50adb6db21b7a6af649d7b4bc41"
      "9d7876487d95000006130113031302010001cd0000000b000900000673657276"
      "6572ff01000100000a00140012001d0017001800190100010101020103010400"
      "3300260024001d0020e4ffb68ac05f8d96c99da26698346c6be16482badddafe"
      "051a66b4f18d668f0b002a0000002b0003020304000d0020001e040305030603"
      "020308040805080604010501060102010402050206020202002d00020101001c"
      "0002400100150057000000000000000000000000000000000000000000000000"
      "0000000000000000000000000000000000000000000000000000000000000000"
      "0000000000000000000000000000000000000000000000000000000000000000"
      "2900dd00b800b22c035d829359ee5ff7af4ec900000000262a6494dc486d2c8a"
      "34cb33fa90bf1b0070ad3c498883c9367c09a2be785abc55cd226097a3a98211"
      "7283f82a03a143efd3ff5dd36d64e861be7fd61d2827db279cce145077d454a3"
      "664d4e6da4d29ee03725a6a4dafcd0fc67d2aea70529513e3da2677fa5906c5b"
      "3f7d8f92f228bda40dda721470f9fbf297b5aea617646fac5c03272e970727c6"
      "21a79141ef5f7de6505e5bfbc388e93343694093934ae4d357fad6aacb");

  uint8_t nonce0[2] = {0x00u, 0x00u};
  uint8_t psk_out[48], binder_out[48], rms_out[48];
  size_t psk_len = 0, binder_len = 0, rms_len = 0;

  CHECK(bssl_tls13_derive_session_psk(0x1301u, sec3_res_master.data(), nonce0, 2,
                                      psk_out, &psk_len) == 1);
  CHECK(psk_len == 32ULL && std::memcmp(psk_out, sec3_psk_exp.data(), 32) == 0);

  CHECK(bssl_tls13_compute_psk_binder_from_hash(0x1301u, psk_out, 32,
                                                sec4_ch_trunc_hash.data(),
                                                binder_out, &binder_len) == 1);
  CHECK(binder_len == 32ULL &&
        std::memcmp(binder_out, sec4_binder_exp.data(), 32) == 0);

  lqbe::BSSL_SSL_SESSION srv_sess{}, cli_sess{};
  bssl_session_init(&srv_sess);
  srv_sess.cipher_id = 0x1301u;
  srv_sess.ticket_lifetime = 30u;
  srv_sess.ticket_age_add = 0xfad6aac5u;
  srv_sess.nonce_len = 2u;
  srv_sess.ticket_len = static_cast<uint16_t>(sec3_ticket.size());
  std::memcpy(srv_sess.ticket, sec3_ticket.data(), sec3_ticket.size());

  uint8_t nst_wire[512];
  size_t nst_len = 0;
  CHECK(bssl_tls13_build_new_session_ticket(&srv_sess, 1024u, nst_wire, &nst_len,
                                            sizeof(nst_wire)) == 1);
  CHECK(nst_len == 205ULL);
  CHECK(bssl_tls13_parse_new_session_ticket(nst_wire, nst_len, 0x1301u,
                                            sec3_res_master.data(), &cli_sess) == 1);
  CHECK(cli_sess.resumable == 1u && cli_sess.secret_len == 32u);
  CHECK(std::memcmp(cli_sess.secret, sec3_psk_exp.data(), 32) == 0);

  // Compute + verify PSK binder directly over truncated RFC 8448 §4 ClientHello
  CHECK(bssl_tls13_compute_psk_binder(nullptr, &cli_sess, sec4_ch_trunc.data(),
                                      sec4_ch_trunc.size(), binder_out,
                                      &binder_len) == 1);
  CHECK(binder_len == 32ULL &&
        std::memcmp(binder_out, sec4_binder_exp.data(), 32) == 0);

  std::vector<uint8_t> sec4_ch_full = sec4_ch_trunc;
  sec4_ch_full.push_back(0x00u);
  sec4_ch_full.push_back(0x21u);
  sec4_ch_full.push_back(0x20u);
  sec4_ch_full.insert(sec4_ch_full.end(), sec4_binder_exp.begin(),
                      sec4_binder_exp.end());

  uint8_t rebuilt_ch[600];
  size_t pre_len = 287ULL;
  std::memcpy(rebuilt_ch, sec4_ch_full.data(), pre_len);
  write_u24_be(rebuilt_ch + 1ULL, pre_len - 4ULL);
  write_u16_be(rebuilt_ch + 49ULL, static_cast<uint16_t>(pre_len - 51ULL));
  size_t rebuilt_len = pre_len;
  CHECK(bssl_tls13_build_ch_psk_ext(nullptr, &cli_sess, 6u, rebuilt_ch,
                                    &rebuilt_len, sizeof(rebuilt_ch)) == 1);
  CHECK(rebuilt_len == 512ULL &&
        std::memcmp(rebuilt_ch, sec4_ch_full.data(), 512) == 0);

  lqbe::BSSL_PSK_CH_INFO ch_info{};
  CHECK(bssl_tls13_parse_ch_psk_exts(rebuilt_ch + 51ULL, 461ULL, &ch_info) == 1);
  CHECK(bssl_tls13_verify_psk_binder(
            nullptr, &cli_sess, rebuilt_ch,
            rebuilt_len - ch_info.binders_total_len,
            rebuilt_ch + 51ULL + ch_info.binder0_off, ch_info.binder0_len) == 1);

  auto sec4_master = from_hex(
      "e2d32d4ed66dd37897a0e80c84107503ce58bf8aad4cb55a5002d77ecb890ece");
  auto sec4_ch_cf_hash = from_hex(
      "c3c122e0bd907a4a3ff6112d8fd53dbf89c773d9552e8b6b9d56d361b3a97bf6");
  CHECK(bssl_tls13_derive_resumption_master_secret(
            0x1301u, sec4_master.data(), sec4_ch_cf_hash.data(), rms_out,
            &rms_len) == 1);
  CHECK(rms_len == 32ULL);
  CHECK(eq_hex(rms_out, 32,
               "5e95bdf1f89005ea2e9aa0ba85e728e3c19c5fe0c699e3f5bee59faebd0b5406"));

  // 7b. mTLS CertificateRequest + Client Certificate + Client CertificateVerify round-trip
  auto cert_der = from_hex(kEd25519CertDerHex);
  auto seed = from_hex(kEd25519SeedHex);
  lqbe::BSSL_CLIENT_CRED cli_cred{};
  std::memcpy(cli_cred.priv_seed, seed.data(), 32);
  auto cli_pub = from_hex(kEd25519PubHex);
  std::memcpy(cli_cred.pubkey, cli_pub.data(), 32);
  cli_cred.cert_der = cert_der.data();
  cli_cred.cert_der_len = cert_der.size();

  auto hs_cli = std::vector<lqbe::SSL_HANDSHAKE>(1);
  auto hs_srv = std::vector<lqbe::SSL_HANDSHAKE>(1);
  hs_cli[0].cipher_id = 0x1301u;
  hs_cli[0].hash_len = 32u;
  hs_srv[0].cipher_id = 0x1301u;
  hs_srv[0].hash_len = 32u;
  hs_srv[0].x509_method = bssl_default_x509_method();
  CHECK(bssl_ssl_set_trusted_root(hs_srv.data(), cli_cred.pubkey) == 1);

  CHECK(bssl_transcript_init(&hs_cli[0].transcript, nullptr, 0) == 1);
  CHECK(bssl_transcript_init_hash(&hs_cli[0].transcript, 0x1301u) == 1);
  CHECK(bssl_transcript_init(&hs_srv[0].transcript, nullptr, 0) == 1);
  CHECK(bssl_transcript_init_hash(&hs_srv[0].transcript, 0x1301u) == 1);

  const uint16_t sig_algs[3] = {lqbe::BSSL_SIGN_ED25519,
                                lqbe::BSSL_SIGN_ECDSA_SECP256R1_SHA256,
                                lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA256};
  uint8_t cr_msg[128], cert_msg[1024], cv_msg[128];
  size_t cr_len = 0, cert_len = 0, cv_len = 0;
  CHECK(bssl_tls13_build_cert_request(sig_algs, 3, cr_msg, &cr_len,
                                      sizeof(cr_msg)) == 1);
  uint16_t parsed_algs[8];
  size_t num_algs = 0;
  CHECK(bssl_tls13_parse_cert_request(cr_msg, cr_len, parsed_algs, 8, &num_algs) == 1);
  CHECK(num_algs == 3ULL && parsed_algs[0] == lqbe::BSSL_SIGN_ED25519);

  CHECK(bssl_transcript_update(&hs_cli[0].transcript, cr_msg, cr_len) == 1);
  CHECK(bssl_transcript_update(&hs_srv[0].transcript, cr_msg, cr_len) == 1);
  CHECK(bssl_tls13_build_client_cert(&cli_cred, cert_msg, &cert_len,
                                     sizeof(cert_msg)) == 1);
  CHECK(bssl_transcript_update(&hs_cli[0].transcript, cert_msg, cert_len) == 1);
  CHECK(bssl_tls13_build_client_cert_verify(&hs_cli[0], &cli_cred,
                                            lqbe::BSSL_SIGN_ED25519, cv_msg,
                                            &cv_len, sizeof(cv_msg)) == 1);
  CHECK(cv_len == 72ULL);

  uint8_t has_cert = 0;
  CHECK(bssl_tls13_srv_read_client_cert(hs_srv.data(), cert_msg, cert_len, 1u,
                                        &has_cert) == 1);
  CHECK(has_cert == 1u && hs_srv[0].cert_verified == 1u);
  CHECK(bssl_tls13_srv_read_client_cert_verify(hs_srv.data(), cv_msg, cv_len) == 1);
  std::printf("[PASS] Track 7: TLS 1.3 PSK/NST (RFC 8448 §4 KAT) & mTLS round-trip\n");
}

}  // namespace

int main() {
  test_track1_p384();
  test_track2_ecdsa_p256();
  test_track3_keccak_mlkem();
  test_track4_rsa_pss();
  test_track5_webpki();
  test_track6_m7b_ssl_bio();
  test_track7_psk_mtls();
  std::printf("ALL 7 M7 NATIVE MACHINE-CODE TRACKS PASSED (%d checks)!\n", g_checks);
  return 0;
}
