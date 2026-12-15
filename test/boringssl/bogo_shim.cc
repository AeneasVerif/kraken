// Upstream BoGo (`ssl/test/runner`) shim linking LeanQbe BoringSSL X64 binary.
#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/socket.h>
#include <unistd.h>

#include <algorithm>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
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
}  // namespace lqbe

extern "C" {
int32_t bssl_ssl_handshake_init(lqbe::SSL_HANDSHAKE *hs, uint16_t cipher_id,
                                uint8_t *tr_buf, size_t tr_cap,
                                const uint8_t *ch1, size_t ch1_len);
int32_t bssl_ssl_set_trusted_root(lqbe::SSL_HANDSHAKE *hs, const uint8_t *root_pk32);
int32_t bssl_x509_extract_ed25519_cert(const uint8_t *cert_der, size_t cert_len,
                                       size_t *out_tbs_off, size_t *out_tbs_len,
                                       uint8_t *out_pub32, size_t *out_sig_off);
int32_t bssl_tls13_set_sni(lqbe::SSL_HANDSHAKE *hs, const uint8_t *host,
                           size_t host_len);
int32_t bssl_tls13_set_alpn(lqbe::SSL_HANDSHAKE *hs, const uint8_t *protos,
                            size_t protos_len);
int32_t bssl_tls13_close_notify(lqbe::SSL_HANDSHAKE *hs, uint8_t *out_rec,
                                size_t *out_len);
int32_t bssl_tls13_build_client_hello_rec(lqbe::SSL_HANDSHAKE *hs,
                                          const uint8_t *sess_id, size_t sid_len,
                                          uint8_t *out_rec, size_t *out_rec_len,
                                          size_t out_cap);
int32_t bssl_tls13_client_recv_record(lqbe::SSL_HANDSHAKE *hs, const uint8_t *rec,
                                      size_t rec_len, uint8_t *out_rec,
                                      size_t *out_len);
int32_t bssl_tls13_client_feed_bytes(lqbe::SSL_HANDSHAKE *hs, const uint8_t *data,
                                     size_t data_len, uint8_t *out_rec,
                                     size_t *out_rec_len, size_t out_cap);
int32_t bssl_tls13_app_send_record(lqbe::SSL_HANDSHAKE *hs, const uint8_t *pt,
                                   size_t pt_len, uint8_t *out_rec,
                                   size_t *out_rec_len);
int32_t bssl_tls13_app_recv_record(lqbe::SSL_HANDSHAKE *hs, const uint8_t *rec,
                                   size_t rec_len, uint8_t *out_pt,
                                   size_t *out_len);
int32_t bssl_tls13_send_key_update(lqbe::SSL_HANDSHAKE *hs, uint8_t req_upd,
                                   uint8_t *out_rec, size_t *out_rec_len);
int32_t bssl_tls13_server_init(lqbe::SSL_SERVER_CTX *ctx, uint8_t *tr_buf,
                               size_t tr_cap, uint8_t *work_buf, size_t work_cap,
                               const lqbe::BSSL_SERVER_CRED *cred);
int32_t bssl_tls13_server_step(lqbe::SSL_SERVER_CTX *ctx, const uint8_t *in,
                               size_t in_len, uint8_t *out, size_t *out_len);
int32_t bssl_tls13_server_feed_bytes(lqbe::SSL_SERVER_CTX *ctx, const uint8_t *data,
                                     size_t data_len, uint8_t *out,
                                     size_t *out_len, size_t out_cap);
uint64_t ed25519_derive_pubkey_bytes(const uint8_t *seed, uint64_t slen,
                                     const uint8_t *u0, uint64_t l0,
                                     uint8_t *out_pub, uint64_t out_cap);
}

namespace {

static bool write_all(int fd, const uint8_t *buf, size_t n) {
  size_t off = 0;
  while (off < n) {
    ssize_t w = send(fd, buf + off, n - off, 0);
    if (w <= 0) return false;
    off += static_cast<size_t>(w);
  }
  return true;
}

static void close_socket_gracefully(int fd) {
  shutdown(fd, SHUT_WR);
  char buf[1024];
  while (recv(fd, buf, sizeof(buf), 0) > 0) {
  }
  close(fd);
}

static size_t pop_read_buf(lqbe::SSL_HANDSHAKE *hs, uint8_t *dst, size_t n) {
  if (hs->read_buf == nullptr || hs->read_buf_len == 0) return 0;
  size_t take = std::min(n, hs->read_buf_len);
  std::memcpy(dst, hs->read_buf, take);
  size_t rem = hs->read_buf_len - take;
  if (rem > 0) std::memmove(hs->read_buf, hs->read_buf + take, rem);
  hs->read_buf_len = rem;
  return take;
}

static bool read_all_buffered(int fd, lqbe::SSL_HANDSHAKE *hs, uint8_t *buf, size_t n) {
  size_t off = pop_read_buf(hs, buf, n);
  while (off < n) {
    ssize_t r = recv(fd, buf + off, n - off, 0);
    if (r <= 0) return false;
    off += static_cast<size_t>(r);
  }
  return true;
}

// Read one TLS record from `hs->read_buf` + TCP stream; returns -1 on clean
// EOF before header, 0 on malformed/truncated read, 1 on success.
static int recv_tls_record_buffered(int fd, lqbe::SSL_HANDSHAKE *hs,
                                    std::vector<uint8_t> &rec) {
  uint8_t hdr[5];
  if (pop_read_buf(hs, hdr, 1) == 0) {
    ssize_t first = recv(fd, hdr, 1, 0);
    if (first == 0) return -1;
    if (first < 0) return 0;
  }
  if (!read_all_buffered(fd, hs, hdr + 1, 4)) return 0;
  size_t body = (static_cast<size_t>(hdr[3]) << 8) | static_cast<size_t>(hdr[4]);
  rec.resize(5 + body);
  std::memcpy(rec.data(), hdr, 5);
  if (body > 0 && !read_all_buffered(fd, hs, rec.data() + 5, body)) return 0;
  return 1;
}

static std::vector<uint8_t> b64_decode(const std::string &in) {
  static const int T[256] = {
      -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
      -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
      -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,62,-1,-1,-1,63,
      52,53,54,55,56,57,58,59,60,61,-1,-1,-1,-1,-1,-1,
      -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,
      15,16,17,18,19,20,21,22,23,24,25,-1,-1,-1,-1,-1,
      -1,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
      41,42,43,44,45,46,47,48,49,50,51,-1,-1,-1,-1,-1,
  };
  std::vector<uint8_t> out;
  int val = 0, valb = -8;
  for (unsigned char c : in) {
    if (c >= 128 || T[c] == -1) continue;
    val = (val << 6) + T[c];
    valb += 6;
    if (valb >= 0) {
      out.push_back(static_cast<uint8_t>((val >> valb) & 0xFF));
      valb -= 8;
    }
  }
  return out;
}

static bool load_pem_der(const std::string &path, std::vector<uint8_t> &der) {
  std::ifstream f(path);
  if (!f) return false;
  std::string line, body;
  bool in_block = false;
  while (std::getline(f, line)) {
    if (line.rfind("-----BEGIN ", 0) == 0) { in_block = true; continue; }
    if (line.rfind("-----END ", 0) == 0) break;
    if (in_block) body += line;
  }
  if (body.empty()) return false;
  der = b64_decode(body);
  return !der.empty();
}

static bool extract_ed25519_seed_from_pkcs8(const std::vector<uint8_t> &pkcs8,
                                            uint8_t seed32[32]) {
  // Verify PKCS#8 Ed25519 OID 1.3.101.112 (`06 03 2b 65 70`) is present.
  static const uint8_t kEdOid[] = {0x06, 0x03, 0x2b, 0x65, 0x70};
  bool found = false;
  for (size_t i = 0; i + sizeof(kEdOid) <= pkcs8.size(); i++) {
    if (std::memcmp(pkcs8.data() + i, kEdOid, sizeof(kEdOid)) == 0) {
      found = true;
      break;
    }
  }
  if (!found || pkcs8.size() < 34) return false;
  // Standard PKCS#8 wraps raw 32-byte seed inside OCTET STRING (`04 20 <32B>`).
  if (pkcs8[pkcs8.size() - 34] == 0x04 && pkcs8[pkcs8.size() - 33] == 0x20) {
    std::memcpy(seed32, pkcs8.data() + pkcs8.size() - 32, 32);
    return true;
  }
  return false;
}

static void fill_urand(uint8_t *dst, size_t n) {
  std::ifstream f("/dev/urandom", std::ios::binary);
  if (f) f.read(reinterpret_cast<char *>(dst), static_cast<std::streamsize>(n));
}

struct ShimConfig {
  int port = -1;
  uint64_t shim_id = 0;
  bool ipv6 = false;
  bool is_handshaker_supported = false;
  bool is_server = false;
  bool shim_writes_first = false;
  bool shim_shuts_down = false;
  bool check_close_notify = false;
  bool key_update = false;
  bool key_update_before_read = false;
  bool verify_peer = false;
  bool expect_hrr = false;
  bool expect_no_hrr = false;
  bool expect_no_peer_cert = false;
  bool write_different_record_sizes = false;
  int min_version = 0;
  int max_version = 0;
  int expect_version = 0;
  int expect_cipher = 0;
  int expect_curve_id = 0;
  int expect_peer_signature_algorithm = 0;
  int resume_count = 0;
  int max_send_fragment = 16384;
  int read_size = 0;
  std::string key_file;
  std::string cert_file;
  std::string trust_cert;
  std::string host_name;
  std::string advertise_alpn;
  std::string shim_initial_write = "hello";
  int repeat_shim_initial_write = 1;
  std::vector<int> curves;
  std::vector<int> signing_prefs;
  std::vector<int> verify_prefs;
};

static bool contains_int(const std::vector<int> &v, int target) {
  return std::find(v.begin(), v.end(), target) != v.end();
}

static int parse_args(int argc, char **argv, ShimConfig &cfg) {
  for (int i = 1; i < argc; i++) {
    std::string a = argv[i];
    auto need_val = [&](std::string &out) -> bool {
      if (i + 1 >= argc) return false;
      out = argv[++i];
      return true;
    };
    auto need_int = [&](int &out) -> bool {
      std::string v;
      if (!need_val(v)) return false;
      try {
        out = std::stoi(v);
      } catch (...) {
        return false;
      }
      return true;
    };
    if (a == "-port") {
      if (!need_int(cfg.port)) return 1;
    } else if (a == "-shim-id") {
      std::string v;
      if (!need_val(v)) return 1;
      cfg.shim_id = std::stoull(v);
    } else if (a == "-ipv6") {
      cfg.ipv6 = true;
    } else if (a == "-is-handshaker-supported") {
      cfg.is_handshaker_supported = true;
    } else if (a == "-server") {
      cfg.is_server = true;
    } else if (a == "-key-file") {
      if (!need_val(cfg.key_file)) return 1;
    } else if (a == "-cert-file") {
      if (!need_val(cfg.cert_file)) return 1;
    } else if (a == "-trust-cert") {
      if (!need_val(cfg.trust_cert)) return 1;
    } else if (a == "-host-name") {
      if (!need_val(cfg.host_name)) return 1;
    } else if (a == "-advertise-alpn") {
      if (!need_val(cfg.advertise_alpn)) return 1;
    } else if (a == "-min-version") {
      if (!need_int(cfg.min_version)) return 1;
    } else if (a == "-max-version") {
      if (!need_int(cfg.max_version)) return 1;
    } else if (a == "-no-tls1" || a == "-no-tls11" || a == "-no-tls12") {
      // TLS 1.3-only implementation; disabling legacy versions is a no-op.
    } else if (a == "-no-tls13") {
      std::fprintf(stderr, "unsupported: -no-tls13\n");
      return 89;
    } else if (a == "-resume-count") {
      if (!need_int(cfg.resume_count)) return 1;
    } else if (a == "-enable-early-data") {
      std::fprintf(stderr, "unsupported: -enable-early-data\n");
      return 89;
    } else if (a == "-expect-version") {
      if (!need_int(cfg.expect_version)) return 1;
    } else if (a == "-expect-cipher") {
      if (!need_int(cfg.expect_cipher)) return 1;
    } else if (a == "-expect-curve-id") {
      if (!need_int(cfg.expect_curve_id)) return 1;
    } else if (a == "-expect-peer-signature-algorithm") {
      if (!need_int(cfg.expect_peer_signature_algorithm)) return 1;
    } else if (a == "-expect-hrr") {
      cfg.expect_hrr = true;
    } else if (a == "-expect-no-hrr") {
      cfg.expect_no_hrr = true;
    } else if (a == "-expect-no-peer-cert") {
      cfg.expect_no_peer_cert = true;
    } else if (a == "-expect-no-session" || a == "-expect-no-session-id" ||
               a == "-expect-no-secure-renegotiation" ||
               a == "-expect-no-server-name" || a == "-no-ticket") {
      // Stateless TLS 1.3-only core with no tickets, SNI echo, or renegotiation.
    } else if (a == "-shim-writes-first") {
      cfg.shim_writes_first = true;
    } else if (a == "-shim-initial-write") {
      if (!need_val(cfg.shim_initial_write)) return 1;
    } else if (a == "-repeat-shim-initial-write") {
      if (!need_int(cfg.repeat_shim_initial_write)) return 1;
    } else if (a == "-shim-shuts-down") {
      cfg.shim_shuts_down = true;
    } else if (a == "-check-close-notify") {
      cfg.check_close_notify = true;
    } else if (a == "-key-update") {
      cfg.key_update = true;
    } else if (a == "-key-update-before-read") {
      cfg.key_update_before_read = true;
    } else if (a == "-verify-peer") {
      cfg.verify_peer = true;
    } else if (a == "-max-send-fragment") {
      if (!need_int(cfg.max_send_fragment)) return 1;
    } else if (a == "-read-size") {
      if (!need_int(cfg.read_size)) return 1;
    } else if (a == "-write-different-record-sizes") {
      cfg.write_different_record_sizes = true;
    } else if (a == "-implicit-handshake" || a == "-async" ||
               a == "-no-op-extra-handshake" || a == "-handshake-twice" ||
               a == "-enable-all-curves") {
      // Wire-compatible flags for streaming TLS 1.3 shim.
    } else if (a == "-curves") {
      int v = 0;
      if (!need_int(v)) return 1;
      cfg.curves.push_back(v);
    } else if (a == "-signing-prefs") {
      int v = 0;
      if (!need_int(v)) return 1;
      cfg.signing_prefs.push_back(v);
    } else if (a == "-verify-prefs") {
      int v = 0;
      if (!need_int(v)) return 1;
      cfg.verify_prefs.push_back(v);
    } else if (a == "-cipher") {
      std::string dummy;
      if (!need_val(dummy)) return 1;
    } else {
      std::fprintf(stderr, "unimplemented flag: %s\n", a.c_str());
      return 89;
    }
  }
  if (cfg.resume_count > 0) {
    std::fprintf(stderr, "unsupported: -resume-count %d\n", cfg.resume_count);
    return 89;
  }
  if (cfg.min_version > 0x0304 || (cfg.max_version != 0 && cfg.max_version < 0x0304)) {
    std::fprintf(stderr, "unsupported TLS version range\n");
    return 89;
  }
  if (!cfg.curves.empty() &&
      !contains_int(cfg.curves, lqbe::BSSL_GROUP_X25519) &&
      !contains_int(cfg.curves, lqbe::BSSL_GROUP_SECP256R1)) {
    std::fprintf(stderr, "unsupported curves (neither X25519 nor P-256 requested)\n");
    return 89;
  }
  if (!cfg.signing_prefs.empty() && !contains_int(cfg.signing_prefs, 0x0807)) {
    std::fprintf(stderr, "unsupported signing-prefs (Ed25519 not included)\n");
    return 89;
  }
  if (!cfg.verify_prefs.empty() && !contains_int(cfg.verify_prefs, 0x0807)) {
    std::fprintf(stderr, "unsupported verify-prefs (Ed25519 not included)\n");
    return 89;
  }
  if (cfg.max_send_fragment <= 0 || cfg.max_send_fragment > 16384) {
    cfg.max_send_fragment = 16384;
  }
  return 0;
}

static int connect_runner(const ShimConfig &cfg) {
  int af = cfg.ipv6 ? AF_INET6 : AF_INET;
  int fd = socket(af, SOCK_STREAM, 0);
  if (fd < 0) return -1;
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
  if (cfg.ipv6) {
    sockaddr_in6 addr{};
    addr.sin6_family = AF_INET6;
    addr.sin6_port = htons(static_cast<uint16_t>(cfg.port));
    inet_pton(AF_INET6, "::1", &addr.sin6_addr);
    if (connect(fd, reinterpret_cast<sockaddr *>(&addr), sizeof(addr)) != 0) {
      close(fd);
      return -1;
    }
  } else {
    sockaddr_in addr{};
    addr.sin_family = AF_INET;
    addr.sin_port = htons(static_cast<uint16_t>(cfg.port));
    inet_pton(AF_INET, "127.0.0.1", &addr.sin_addr);
    if (connect(fd, reinterpret_cast<sockaddr *>(&addr), sizeof(addr)) != 0) {
      close(fd);
      return -1;
    }
  }
  uint8_t id_le[8];
  for (int i = 0; i < 8; i++) {
    id_le[i] = static_cast<uint8_t>((cfg.shim_id >> (8 * i)) & 0xFF);
  }
  if (!write_all(fd, id_le, 8)) {
    close(fd);
    return -1;
  }
  return fd;
}

static void report_alert(int rc, bool peer_alert = false) {
  int ad = rc < 0 ? -rc : 80;
  if (peer_alert) {
    switch (ad) {
      case 10: std::fprintf(stderr, ":SSLV3_ALERT_UNEXPECTED_MESSAGE:\n"); return;
      case 20: std::fprintf(stderr, ":SSLV3_ALERT_BAD_RECORD_MAC:\n"); return;
      case 22: std::fprintf(stderr, ":TLSV1_ALERT_RECORD_OVERFLOW:\n"); return;
      case 30: std::fprintf(stderr, ":SSLV3_ALERT_DECOMPRESSION_FAILURE:\n"); return;
      case 40: std::fprintf(stderr, ":SSLV3_ALERT_HANDSHAKE_FAILURE:\n"); return;
      case 42: std::fprintf(stderr, ":SSLV3_ALERT_BAD_CERTIFICATE:\n"); return;
      case 43: std::fprintf(stderr, ":SSLV3_ALERT_UNSUPPORTED_CERTIFICATE:\n"); return;
      case 44: std::fprintf(stderr, ":SSLV3_ALERT_CERTIFICATE_REVOKED:\n"); return;
      case 45: std::fprintf(stderr, ":SSLV3_ALERT_CERTIFICATE_EXPIRED:\n"); return;
      case 46: std::fprintf(stderr, ":SSLV3_ALERT_CERTIFICATE_UNKNOWN:\n"); return;
      case 47: std::fprintf(stderr, ":SSLV3_ALERT_ILLEGAL_PARAMETER:\n"); return;
      case 48: std::fprintf(stderr, ":TLSV1_ALERT_UNKNOWN_CA:\n"); return;
      case 49: std::fprintf(stderr, ":TLSV1_ALERT_ACCESS_DENIED:\n"); return;
      case 50: std::fprintf(stderr, ":TLSV1_ALERT_DECODE_ERROR:\n"); return;
      case 51: std::fprintf(stderr, ":TLSV1_ALERT_DECRYPT_ERROR:\n"); return;
      case 70: std::fprintf(stderr, ":TLSV1_ALERT_PROTOCOL_VERSION:\n"); return;
      case 71: std::fprintf(stderr, ":TLSV1_ALERT_INSUFFICIENT_SECURITY:\n"); return;
      case 80: std::fprintf(stderr, ":TLSV1_ALERT_INTERNAL_ERROR:\n"); return;
      case 86: std::fprintf(stderr, ":TLSV1_ALERT_INAPPROPRIATE_FALLBACK:\n"); return;
      case 90: std::fprintf(stderr, ":TLSV1_ALERT_USER_CANCELLED:\n"); return;
      case 109: std::fprintf(stderr, ":TLSV1_ALERT_MISSING_EXTENSION:\n"); return;
      case 110: std::fprintf(stderr, ":TLSV1_ALERT_UNSUPPORTED_EXTENSION:\n"); return;
      case 112: std::fprintf(stderr, ":TLSV1_ALERT_UNRECOGNIZED_NAME:\n"); return;
      case 116: std::fprintf(stderr, ":TLSV1_ALERT_CERTIFICATE_REQUIRED:\n"); return;
      case 120: std::fprintf(stderr, ":TLSV1_ALERT_NO_APPLICATION_PROTOCOL:\n"); return;
      default: std::fprintf(stderr, ":TLSV1_ALERT_INTERNAL_ERROR: (%d)\n", ad); return;
    }
  }
  switch (ad) {
    case 10: std::fprintf(stderr, ":UNEXPECTED_MESSAGE:\n"); break;
    case 20: std::fprintf(stderr, ":DECRYPTION_FAILED_OR_BAD_RECORD_MAC:\n"); break;
    case 22: std::fprintf(stderr, ":DATA_LENGTH_TOO_LONG:\n"); break;
    case 40: std::fprintf(stderr, ":HANDSHAKE_FAILURE:\n"); break;
    case 42: std::fprintf(stderr, ":BAD_CERTIFICATE:\n"); break;
    case 43: std::fprintf(stderr, ":UNSUPPORTED_CERTIFICATE:\n"); break;
    case 44: std::fprintf(stderr, ":CERTIFICATE_REVOKED:\n"); break;
    case 45: std::fprintf(stderr, ":CERTIFICATE_EXPIRED:\n"); break;
    case 46: std::fprintf(stderr, ":CERTIFICATE_UNKNOWN:\n"); break;
    case 47: std::fprintf(stderr, ":ILLEGAL_PARAMETER:\n"); break;
    case 48: std::fprintf(stderr, ":UNKNOWN_CA:\n"); break;
    case 50: std::fprintf(stderr, ":DECODE_ERROR:\n"); break;
    case 51: std::fprintf(stderr, ":DECRYPT_ERROR:\n"); break;
    case 70: std::fprintf(stderr, ":UNSUPPORTED_PROTOCOL:\n"); break;
    case 71: std::fprintf(stderr, ":INSUFFICIENT_SECURITY:\n"); break;
    case 80: std::fprintf(stderr, ":INTERNAL_ERROR:\n"); break;
    case 86: std::fprintf(stderr, ":INAPPROPRIATE_FALLBACK:\n"); break;
    case 90: std::fprintf(stderr, ":USER_CANCELED:\n"); break;
    case 109: std::fprintf(stderr, ":MISSING_EXTENSION:\n"); break;
    case 110: std::fprintf(stderr, ":UNSUPPORTED_EXTENSION:\n"); break;
    case 112: std::fprintf(stderr, ":UNRECOGNIZED_NAME:\n"); break;
    case 116: std::fprintf(stderr, ":CERTIFICATE_REQUIRED:\n"); break;
    case 120: std::fprintf(stderr, ":NO_APPLICATION_PROTOCOL:\n"); break;
    default: std::fprintf(stderr, ":INTERNAL_ERROR: (%d)\n", ad); break;
  }
}

static bool check_handshake_expectations(const ShimConfig &cfg,
                                         const lqbe::SSL_HANDSHAKE &hs,
                                         bool is_server) {
  if (cfg.expect_version != 0 && cfg.expect_version != 0x0304) {
    std::fprintf(stderr, "want version %04x, got 0304\n", cfg.expect_version);
    return false;
  }
  if (cfg.expect_cipher != 0 &&
      cfg.expect_cipher != static_cast<int>(hs.cipher_id)) {
    std::fprintf(stderr, "Cipher ID was %04x, wanted %04x\n",
                 static_cast<unsigned>(hs.cipher_id), cfg.expect_cipher);
    return false;
  }
  int actual_group = hs.selected_group != 0u
                         ? static_cast<int>(hs.selected_group)
                         : static_cast<int>(lqbe::BSSL_GROUP_X25519);
  if (cfg.expect_curve_id != 0 && cfg.expect_curve_id != actual_group) {
    std::fprintf(stderr, "curve_id was %04x, wanted %04x\n",
                 actual_group, cfg.expect_curve_id);
    return false;
  }
  int peer_sig = hs.negotiated_sig_alg != 0u
                     ? static_cast<int>(hs.negotiated_sig_alg)
                     : ((!is_server && hs.cert_verified != 0u) ? 0x0807 : 0);
  if (cfg.expect_peer_signature_algorithm != 0 &&
      cfg.expect_peer_signature_algorithm != peer_sig) {
    std::fprintf(stderr, "Peer signature algorithm was %04x, wanted %04x.\n",
                 peer_sig, cfg.expect_peer_signature_algorithm);
    return false;
  }
  if (cfg.expect_hrr && hs.hrr_received == 0u) {
    std::fprintf(stderr, "Got no HRR, but wanted HRR.\n");
    return false;
  }
  if (cfg.expect_no_hrr && hs.hrr_received != 0u) {
    std::fprintf(stderr, "Got HRR, but wanted no HRR.\n");
    return false;
  }
  if (cfg.expect_no_peer_cert && !is_server && hs.cert_verified != 0u) {
    std::fprintf(stderr, "Received unexpected peer certificate.\n");
    return false;
  }
  return true;
}

static bool app_send_chunked(int fd, lqbe::SSL_HANDSHAKE *hs, const uint8_t *data,
                             size_t len, size_t max_frag,
                             std::vector<uint8_t> &out_buf) {
  size_t off = 0;
  while (off < len) {
    size_t chunk = std::min(len - off, max_frag);
    size_t slen = 0;
    int rc = bssl_tls13_app_send_record(hs, data + off, chunk, out_buf.data(), &slen);
    if (slen > 0 && !write_all(fd, out_buf.data(), slen)) return false;
    if (rc != 1) {
      if (rc < 0) report_alert(rc, hs->peer_alert_received != 0u);
      return false;
    }
    off += chunk;
  }
  return true;
}

static void send_close_notify(int fd, lqbe::SSL_HANDSHAKE *hs,
                              std::vector<uint8_t> &out_buf) {
  if (hs->dead != 0u || hs->state != lqbe::BSSL_STATE_DONE) return;
  size_t olen = 0;
  if (bssl_tls13_close_notify(hs, out_buf.data(), &olen) == 1 && olen > 0) {
    write_all(fd, out_buf.data(), olen);
  }
}

static int run_app_exchange(int fd, lqbe::SSL_HANDSHAKE *hs, const ShimConfig &cfg,
                            std::vector<uint8_t> &out_buf) {
  size_t max_frag = static_cast<size_t>(cfg.max_send_fragment);
  std::vector<uint8_t> rec;
  std::vector<uint8_t> pt(32768);

  if (cfg.write_different_record_sizes) {
    static const size_t kRecordSizes[] = {
        0, 1, 255, 256, 257, 16383, 16384, 16385, 32767, 32768, 32769};
    std::vector<uint8_t> payload(32769, 0x42u);
    for (size_t sz : kRecordSizes) {
      if (!app_send_chunked(fd, hs, payload.data(), sz, max_frag, out_buf)) {
        return 1;
      }
    }
    send_close_notify(fd, hs, out_buf);
    return 0;
  }

  if (cfg.shim_writes_first) {
    for (int i = 0; i < cfg.repeat_shim_initial_write; i++) {
      if (!app_send_chunked(
              fd, hs,
              reinterpret_cast<const uint8_t *>(cfg.shim_initial_write.data()),
              cfg.shim_initial_write.size(), max_frag, out_buf)) {
        std::fprintf(stderr, "shim_writes_first failed\n");
        return 1;
      }
    }
  }

  if (cfg.shim_shuts_down) {
    send_close_notify(fd, hs, out_buf);
    if (cfg.check_close_notify) {
      for (;;) {
        int rr = recv_tls_record_buffered(fd, hs, rec);
        if (rr <= 0) {
          std::fprintf(stderr, "Unexpected SSL_shutdown result: -1 != 1\n");
          return 1;
        }
        size_t olen = 0;
        int rc = bssl_tls13_app_recv_record(hs, rec.data(), rec.size(),
                                            pt.data(), &olen);
        if (rc == 0) return 0;
        if (rc < 0) {
          if (olen > 0) write_all(fd, pt.data(), olen);
          report_alert(rc, hs->peer_alert_received != 0u);
          return 1;
        }
        if (rc == 2 && olen > 0) {
          if (!write_all(fd, pt.data(), olen)) return 1;
        }
      }
    }
    return 0;
  }

  bool got_close_notify = false;
  for (;;) {
    if (cfg.key_update_before_read) {
      size_t klen = 0;
      int krc = bssl_tls13_send_key_update(hs, 0, out_buf.data(), &klen);
      if (klen > 0 && !write_all(fd, out_buf.data(), klen)) return 1;
      if (krc != 1) {
        if (krc < 0) report_alert(krc, hs->peer_alert_received != 0u);
        return 1;
      }
    }
    int rr = recv_tls_record_buffered(fd, hs, rec);
    if (rr == -1) break;
    if (rr == 0) {
      std::fprintf(stderr, "app recv_tls_record read error\n");
      return 1;
    }
    size_t olen = 0;
    int rc = bssl_tls13_app_recv_record(hs, rec.data(), rec.size(),
                                        pt.data(), &olen);
    if (rc == 0) {
      got_close_notify = true;
      break;
    }
    if (rc < 0) {
      if (olen > 0) write_all(fd, pt.data(), olen);
      report_alert(rc, hs->peer_alert_received != 0u);
      return 1;
    }
    if (rc == 2) {
      if (olen > 0 && !write_all(fd, pt.data(), olen)) return 1;
      continue;
    }
    if (rc == 1 && olen > 0) {
      if (cfg.key_update) {
        size_t klen = 0;
        int krc = bssl_tls13_send_key_update(hs, 0, out_buf.data(), &klen);
        if (klen > 0 && !write_all(fd, out_buf.data(), klen)) return 1;
        if (krc != 1) {
          if (krc < 0) report_alert(krc, hs->peer_alert_received != 0u);
          return 1;
        }
      }
      for (size_t i = 0; i < olen; i++) pt[i] ^= 0xffu;
      if (!app_send_chunked(fd, hs, pt.data(), olen, max_frag, out_buf)) {
        return 1;
      }
    }
  }

  if (cfg.check_close_notify && !got_close_notify) {
    std::fprintf(stderr, "Unexpected SSL_shutdown result: -1 != 1\n");
    return 1;
  }
  send_close_notify(fd, hs, out_buf);
  return 0;
}

static int run_client(int fd, const ShimConfig &cfg) {
  if (cfg.verify_peer && cfg.trust_cert.empty()) {
    std::fprintf(stderr, "verify_peer without trust_cert\n");
    return 1;
  }
  lqbe::SSL_HANDSHAKE hs{};
  std::vector<uint8_t> tr_buf(65536), work_buf(65552), hs_buf(65536);
  std::vector<uint8_t> read_buf(65536), out_buf(65536), sid(32);

  if (bssl_ssl_handshake_init(&hs, 0x1301u, tr_buf.data(), tr_buf.size(),
                              nullptr, 0) != 1) {
    std::fprintf(stderr, "handshake_init failed\n");
    return 1;
  }
  hs.work_buf = work_buf.data();
  hs.work_cap = work_buf.size();
  hs.hs_buf = hs_buf.data();
  hs.hs_buf_cap = hs_buf.size();
  hs.read_buf = read_buf.data();
  hs.read_buf_cap = read_buf.size();

  // Pick preferred supported curve from `-curves` (X25519 or P-256).
  for (int c : cfg.curves) {
    if (c == lqbe::BSSL_GROUP_X25519 || c == lqbe::BSSL_GROUP_SECP256R1) {
      hs.selected_group = static_cast<uint16_t>(c);
      break;
    }
  }

  if (!cfg.host_name.empty()) {
    if (cfg.host_name.size() > 64) {
      std::fprintf(stderr, "host_name exceeds 64B buffer\n");
      return 89;
    }
    if (bssl_tls13_set_sni(&hs,
                           reinterpret_cast<const uint8_t *>(cfg.host_name.data()),
                           cfg.host_name.size()) != 1) {
      std::fprintf(stderr, "bssl_tls13_set_sni failed\n");
      return 1;
    }
  }
  if (!cfg.advertise_alpn.empty()) {
    if (cfg.advertise_alpn.size() > 32) {
      std::fprintf(stderr, "advertise_alpn exceeds 32B buffer\n");
      return 89;
    }
    if (bssl_tls13_set_alpn(
            &hs, reinterpret_cast<const uint8_t *>(cfg.advertise_alpn.data()),
            cfg.advertise_alpn.size()) != 1) {
      std::fprintf(stderr, "bssl_tls13_set_alpn failed\n");
      return 1;
    }
  }

  if (!cfg.trust_cert.empty()) {
    std::vector<uint8_t> trust_der;
    size_t tbs_off = 0, tbs_len = 0, sig_off = 0;
    uint8_t root_pk[32];
    if (load_pem_der(cfg.trust_cert, trust_der) &&
        bssl_x509_extract_ed25519_cert(trust_der.data(), trust_der.size(),
                                       &tbs_off, &tbs_len, root_pk, &sig_off) == 1) {
      if (bssl_ssl_set_trusted_root(&hs, root_pk) != 1) {
        std::fprintf(stderr, "failed to set Ed25519 trusted root\n");
        return 1;
      }
    } else if (cfg.verify_peer) {
      std::fprintf(stderr, "unsupported non-Ed25519 trust_cert with -verify-peer\n");
      return 89;
    }
  }
  fill_urand(hs.client_random, 32);
  fill_urand(hs.ecdhe_private, 32);
  fill_urand(sid.data(), 32);

  size_t olen = 0;
  if (bssl_tls13_build_client_hello_rec(&hs, sid.data(), 32, out_buf.data(), &olen,
                                        out_buf.size()) != 1) {
    std::fprintf(stderr, "build_client_hello_rec failed\n");
    return 1;
  }
  if (!write_all(fd, out_buf.data(), olen)) {
    std::fprintf(stderr, "write ClientHello failed\n");
    return 1;
  }

  uint8_t chunk[4096];
  while (hs.state != lqbe::BSSL_STATE_DONE) {
    ssize_t n = recv(fd, chunk, sizeof(chunk), 0);
    if (n <= 0) {
      std::fprintf(stderr, "EOF/read error during client handshake\n");
      return 1;
    }
    olen = 0;
    int rc = bssl_tls13_client_feed_bytes(&hs, chunk, static_cast<size_t>(n),
                                          out_buf.data(), &olen, out_buf.size());
    if (olen > 0 && !write_all(fd, out_buf.data(), olen)) return 1;
    if (rc < 0) {
      report_alert(rc, hs.peer_alert_received != 0u);
      return 1;
    }
  }

  if (!check_handshake_expectations(cfg, hs, false)) return 1;
  return run_app_exchange(fd, &hs, cfg, out_buf);
}

static int run_server(int fd, const ShimConfig &cfg) {
  if (cfg.verify_peer) {
    std::fprintf(stderr, "unsupported: server -verify-peer\n");
    return 89;
  }
  std::vector<uint8_t> cert_der, pkcs8_der;
  if (cfg.cert_file.empty() || cfg.key_file.empty() ||
      !load_pem_der(cfg.cert_file, cert_der) ||
      !load_pem_der(cfg.key_file, pkcs8_der)) {
    std::fprintf(stderr, "missing or unreadable server cert/key\n");
    return 89;
  }
  lqbe::BSSL_SERVER_CRED cred{};
  if (!extract_ed25519_seed_from_pkcs8(pkcs8_der, cred.priv_seed)) {
    std::fprintf(stderr, "non-Ed25519 server key\n");
    return 89;
  }
  uint8_t dummy = 0;
  if (ed25519_derive_pubkey_bytes(cred.priv_seed, 32, &dummy, 0,
                                  cred.pubkey, 32) != 1) {
    return 1;
  }
  cred.cert_der = cert_der.data();
  cred.cert_der_len = cert_der.size();

  lqbe::SSL_SERVER_CTX ctx{};
  std::vector<uint8_t> tr_buf(65536), work_buf(65552), hs_buf(65536);
  std::vector<uint8_t> read_buf(65536), out_buf(65536);
  if (bssl_tls13_server_init(&ctx, tr_buf.data(), tr_buf.size(),
                             work_buf.data(), work_buf.size(), &cred) != 1) {
    return 1;
  }
  ctx.hs.hs_buf = hs_buf.data();
  ctx.hs.hs_buf_cap = hs_buf.size();
  ctx.hs.read_buf = read_buf.data();
  ctx.hs.read_buf_cap = read_buf.size();
  fill_urand(ctx.hs.server_random, 32);
  fill_urand(ctx.hs.ecdhe_private, 32);

  uint8_t chunk[4096];
  while (ctx.srv_state != lqbe::BSSL_SRV_DONE) {
    ssize_t n = recv(fd, chunk, sizeof(chunk), 0);
    if (n <= 0) {
      std::fprintf(stderr, "EOF/read error during server handshake\n");
      return 1;
    }
    size_t olen = 0;
    int rc = bssl_tls13_server_feed_bytes(&ctx, chunk, static_cast<size_t>(n),
                                          out_buf.data(), &olen, out_buf.size());
    if (olen > 0 && !write_all(fd, out_buf.data(), olen)) return 1;
    if (rc < 0) {
      report_alert(rc, ctx.hs.peer_alert_received != 0u);
      return 1;
    }
  }

  if (!check_handshake_expectations(cfg, ctx.hs, true)) return 1;
  return run_app_exchange(fd, &ctx.hs, cfg, out_buf);
}

}  // namespace

int main(int argc, char **argv) {
  std::signal(SIGPIPE, SIG_IGN);
  struct DoneGuard {
    ~DoneGuard() { std::fprintf(stderr, "--- DONE ---\n"); }
  } done_guard;

  ShimConfig cfg;
  int prc = parse_args(argc, argv, cfg);
  if (prc != 0) return prc;
  if (cfg.is_handshaker_supported) {
    std::printf("No\n");
    return 0;
  }
  if (cfg.port < 0) {
    std::fprintf(stderr, "missing -port\n");
    return 1;
  }
  int fd = connect_runner(cfg);
  if (fd < 0) {
    std::fprintf(stderr, "connect failed\n");
    return 1;
  }
  int rc = cfg.is_server ? run_server(fd, cfg) : run_client(fd, cfg);
  close_socket_gracefully(fd);
  return rc;
}
