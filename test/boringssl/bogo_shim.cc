// Upstream BoGo (`ssl/test/runner`) shim linking LeanQbe BoringSSL X64 binary.
#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/socket.h>
#include <unistd.h>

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
                                const uint8_t *rand32, const uint8_t *priv32);
int32_t bssl_ssl_set_trusted_root(lqbe::SSL_HANDSHAKE *hs, const uint8_t *root_pk32);
int32_t bssl_x509_extract_ed25519_cert(const uint8_t *cert_der, size_t cert_len,
                                       size_t *out_tbs_off, size_t *out_tbs_len,
                                       uint8_t *out_pub32, size_t *out_sig_off);
int32_t bssl_tls13_build_client_hello_rec(lqbe::SSL_HANDSHAKE *hs,
                                          const uint8_t *sess_id, size_t sid_len,
                                          uint8_t *out_rec, size_t *out_rec_len,
                                          size_t out_cap);
int32_t bssl_tls13_client_recv_record(lqbe::SSL_HANDSHAKE *hs, const uint8_t *rec,
                                      size_t rec_len, uint8_t *out_rec,
                                      size_t *out_len);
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
uint64_t ed25519_derive_pubkey_bytes(const uint8_t *seed, uint64_t slen,
                                     const uint8_t *u0, uint64_t l0,
                                     uint8_t *out_pub, uint64_t out_cap);
}

namespace {

static bool read_all(int fd, uint8_t *buf, size_t n) {
  size_t off = 0;
  while (off < n) {
    ssize_t r = recv(fd, buf + off, n - off, 0);
    if (r <= 0) return false;
    off += static_cast<size_t>(r);
  }
  return true;
}

static bool write_all(int fd, const uint8_t *buf, size_t n) {
  size_t off = 0;
  while (off < n) {
    ssize_t w = send(fd, buf + off, n - off, 0);
    if (w <= 0) return false;
    off += static_cast<size_t>(w);
  }
  return true;
}

// Read one TLS record from TCP stream; returns -1 on clean EOF before header,
// 0 on malformed/overflow, 1 on success.
static int recv_tls_record(int fd, std::vector<uint8_t> &rec) {
  uint8_t hdr[5];
  ssize_t first = recv(fd, hdr, 1, 0);
  if (first == 0) return -1;
  if (first < 0) return 0;
  if (!read_all(fd, hdr + 1, 4)) return 0;
  size_t body = (static_cast<size_t>(hdr[3]) << 8) | static_cast<size_t>(hdr[4]);
  if (body > 18432) return 0;
  rec.resize(5 + body);
  std::memcpy(rec.data(), hdr, 5);
  if (body > 0 && !read_all(fd, rec.data() + 5, body)) return 0;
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
  bool verify_peer = false;
  int min_version = 0;
  int max_version = 0;
  std::string key_file;
  std::string cert_file;
  std::string trust_cert;
  std::string shim_initial_write = "hello";
  int repeat_shim_initial_write = 1;
};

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
      out = std::stoi(v);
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
    } else if (a == "-min-version") {
      if (!need_int(cfg.min_version)) return 1;
    } else if (a == "-max-version") {
      if (!need_int(cfg.max_version)) return 1;
    } else if (a == "-shim-writes-first") {
      cfg.shim_writes_first = true;
    } else if (a == "-shim-shuts-down") {
      cfg.shim_shuts_down = true;
    } else if (a == "-check-close-notify") {
      cfg.check_close_notify = true;
    } else if (a == "-key-update") {
      cfg.key_update = true;
    } else if (a == "-verify-peer") {
      cfg.verify_peer = true;
    } else if (a == "-enable-all-curves") {
      // Accepted cleanly; X25519 is active.
    } else if (a == "-curves" || a == "-cipher") {
      std::string dummy;
      if (!need_val(dummy)) return 1;
    } else {
      std::fprintf(stderr, "unimplemented flag: %s\n", a.c_str());
      return 89;
    }
  }
  if (cfg.min_version > 0x0304 || (cfg.max_version != 0 && cfg.max_version < 0x0304)) {
    std::fprintf(stderr, "unsupported TLS version range\n");
    return 89;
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

static void report_alert(int rc) {
  int ad = rc < 0 ? -rc : 80;
  switch (ad) {
    case 10: std::fprintf(stderr, "UNEXPECTED_MESSAGE\n"); break;
    case 20: std::fprintf(stderr, "DECRYPTION_FAILED_OR_BAD_RECORD_MAC\n"); break;
    case 22: std::fprintf(stderr, "DATA_LENGTH_TOO_LONG\n"); break;
    case 40: std::fprintf(stderr, "HANDSHAKE_FAILURE\n"); break;
    case 47: std::fprintf(stderr, "ILLEGAL_PARAMETER\n"); break;
    case 50: std::fprintf(stderr, "DECODE_ERROR\n"); break;
    case 51: std::fprintf(stderr, "DECRYPT_ERROR\n"); break;
    case 70: std::fprintf(stderr, "UNSUPPORTED_PROTOCOL\n"); break;
    case 109: std::fprintf(stderr, "MISSING_EXTENSION\n"); break;
    default: std::fprintf(stderr, "INTERNAL_ERROR (%d)\n", ad); break;
  }
}

static int run_client(int fd, const ShimConfig &cfg) {
  if (cfg.verify_peer && cfg.trust_cert.empty()) {
    std::fprintf(stderr, "verify_peer without trust_cert\n");
    return 1;
  }
  lqbe::SSL_HANDSHAKE hs{};
  std::vector<uint8_t> tr_buf(65536), out_buf(65536), sid(32);

  if (bssl_ssl_handshake_init(&hs, 0x1301u, tr_buf.data(), tr_buf.size(), nullptr, 0) != 1) {
    std::fprintf(stderr, "handshake_init failed\n");
    return 1;
  }
  if (!cfg.trust_cert.empty()) {
    std::vector<uint8_t> trust_der;
    size_t tbs_off = 0, tbs_len = 0, sig_off = 0;
    uint8_t root_pk[32];
    if (!load_pem_der(cfg.trust_cert, trust_der) ||
        bssl_x509_extract_ed25519_cert(trust_der.data(), trust_der.size(),
                                       &tbs_off, &tbs_len, root_pk, &sig_off) != 1 ||
        bssl_ssl_set_trusted_root(&hs, root_pk) != 1) {
      std::fprintf(stderr, "failed to load Ed25519 trust_cert\n");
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

  std::vector<uint8_t> rec;
  while (hs.state != lqbe::BSSL_STATE_DONE) {
    int rr = recv_tls_record(fd, rec);
    if (rr <= 0) {
      std::fprintf(stderr, "EOF/read error during client handshake\n");
      return 1;
    }
    olen = 0;
    int rc = bssl_tls13_client_recv_record(&hs, rec.data(), rec.size(), out_buf.data(), &olen);
    if (olen > 0 && !write_all(fd, out_buf.data(), olen)) return 1;
    if (rc < 0) {
      report_alert(rc);
      return 1;
    }
  }

  if (cfg.shim_writes_first) {
    olen = 0;
    int rc = bssl_tls13_app_send_record(
        &hs, reinterpret_cast<const uint8_t *>(cfg.shim_initial_write.data()),
        cfg.shim_initial_write.size(), out_buf.data(), &olen);
    if (rc != 1 || !write_all(fd, out_buf.data(), olen)) {
      std::fprintf(stderr, "shim_writes_first failed rc=%d\n", rc);
      return 1;
    }
  }

  if (!cfg.shim_shuts_down) {
    std::vector<uint8_t> pt(32768);
    for (;;) {
      int rr = recv_tls_record(fd, rec);
      if (rr == -1) break;
      if (rr == 0) {
        std::fprintf(stderr, "app recv_tls_record read error\n");
        return 1;
      }
      olen = 0;
      int rc = bssl_tls13_app_recv_record(&hs, rec.data(), rec.size(), pt.data(), &olen);
      if (rc == 0) break;  // close_notify
      if (rc < 0) {
        report_alert(rc);
        return 1;
      }
      if (rc == 2 && olen > 0) {
        if (!write_all(fd, pt.data(), olen)) return 1;
        continue;
      }
      if (rc == 1 && olen > 0) {
        if (cfg.key_update) {
          size_t klen = 0;
          if (bssl_tls13_send_key_update(&hs, 0, out_buf.data(), &klen) != 1 ||
              !write_all(fd, out_buf.data(), klen)) {
            return 1;
          }
        }
        for (size_t i = 0; i < olen; i++) pt[i] ^= 0xffu;
        size_t slen = 0;
        if (bssl_tls13_app_send_record(&hs, pt.data(), olen, out_buf.data(), &slen) != 1 ||
            !write_all(fd, out_buf.data(), slen)) {
          return 1;
        }
      }
    }
  }
  return 0;
}

static int run_server(int fd, const ShimConfig &cfg) {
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
  if (ed25519_derive_pubkey_bytes(cred.priv_seed, 32, &dummy, 0, cred.pubkey, 32) != 1) {
    return 1;
  }
  cred.cert_der = cert_der.data();
  cred.cert_der_len = cert_der.size();

  lqbe::SSL_SERVER_CTX ctx{};
  std::vector<uint8_t> tr_buf(65536), work_buf(65536), out_buf(65536);
  if (bssl_tls13_server_init(&ctx, tr_buf.data(), tr_buf.size(),
                             work_buf.data(), work_buf.size(), &cred) != 1) {
    return 1;
  }
  fill_urand(ctx.hs.server_random, 32);
  fill_urand(ctx.hs.ecdhe_private, 32);

  std::vector<uint8_t> rec;
  while (ctx.srv_state != lqbe::BSSL_SRV_DONE) {
    int rr = recv_tls_record(fd, rec);
    if (rr <= 0) {
      std::fprintf(stderr, "EOF/read error during server handshake\n");
      return 1;
    }
    size_t olen = 0;
    int rc = bssl_tls13_server_step(&ctx, rec.data(), rec.size(), out_buf.data(), &olen);
    if (olen > 0 && !write_all(fd, out_buf.data(), olen)) return 1;
    if (rc < 0) {
      report_alert(rc);
      return 1;
    }
  }

  if (!cfg.shim_shuts_down) {
    std::vector<uint8_t> pt(32768);
    for (;;) {
      int rr = recv_tls_record(fd, rec);
      if (rr == -1) break;
      if (rr == 0) return 1;
      size_t olen = 0;
      int rc = bssl_tls13_app_recv_record(&ctx.hs, rec.data(), rec.size(), pt.data(), &olen);
      if (rc == 0) break;
      if (rc < 0) {
        report_alert(rc);
        return 1;
      }
      if (rc == 2 && olen > 0) {
        if (!write_all(fd, pt.data(), olen)) return 1;
        continue;
      }
      if (rc == 1 && olen > 0) {
        for (size_t i = 0; i < olen; i++) pt[i] ^= 0xffu;
        size_t slen = 0;
        if (bssl_tls13_app_send_record(&ctx.hs, pt.data(), olen, out_buf.data(), &slen) != 1 ||
            !write_all(fd, out_buf.data(), slen)) {
          return 1;
        }
      }
    }
  }
  return 0;
}

}  // namespace

int main(int argc, char **argv) {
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
  close(fd);
  return rc;
}
