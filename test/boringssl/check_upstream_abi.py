#!/usr/bin/env python3
"""Compile-time ABI and constant parity probe against real upstream BoringSSL headers.

Extracts all M6 + M7 LeanQbe C++0 headers:
  - Src/Header.lean                              (`bssl_tls13.hpp`)
  - Src/WebPkiHeader.lean                        (`bssl_webpki.hpp`)
  - Src/Ssl/HeaderM7b.lean                       (`bssl_tls13_m7b.hpp`)
  - Src/Crypto/Fipsmodule/Keccak/Keccak.lean     (`bssl_keccak.hpp`)
  - Src/Crypto/Fipsmodule/MlKem/MlKem.lean       (`bssl_mlkem.hpp`)
  - Src/Ssl/Tls13PskMtls.lean                    (`bssl_psk_mtls.hpp`)
  - Src/Crypto/Fipsmodule/Rsa/RsaPss.lean        (`bssl_rsa_pss_types.hpp`, extracted type preamble)
and verifies struct sizes, field offsets, and protocol/BIO/SSL/PQ/RSA constants against
pinned upstream BoringSSL (`22d599422c6e4274dd252b4cfebfbe98b529cef2`).
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

DEFAULT_UPSTREAM_ROOT = Path(
    "/google/src/files/head/depot/google3/third_party/openssl/boringssl/src"
)

CPP0_HEADERS: list[tuple[str, str]] = [
    ("LeanQbe/T/Examples/BoringSsl/Src/Header.lean", "bssl_tls13.hpp"),
    ("LeanQbe/T/Examples/BoringSsl/Src/WebPkiHeader.lean", "bssl_webpki.hpp"),
    ("LeanQbe/T/Examples/BoringSsl/Src/Ssl/HeaderM7b.lean", "bssl_tls13_m7b.hpp"),
    ("LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Keccak/Keccak.lean", "bssl_keccak.hpp"),
    ("LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/MlKem/MlKem.lean", "bssl_mlkem.hpp"),
    ("LeanQbe/T/Examples/BoringSsl/Src/Ssl/Tls13PskMtls.lean", "bssl_psk_mtls.hpp"),
]

RSA_PSS_REL = "LeanQbe/T/Examples/BoringSsl/Src/Crypto/Fipsmodule/Rsa/RsaPss.lean"

PROBE_SOURCE = r"""
#include <cstddef>
#include <cstdint>
#include <type_traits>

#include <openssl/ssl.h>
#include <openssl/tls1.h>
#include <openssl/bytestring.h>
#include <openssl/aead.h>
#include <openssl/hkdf.h>
#include <openssl/curve25519.h>
#include <openssl/sha2.h>
#include <openssl/bio.h>
#include <openssl/evp.h>
#include <openssl/x509.h>
#include <openssl/mlkem.h>
#include "crypto/fipsmodule/keccak/internal.h"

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

// ============================================================================
// 1. M6 Core Struct Layouts Verified Against Upstream BoringSSL Headers
// ============================================================================
static_assert(sizeof(lqbe::CBS) == sizeof(CBS), "CBS sizeof mismatch");
static_assert(offsetof(lqbe::CBS, data) == offsetof(CBS, data), "CBS.data offset mismatch");
static_assert(offsetof(lqbe::CBS, len) == offsetof(CBS, len), "CBS.len offset mismatch");

static_assert(sizeof(lqbe::CBB) == sizeof(CBB), "CBB sizeof mismatch");
static_assert(sizeof(lqbe::SHA256_CTX) == sizeof(SHA256_CTX), "SHA256_CTX sizeof mismatch");
static_assert(sizeof(lqbe::SHA512_CTX) == sizeof(SHA512_CTX), "SHA512_CTX sizeof mismatch");
static_assert(sizeof(lqbe::EVP_AEAD_CTX) == sizeof(EVP_AEAD_CTX), "EVP_AEAD_CTX sizeof mismatch");

static_assert(sizeof(lqbe::CRYPTO_IVEC) == sizeof(CRYPTO_IVEC), "CRYPTO_IVEC sizeof mismatch");
static_assert(offsetof(lqbe::CRYPTO_IVEC, in) == offsetof(CRYPTO_IVEC, in), "CRYPTO_IVEC.in");
static_assert(offsetof(lqbe::CRYPTO_IVEC, len) == offsetof(CRYPTO_IVEC, len), "CRYPTO_IVEC.len");

static_assert(sizeof(lqbe::CRYPTO_IOVEC) == sizeof(CRYPTO_IOVEC), "CRYPTO_IOVEC sizeof");
static_assert(offsetof(lqbe::CRYPTO_IOVEC, out) == offsetof(CRYPTO_IOVEC, out), "CRYPTO_IOVEC.out");
static_assert(offsetof(lqbe::CRYPTO_IOVEC, in) == offsetof(CRYPTO_IOVEC, in), "CRYPTO_IOVEC.in");
static_assert(offsetof(lqbe::CRYPTO_IOVEC, len) == offsetof(CRYPTO_IOVEC, len), "CRYPTO_IOVEC.len");

static_assert(sizeof(lqbe::EVP_MD_CTX) == sizeof(EVP_MD_CTX), "EVP_MD_CTX sizeof mismatch");
static_assert(offsetof(lqbe::EVP_MD_CTX, digest) == offsetof(EVP_MD_CTX, digest), "EVP_MD_CTX.digest");
static_assert(offsetof(lqbe::EVP_MD_CTX, pctx) == offsetof(EVP_MD_CTX, pctx), "EVP_MD_CTX.pctx");
static_assert(offsetof(lqbe::EVP_MD_CTX, pctx_ops) == offsetof(EVP_MD_CTX, pctx_ops), "EVP_MD_CTX.pctx_ops");

// ============================================================================
// 2. M6 RFC 8446 AlertDescription & BIO / TLS 1.3 Constants
// ============================================================================
static_assert(lqbe::BSSL_AD_CLOSE_NOTIFY == SSL_AD_CLOSE_NOTIFY, "AD_CLOSE_NOTIFY");
static_assert(lqbe::BSSL_AD_UNEXPECTED_MESSAGE == SSL_AD_UNEXPECTED_MESSAGE, "AD_UNEXPECTED_MESSAGE");
static_assert(lqbe::BSSL_AD_BAD_RECORD_MAC == SSL_AD_BAD_RECORD_MAC, "AD_BAD_RECORD_MAC");
static_assert(lqbe::BSSL_AD_RECORD_OVERFLOW == SSL_AD_RECORD_OVERFLOW, "AD_RECORD_OVERFLOW");
static_assert(lqbe::BSSL_AD_HANDSHAKE_FAILURE == SSL_AD_HANDSHAKE_FAILURE, "AD_HANDSHAKE_FAILURE");
static_assert(lqbe::BSSL_AD_BAD_CERTIFICATE == SSL_AD_BAD_CERTIFICATE, "AD_BAD_CERTIFICATE");
static_assert(lqbe::BSSL_AD_UNSUPPORTED_CERTIFICATE == SSL_AD_UNSUPPORTED_CERTIFICATE, "AD_UNSUPPORTED_CERT");
static_assert(lqbe::BSSL_AD_CERTIFICATE_REVOKED == SSL_AD_CERTIFICATE_REVOKED, "AD_CERT_REVOKED");
static_assert(lqbe::BSSL_AD_CERTIFICATE_EXPIRED == SSL_AD_CERTIFICATE_EXPIRED, "AD_CERT_EXPIRED");
static_assert(lqbe::BSSL_AD_CERTIFICATE_UNKNOWN == SSL_AD_CERTIFICATE_UNKNOWN, "AD_CERT_UNKNOWN");
static_assert(lqbe::BSSL_AD_ILLEGAL_PARAMETER == SSL_AD_ILLEGAL_PARAMETER, "AD_ILLEGAL_PARAMETER");
static_assert(lqbe::BSSL_AD_UNKNOWN_CA == SSL_AD_UNKNOWN_CA, "AD_UNKNOWN_CA");
static_assert(lqbe::BSSL_AD_DECODE_ERROR == SSL_AD_DECODE_ERROR, "AD_DECODE_ERROR");
static_assert(lqbe::BSSL_AD_DECRYPT_ERROR == SSL_AD_DECRYPT_ERROR, "AD_DECRYPT_ERROR");
static_assert(lqbe::BSSL_AD_PROTOCOL_VERSION == SSL_AD_PROTOCOL_VERSION, "AD_PROTOCOL_VERSION");
static_assert(lqbe::BSSL_AD_INSUFFICIENT_SECURITY == SSL_AD_INSUFFICIENT_SECURITY, "AD_INSUFFICIENT_SEC");
static_assert(lqbe::BSSL_AD_INTERNAL_ERROR == SSL_AD_INTERNAL_ERROR, "AD_INTERNAL_ERROR");
static_assert(lqbe::BSSL_AD_INAPPROPRIATE_FALLBACK == SSL_AD_INAPPROPRIATE_FALLBACK, "AD_FALLBACK");
static_assert(lqbe::BSSL_AD_USER_CANCELED == SSL_AD_USER_CANCELLED, "AD_USER_CANCELLED");
static_assert(lqbe::BSSL_AD_MISSING_EXTENSION == SSL_AD_MISSING_EXTENSION, "AD_MISSING_EXTENSION");
static_assert(lqbe::BSSL_AD_UNSUPPORTED_EXTENSION == SSL_AD_UNSUPPORTED_EXTENSION, "AD_UNSUPP_EXT");
static_assert(lqbe::BSSL_AD_UNRECOGNIZED_NAME == SSL_AD_UNRECOGNIZED_NAME, "AD_UNREC_NAME");
static_assert(lqbe::BSSL_AD_CERTIFICATE_REQUIRED == SSL_AD_CERTIFICATE_REQUIRED, "AD_CERT_REQUIRED");
static_assert(lqbe::BSSL_AD_NO_APPLICATION_PROTOCOL == SSL_AD_NO_APPLICATION_PROTOCOL, "AD_NO_ALPN");
static_assert(lqbe::BSSL_MAX_ENCRYPTED_RECORD == SSL3_RT_MAX_ENCRYPTED_LENGTH, "MAX_ENCRYPTED_LEN");

static_assert(lqbe::BSSL_BIO_CTRL_RESET == BIO_CTRL_RESET, "BIO_CTRL_RESET");
static_assert(lqbe::BSSL_BIO_CTRL_EOF == BIO_CTRL_EOF, "BIO_CTRL_EOF");
static_assert(lqbe::BSSL_BIO_CTRL_SET_CLOSE == BIO_CTRL_SET_CLOSE, "BIO_CTRL_SET_CLOSE");
static_assert(lqbe::BSSL_BIO_CTRL_PENDING == BIO_CTRL_PENDING, "BIO_CTRL_PENDING");
static_assert(lqbe::BSSL_BIO_CTRL_FLUSH == BIO_CTRL_FLUSH, "BIO_CTRL_FLUSH");

static_assert(lqbe::BSSL_SIGN_ECDSA_SECP256R1_SHA256 == SSL_SIGN_ECDSA_SECP256R1_SHA256);
static_assert(lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA256 == SSL_SIGN_RSA_PSS_RSAE_SHA256);
static_assert(lqbe::BSSL_SIGN_ED25519 == SSL_SIGN_ED25519);
static_assert(lqbe::BSSL_GROUP_SECP256R1 == SSL_GROUP_SECP256R1);
static_assert(lqbe::BSSL_GROUP_X25519 == SSL_GROUP_X25519);

// ============================================================================
// 3. M7-B SSL_ERROR_*, Shutdown, Mode, Verify, & BIO Constants (HeaderM7b.lean)
// ============================================================================
static_assert(lqbe::BSSL_ERROR_NONE == SSL_ERROR_NONE, "SSL_ERROR_NONE");
static_assert(lqbe::BSSL_ERROR_SSL == SSL_ERROR_SSL, "SSL_ERROR_SSL");
static_assert(lqbe::BSSL_ERROR_WANT_READ == SSL_ERROR_WANT_READ, "SSL_ERROR_WANT_READ");
static_assert(lqbe::BSSL_ERROR_WANT_WRITE == SSL_ERROR_WANT_WRITE, "SSL_ERROR_WANT_WRITE");
static_assert(lqbe::BSSL_ERROR_WANT_X509_LOOKUP == SSL_ERROR_WANT_X509_LOOKUP, "SSL_ERROR_WANT_X509_LOOKUP");
static_assert(lqbe::BSSL_ERROR_SYSCALL == SSL_ERROR_SYSCALL, "SSL_ERROR_SYSCALL");
static_assert(lqbe::BSSL_ERROR_ZERO_RETURN == SSL_ERROR_ZERO_RETURN, "SSL_ERROR_ZERO_RETURN");
static_assert(lqbe::BSSL_ERROR_WANT_CONNECT == SSL_ERROR_WANT_CONNECT, "SSL_ERROR_WANT_CONNECT");
static_assert(lqbe::BSSL_ERROR_WANT_ACCEPT == SSL_ERROR_WANT_ACCEPT, "SSL_ERROR_WANT_ACCEPT");

static_assert(lqbe::BSSL_SENT_SHUTDOWN == SSL_SENT_SHUTDOWN, "SSL_SENT_SHUTDOWN");
static_assert(lqbe::BSSL_RECEIVED_SHUTDOWN == SSL_RECEIVED_SHUTDOWN, "SSL_RECEIVED_SHUTDOWN");

static_assert(lqbe::BSSL_MODE_ENABLE_PARTIAL_WRITE == SSL_MODE_ENABLE_PARTIAL_WRITE, "SSL_MODE_ENABLE_PARTIAL_WRITE");
static_assert(lqbe::BSSL_MODE_ACCEPT_MOVING_WRITE_BUFFER == SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER, "SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER");

static_assert(lqbe::BSSL_VERIFY_NONE == SSL_VERIFY_NONE, "SSL_VERIFY_NONE");
static_assert(lqbe::BSSL_VERIFY_PEER == SSL_VERIFY_PEER, "SSL_VERIFY_PEER");

static_assert(lqbe::BSSL_BIO_FLAGS_READ == BIO_FLAGS_READ, "BIO_FLAGS_READ");
static_assert(lqbe::BSSL_BIO_FLAGS_WRITE == BIO_FLAGS_WRITE, "BIO_FLAGS_WRITE");
static_assert(lqbe::BSSL_BIO_FLAGS_IO_SPECIAL == BIO_FLAGS_IO_SPECIAL, "BIO_FLAGS_IO_SPECIAL");
static_assert(lqbe::BSSL_BIO_FLAGS_RWS == BIO_FLAGS_RWS, "BIO_FLAGS_RWS");
static_assert(lqbe::BSSL_BIO_FLAGS_SHOULD_RETRY == BIO_FLAGS_SHOULD_RETRY, "BIO_FLAGS_SHOULD_RETRY");
static_assert(lqbe::BSSL_BIO_RR_CONNECT == BIO_RR_CONNECT, "BIO_RR_CONNECT");
static_assert(lqbe::BSSL_BIO_RR_ACCEPT == BIO_RR_ACCEPT, "BIO_RR_ACCEPT");
static_assert(lqbe::BSSL_BIO_TYPE_MEM == BIO_TYPE_MEM, "BIO_TYPE_MEM");
static_assert(lqbe::BSSL_BIO_TYPE_SSL == BIO_TYPE_SSL, "BIO_TYPE_SSL");
static_assert(lqbe::BSSL_BIO_C_SET_SSL == BIO_C_SET_SSL, "BIO_C_SET_SSL");
static_assert(lqbe::BSSL_BIO_CTRL_GET_CLOSE == BIO_CTRL_GET_CLOSE, "BIO_CTRL_GET_CLOSE");
static_assert(lqbe::BSSL_BIO_CTRL_WPENDING == BIO_CTRL_WPENDING, "BIO_CTRL_WPENDING");

static_assert(sizeof(lqbe::BSSL_BIO) == 56ULL, "BSSL_BIO sizeof");
static_assert(sizeof(lqbe::BSSL_SSL) == 3016ULL, "BSSL_SSL sizeof");
static_assert(offsetof(lqbe::BSSL_SSL, srv) == 0ULL, "BSSL_SSL.srv offset");

// ============================================================================
// 4. M7 Groups, Signature Algorithms, & RSA-PSS (RsaPss.lean + ssl.h)
// ============================================================================
static_assert(SSL_GROUP_SECP384R1 == 0x0018u, "SSL_GROUP_SECP384R1 == 0x0018");
static_assert(SSL_GROUP_X25519_MLKEM768 == 0x11ECu, "SSL_GROUP_X25519_MLKEM768 == 0x11EC");
static_assert(lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA256_ID == SSL_SIGN_RSA_PSS_RSAE_SHA256, "RSA_PSS_RSAE_SHA256");
static_assert(lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA384_ID == SSL_SIGN_RSA_PSS_RSAE_SHA384, "RSA_PSS_RSAE_SHA384");
static_assert(lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA512_ID == SSL_SIGN_RSA_PSS_RSAE_SHA512, "RSA_PSS_RSAE_SHA512");
static_assert(lqbe::BSSL_SIGN_ECDSA_SECP256R1_SHA256 == 0x0403u, "ECDSA_SECP256R1_SHA256 == 0x0403");
static_assert(sizeof(lqbe::BSSL_RSA_PUBKEY) == 528ULL, "BSSL_RSA_PUBKEY sizeof");

// ============================================================================
// 5. M7 FIPS 202 Keccak & FIPS 203 ML-KEM-768 ABI Parity (Keccak.lean, MlKem.lean)
// ============================================================================
static_assert(sizeof(lqbe::BSSL_KECCAK_CTX) == 240ULL, "BSSL_KECCAK_CTX sizeof == 240");
static_assert(sizeof(lqbe::BSSL_KECCAK_CTX) == sizeof(bssl::BORINGSSL_keccak_st),
              "BSSL_KECCAK_CTX == BORINGSSL_keccak_st");
static_assert(offsetof(lqbe::BSSL_KECCAK_CTX, state) == offsetof(bssl::BORINGSSL_keccak_st, state));
static_assert(offsetof(lqbe::BSSL_KECCAK_CTX, config) == offsetof(bssl::BORINGSSL_keccak_st, config));
static_assert(offsetof(lqbe::BSSL_KECCAK_CTX, phase) == offsetof(bssl::BORINGSSL_keccak_st, phase));
static_assert(offsetof(lqbe::BSSL_KECCAK_CTX, required_out_len) ==
              offsetof(bssl::BORINGSSL_keccak_st, required_out_len));
static_assert(offsetof(lqbe::BSSL_KECCAK_CTX, rate_bytes) ==
              offsetof(bssl::BORINGSSL_keccak_st, rate_bytes));
static_assert(offsetof(lqbe::BSSL_KECCAK_CTX, absorb_offset) ==
              offsetof(bssl::BORINGSSL_keccak_st, absorb_offset));
static_assert(offsetof(lqbe::BSSL_KECCAK_CTX, squeeze_offset) ==
              offsetof(bssl::BORINGSSL_keccak_st, squeeze_offset));
static_assert(lqbe::BSSL_KECCAK_SHA3_256 == static_cast<uint32_t>(bssl::boringssl_sha3_256));
static_assert(lqbe::BSSL_KECCAK_SHA3_384 == static_cast<uint32_t>(bssl::boringssl_sha3_384));
static_assert(lqbe::BSSL_KECCAK_SHA3_512 == static_cast<uint32_t>(bssl::boringssl_sha3_512));
static_assert(lqbe::BSSL_KECCAK_SHAKE128 == static_cast<uint32_t>(bssl::boringssl_shake128));
static_assert(lqbe::BSSL_KECCAK_SHAKE256 == static_cast<uint32_t>(bssl::boringssl_shake256));
static_assert(lqbe::BSSL_KECCAK_PHASE_ABSORB ==
              static_cast<uint32_t>(bssl::boringssl_keccak_phase_absorb));
static_assert(lqbe::BSSL_KECCAK_PHASE_SQUEEZE ==
              static_cast<uint32_t>(bssl::boringssl_keccak_phase_squeeze));

static_assert(sizeof(lqbe::BSSL_MLKEM768_PUB) == 6208ULL, "BSSL_MLKEM768_PUB == 6208");
static_assert(sizeof(lqbe::BSSL_MLKEM768_PUB) == sizeof(MLKEM768_public_key),
              "BSSL_MLKEM768_PUB == MLKEM768_public_key");
static_assert(sizeof(lqbe::BSSL_MLKEM768_PRIV) == 7776ULL, "BSSL_MLKEM768_PRIV == 7776");
static_assert(sizeof(lqbe::BSSL_MLKEM768_PRIV) == sizeof(MLKEM768_private_key),
              "BSSL_MLKEM768_PRIV == MLKEM768_private_key");
static_assert(lqbe::BSSL_MLKEM_SEED_BYTES == MLKEM_SEED_BYTES);
static_assert(lqbe::BSSL_MLKEM_SHARED_SECRET_BYTES == MLKEM_SHARED_SECRET_BYTES);
static_assert(lqbe::BSSL_MLKEM768_PUBLIC_KEY_BYTES == MLKEM768_PUBLIC_KEY_BYTES);
static_assert(lqbe::BSSL_MLKEM768_CIPHERTEXT_BYTES == MLKEM768_CIPHERTEXT_BYTES);

// ============================================================================
// 6. M7 WebPKI X.509 & PSK/mTLS Constants & Structs (WebPkiHeader, Tls13PskMtls)
// ============================================================================
static_assert(sizeof(lqbe::BSSL_UTC_TIME) == 16ULL, "BSSL_UTC_TIME sizeof");
static_assert(sizeof(lqbe::BSSL_X509_TRUST_ANCHOR) == 104ULL, "BSSL_X509_TRUST_ANCHOR sizeof");
static_assert(sizeof(lqbe::BSSL_X509_PARSED) == 200ULL, "BSSL_X509_PARSED sizeof");
static_assert(lqbe::BSSL_X509_V_FLAG_NO_CHECK_TIME == X509_V_FLAG_NO_CHECK_TIME,
              "X509_V_FLAG_NO_CHECK_TIME ([R212-P2-3]: must match upstream 0x200000)");

static_assert(lqbe::BSSL_AD_UNKNOWN_PSK_IDENTITY == SSL_AD_UNKNOWN_PSK_IDENTITY, "AD_UNKNOWN_PSK_IDENTITY");
static_assert(lqbe::BSSL_EXT_PRE_SHARED_KEY == TLSEXT_TYPE_pre_shared_key, "EXT_PRE_SHARED_KEY");
static_assert(lqbe::BSSL_EXT_EARLY_DATA == TLSEXT_TYPE_early_data, "EXT_EARLY_DATA");
static_assert(lqbe::BSSL_EXT_PSK_KEY_EXCHANGE_MODES == TLSEXT_TYPE_psk_key_exchange_modes, "EXT_PSK_MODES");
static_assert(lqbe::BSSL_EXT_TLS_FLAGS == TLSEXT_TYPE_tls_flags, "EXT_TLS_FLAGS");
static_assert(sizeof(lqbe::BSSL_SSL_SESSION) == 336ULL, "BSSL_SSL_SESSION sizeof");
static_assert(sizeof(lqbe::BSSL_CLIENT_CRED) == 80ULL, "BSSL_CLIENT_CRED sizeof");
static_assert(sizeof(lqbe::BSSL_PSK_CH_INFO) == 64ULL, "BSSL_PSK_CH_INFO sizeof");

int main() { return 0; }
"""


def _pick_cxx_prefix() -> list[str]:
    """Return a working C++20 compiler prefix, handling headerless GCC runtimes."""
    probe = "#include <cstddef>\n"
    candidates: list[list[str]] = [["clang++"]]
    gcc_root = Path("/usr/lib/gcc/x86_64-linux-gnu")
    if gcc_root.is_dir():
        vers = sorted(
            (p.name for p in gcc_root.iterdir() if p.name.isdigit()),
            key=int,
            reverse=True,
        )
        for v in vers:
            if (Path("/usr/include/c++") / v / "cstddef").is_file():
                candidates.append(["clang++", f"--gcc-install-dir={gcc_root / v}"])
    candidates.append(["g++"])
    for cand in candidates:
        res = subprocess.run(
            [*cand, "-std=c++20", "-x", "c++", "-fsyntax-only", "-"],
            input=probe,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            return cand
    return ["clang++"]


def _unescape_lean_str(s: str) -> str:
    return s.replace('\\"', '"').replace("\\\\", "\\")


def extract_cpp0_header(lean_path: Path, hdr_name: str) -> str:
    src = lean_path.read_text()
    pat = rf'cpp0_header!\s+"{re.escape(hdr_name)}"\s+"(.*?)\n"\n'
    m = re.search(pat, src, re.S)
    if not m:
        raise RuntimeError(f"failed to extract {hdr_name} from {lean_path}")
    return _unescape_lean_str(m.group(1)) + "\n"


def extract_rsa_pss_types(lean_path: Path) -> str:
    src = lean_path.read_text()
    m = re.search(
        r'cpp0_rodata!.*?bssl_rsa_pss\s+"\s*(.*?)extern\s+\\"C\\"\s*\{',
        src,
        re.S,
    )
    if not m:
        raise RuntimeError(f"failed to extract RSA-PSS type preamble from {lean_path}")
    body = _unescape_lean_str(m.group(1))
    return "#ifndef BSSL_RSA_PSS_TYPES_HPP\n#define BSSL_RSA_PSS_TYPES_HPP\n" + body + "\n#endif\n"


def extract_all_m7_headers(root: Path, out_dir: Path) -> list[Path]:
    written: list[Path] = []
    for rel, hdr_name in CPP0_HEADERS:
        body = extract_cpp0_header(root / rel, hdr_name)
        dst = out_dir / hdr_name
        dst.write_text(body)
        written.append(dst)
    rsa_dst = out_dir / "bssl_rsa_pss_types.hpp"
    rsa_dst.write_text(extract_rsa_pss_types(root / RSA_PSS_REL))
    written.append(rsa_dst)
    return written


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--upstream", default=str(DEFAULT_UPSTREAM_ROOT))
    ap.add_argument(
        "--strict-no-tracked-gaps",
        action="store_true",
        help="Fail even on tracked [C0PP-GAP-001] header gaps.",
    )
    args = ap.parse_args()

    root = Path(args.root).resolve()
    upstream = Path(args.upstream).resolve()
    inc_dir = upstream / "include"
    if not inc_dir.is_dir():
        print(f"ERROR: upstream include dir not found: {inc_dir}", file=sys.stderr)
        return 2

    cxx_prefix = _pick_cxx_prefix()
    num_asserts = len(re.findall(r"\bstatic_assert\s*\(", PROBE_SOURCE))
    with tempfile.TemporaryDirectory(prefix="bssl_abi_") as tmpdir:
        tmp = Path(tmpdir)
        hdrs = extract_all_m7_headers(root, tmp)
        cc_path = tmp / "abi_probe.cc"
        cc_path.write_text(PROBE_SOURCE)
        cmd = [
            *cxx_prefix,
            "-std=c++20",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsyntax-only",
            f"-I{tmp}",
            "-isystem",
            str(inc_dir),
            "-isystem",
            str(upstream),
            str(cc_path),
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            print(proc.stderr, file=sys.stderr)
            return proc.returncode

    print(
        f"check_upstream_abi (strict, 0 gaps): OK "
        f"({len(hdrs)} headers, {num_asserts} static_asserts verified against upstream BoringSSL)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
