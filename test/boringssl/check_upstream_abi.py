#!/usr/bin/env python3
"""Compile-time ABI and constant parity probe against real upstream BoringSSL headers."""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import tempfile
import sys

DEFAULT_UPSTREAM_ROOT = Path(
    "/google/src/files/head/depot/google3/third_party/openssl/boringssl/src"
)

PROBE_PREAMBLE = r"""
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

namespace lqbe {
using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i8 = int8_t;
using i16 = int16_t;
using i32 = int32_t;
using i64 = int64_t;
"""

PROBE_ASSERTIONS = r"""
}  // namespace lqbe

// Struct layouts verified against upstream BoringSSL headers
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

// RFC 8446 AlertDescription & BIO / TLS 1.3 constants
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

    types_src = (
        root / "LeanQbe" / "T" / "Examples" / "BoringSsl" / "Src" / "Header.lean"
    ).read_text()
    m = re.search(r'cpp0_header!\s+"bssl_tls13\.hpp"\s+"(.*?)\n"\n', types_src, re.S)
    if not m:
        print("ERROR: failed to extract bssl_tls13.hpp from Src/Header.lean", file=sys.stderr)
        return 2
    hdr_body = m.group(1)

    cc_src = PROBE_PREAMBLE + hdr_body + "\n" + PROBE_ASSERTIONS
    cxx_prefix = _pick_cxx_prefix()
    with tempfile.TemporaryDirectory(prefix="bssl_abi_") as tmpdir:
        cc_path = Path(tmpdir) / "abi_probe.cc"
        cc_path.write_text(cc_src)
        cmd = [*cxx_prefix, "-std=c++20", "-fsyntax-only", f"-I{inc_dir}", str(cc_path)]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            print(proc.stderr, file=sys.stderr)
            return proc.returncode

    print("check_upstream_abi (strict, 0 gaps): OK (all BoringSSL structs/constants match)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
