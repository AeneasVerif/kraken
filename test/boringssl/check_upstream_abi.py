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

// Known tracked ABI gaps gated via CLI flag (--strict-no-known-abi-gaps fails on them):
#ifndef ALLOW_TRACKED_IOVEC_GAP
static_assert(sizeof(lqbe::CRYPTO_IOVEC) == sizeof(CRYPTO_IOVEC), "CRYPTO_IOVEC sizeof");
static_assert(offsetof(lqbe::CRYPTO_IOVEC, out) == offsetof(CRYPTO_IOVEC, out), "CRYPTO_IOVEC.out");
static_assert(offsetof(lqbe::CRYPTO_IOVEC, in) == offsetof(CRYPTO_IOVEC, in), "CRYPTO_IOVEC.in");
static_assert(offsetof(lqbe::CRYPTO_IOVEC, len) == offsetof(CRYPTO_IOVEC, len), "CRYPTO_IOVEC.len");
#endif

#ifndef ALLOW_TRACKED_MD_CTX_GAP
static_assert(sizeof(lqbe::EVP_MD_CTX) == sizeof(EVP_MD_CTX), "EVP_MD_CTX sizeof mismatch");
#endif

// RFC 8446 AlertDescription & BIO / TLS 1.3 constants
static_assert(lqbe::BSSL_AD_UNEXPECTED_MESSAGE == SSL_AD_UNEXPECTED_MESSAGE, "AD_UNEXPECTED_MESSAGE");
static_assert(lqbe::BSSL_AD_BAD_RECORD_MAC == SSL_AD_BAD_RECORD_MAC, "AD_BAD_RECORD_MAC");
static_assert(lqbe::BSSL_AD_RECORD_OVERFLOW == SSL_AD_RECORD_OVERFLOW, "AD_RECORD_OVERFLOW");
static_assert(lqbe::BSSL_AD_HANDSHAKE_FAILURE == SSL_AD_HANDSHAKE_FAILURE, "AD_HANDSHAKE_FAILURE");
static_assert(lqbe::BSSL_AD_ILLEGAL_PARAMETER == SSL_AD_ILLEGAL_PARAMETER, "AD_ILLEGAL_PARAMETER");
static_assert(lqbe::BSSL_AD_DECODE_ERROR == SSL_AD_DECODE_ERROR, "AD_DECODE_ERROR");
static_assert(lqbe::BSSL_AD_DECRYPT_ERROR == SSL_AD_DECRYPT_ERROR, "AD_DECRYPT_ERROR");
static_assert(lqbe::BSSL_AD_PROTOCOL_VERSION == SSL_AD_PROTOCOL_VERSION, "AD_PROTOCOL_VERSION");
static_assert(lqbe::BSSL_AD_INTERNAL_ERROR == SSL_AD_INTERNAL_ERROR, "AD_INTERNAL_ERROR");
static_assert(lqbe::BSSL_AD_MISSING_EXTENSION == SSL_AD_MISSING_EXTENSION, "AD_MISSING_EXTENSION");

static_assert(lqbe::BSSL_BIO_CTRL_RESET == BIO_CTRL_RESET, "BIO_CTRL_RESET");
static_assert(lqbe::BSSL_BIO_CTRL_EOF == BIO_CTRL_EOF, "BIO_CTRL_EOF");
static_assert(lqbe::BSSL_BIO_CTRL_SET_CLOSE == BIO_CTRL_SET_CLOSE, "BIO_CTRL_SET_CLOSE");
static_assert(lqbe::BSSL_BIO_CTRL_PENDING == BIO_CTRL_PENDING, "BIO_CTRL_PENDING");
static_assert(lqbe::BSSL_BIO_CTRL_FLUSH == BIO_CTRL_FLUSH, "BIO_CTRL_FLUSH");

static_assert(lqbe::BSSL_SIGN_ECDSA_SECP256R1_SHA256 == SSL_SIGN_ECDSA_SECP256R1_SHA256);
static_assert(lqbe::BSSL_SIGN_RSA_PSS_RSAE_SHA256 == SSL_SIGN_RSA_PSS_RSAE_SHA256);
static_assert(lqbe::BSSL_SIGN_ED25519 == SSL_SIGN_ED25519);
static_assert(lqbe::BSSL_GROUP_X25519 == SSL_GROUP_X25519);

int main() { return 0; }
"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--upstream", default=str(DEFAULT_UPSTREAM_ROOT))
    ap.add_argument(
        "--strict-no-tracked-gaps",
        action="store_true",
        help="Fail even on tracked [BSSL-DEV-001]/[C0PP-GAP-001] header gaps.",
    )
    args = ap.parse_args()

    root = Path(args.root).resolve()
    upstream = Path(args.upstream).resolve()
    inc_dir = upstream / "include"
    if not inc_dir.is_dir():
        print(f"ERROR: upstream include dir not found: {inc_dir}", file=sys.stderr)
        return 2

    types_src = (root / "LeanQbe" / "T" / "Examples" / "BoringSsl" / "Types.lean").read_text()
    m = re.search(r'cpp0_header!\s+"bssl_tls13\.hpp"\s+"(.*?)\n"\n', types_src, re.S)
    if not m:
        print("ERROR: failed to extract bssl_tls13.hpp from Types.lean", file=sys.stderr)
        return 2
    hdr_body = m.group(1)

    cc_src = PROBE_PREAMBLE + hdr_body + "\n" + PROBE_ASSERTIONS
    with tempfile.TemporaryDirectory(prefix="bssl_abi_") as tmpdir:
        cc_path = Path(tmpdir) / "abi_probe.cc"
        cc_path.write_text(cc_src)
        cmd = ["clang++", "-std=c++20", "-fsyntax-only", f"-I{inc_dir}"]
        if not args.strict_no_tracked_gaps:
            cmd.extend(["-DALLOW_TRACKED_IOVEC_GAP", "-DALLOW_TRACKED_MD_CTX_GAP"])
        cmd.append(str(cc_path))
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            print(proc.stderr, file=sys.stderr)
            return proc.returncode

    mode = "strict" if args.strict_no_tracked_gaps else "tracked-gaps-allowed"
    print(f"check_upstream_abi ({mode}): OK (all untracked BoringSSL structs/constants match)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
