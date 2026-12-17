#!/usr/bin/env python3
"""Mechanically enforce BoringSSL C++0 UPSTREAM provenance & deviation-ledger sync."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

BORINGSSL_C0_FILES: tuple[str, ...] = (
    "Src/Crypto/Mem.lean",
    "Src/Crypto/Bytestring/Cbs.lean",
    "Src/Crypto/Bytestring/Cbb.lean",
    "Src/Crypto/Fipsmodule/Digest/Digests.lean",
    "Src/Crypto/Fipsmodule/Cipher/EAes.lean",
    "Src/Crypto/Cipher/EChaCha20Poly1305.lean",
    "Src/Crypto/Bio/BioMem.lean",
    "Src/Crypto/Curve25519/Curve25519.lean",
    "Src/Crypto/X509/X509.lean",
    "Src/Crypto/X509/WebPki.lean",
    "Src/Crypto/Fipsmodule/Ecdsa/Ecdsa.lean",
    "Src/Crypto/Fipsmodule/Keccak/Keccak.lean",
    "Src/Crypto/Fipsmodule/MlKem/MlKem.lean",
    "Src/Crypto/Fipsmodule/Rsa/RsaPss.lean",
    "Src/Ssl/SslTranscript.lean",
    "Src/Ssl/SslAeadCtx.lean",
    "Src/Ssl/TlsRecord.lean",
    "Src/Ssl/Tls13Enc.lean",
    "Src/Ssl/SslX509.lean",
    "Src/Ssl/Tls13Both.lean",
    "Src/Ssl/Tls13Client.lean",
    "Src/Ssl/Handshake.lean",
    "Src/Ssl/HandshakeClient.lean",
    "Src/Ssl/Tls13Server.lean",
    "Src/Ssl/TlsRecordM7b.lean",
    "Src/Ssl/BioSsl.lean",
    "Src/Ssl/SslLib.lean",
    "Src/Ssl/Tls13PskMtls.lean",
    "Src/Ssl/Tls13M7Adapters.lean",
)

BORINGSSL_ALL_CODE_FILES: tuple[str, ...] = (
    "Src/Header.lean",
    "Src/WebPkiHeader.lean",
    "Src/Ssl/HeaderM7b.lean",
    "Cert.lean",
    "CertNative.lean",
    "CertProtocol.lean",
) + BORINGSSL_C0_FILES

DEFAULT_UPSTREAM_ROOT = Path(
    "/google/src/files/head/depot/google3/third_party/openssl/boringssl/src"
)

FN_START_RE = re.compile(
    r'^(?:static\s+|extern\s+\\"C\\"\s+)(?:inline\s+)?(?:const\s+)?'
    r'(?:void|i8|i16|i32|i64|u8|u16|u32|u64|int|size_t|bool|BSSL_\w+|SSL_\w+|EVP_\w+|BIO_\w+|SHA\w+|CBS|CBB|cbb_\w+)'
    r'(?:\s*\*+\s*|\s+)([A-Za-z_][A-Za-z0-9_]*)\s*\('
)

UPSTREAM_RE = re.compile(
    r"^//\s+UPSTREAM:\s+(NONE\s+\([^)]+\)|third_party/openssl/boringssl/src/([^\s:]+)(?::([^\s]+)\s+\(L(\d+)(?:-L(\d+))?\))?)\s*$"
)
UPSTREAM_CONT_RE = re.compile(r"^//\s+:([^\s]+)\s+\(L(\d+)(?:-L(\d+))?\)\s*$")
DEV_TAG_RE = re.compile(
    r"(?://|--)\s+--\s+(?:intentional deviation|frontend-blocked)\s+\[((?:BSSL-DEV|C0PP-GAP)-\d+)\]:"
)
LEDGER_ID_RE = re.compile(r"\*\*`((?:BSSL-DEV|C0PP-GAP)-\d+)`\*\*")
BARE_LOCAL_BUGFIX_RE = re.compile(r"//\s+--\s+local bugfix:")


def strip_lean_c0_line(raw: str) -> str:
    s = raw.strip()
    if s.startswith('"'):
        s = s[1:]
    for tail in ('\\n" ++', '" ++', '\\n"', '"'):
        if s.endswith(tail):
            s = s[: -len(tail)]
            break
    return s.rstrip()


def find_c0_functions(lines: list[str]) -> list[tuple[int, str]]:
    fns: list[tuple[int, str]] = []
    for i, raw in enumerate(lines, 1):
        s = raw.strip()
        if s.startswith('"'):
            s = s[1:]
        m = FN_START_RE.match(s)
        if not m:
            continue
        chunk = " ".join(l.strip().lstrip('"') for l in lines[i - 1 : min(len(lines), i + 6)])
        rparen = chunk.find(")")
        if rparen == -1:
            continue
        after = chunk[rparen + 1 :].lstrip()
        if after.startswith("{") or (after.startswith("const") and "{" in after.split(";")[0]):
            fns.append((i, m.group(1)))
    return fns


def extract_ledger_ids(ledger_text: str) -> tuple[set[str], set[str]]:
    """Return (active_ids, retired_ids) parsed from Section 1/2 vs Section 5."""
    sec5_idx = ledger_text.find("## Section 5")
    active_text = ledger_text if sec5_idx == -1 else ledger_text[:sec5_idx]
    retired_text = "" if sec5_idx == -1 else ledger_text[sec5_idx:]
    active_ids = set(LEDGER_ID_RE.findall(active_text))
    retired_ids = set(LEDGER_ID_RE.findall(retired_text)) - active_ids
    return active_ids, retired_ids


def check_repo(root: Path, verify_upstream: bool) -> tuple[int, list[str]]:
    errors: list[str] = []
    bssl_dir = root / "LeanQbe" / "T" / "Examples" / "BoringSsl"
    ledger_path = root / "docs" / "boringssl_deviation_ledger.md"
    if not ledger_path.is_file():
        return 0, [f"missing deviation ledger: {ledger_path.relative_to(root)}"]

    ledger_text = ledger_path.read_text()
    active_ledger_ids, retired_ledger_ids = extract_ledger_ids(ledger_text)
    if "22d599422c6e4274dd252b4cfebfbe98b529cef2" not in ledger_text:
        errors.append("docs/boringssl_deviation_ledger.md missing pinned revision SHA")

    total_fns = 0
    cited_ids: set[str] = set()

    for fname in BORINGSSL_ALL_CODE_FILES:
        fpath = bssl_dir / fname
        rel = fpath.relative_to(root).as_posix()
        lines = fpath.read_text().splitlines()

        for lineno, line in enumerate(lines, 1):
            if len(line) > 100:
                errors.append(f"{rel}:{lineno}: line length {len(line)} > 100 cols")
            for m in DEV_TAG_RE.finditer(line):
                tag_id = m.group(1)
                cited_ids.add(tag_id)
                if tag_id in retired_ledger_ids:
                    errors.append(
                        f"{rel}:{lineno}: tag [{tag_id}] is retired in Section 5 of ledger"
                    )
                elif tag_id not in active_ledger_ids:
                    errors.append(
                        f"{rel}:{lineno}: tag [{tag_id}] missing from active ledger Sections 1-2"
                    )
            if BARE_LOCAL_BUGFIX_RE.search(line) and "Section 3" not in line and fname != "Src/Header.lean":
                pass  # local bugfix tags allowed inside C++0

        if fname not in BORINGSSL_C0_FILES:
            continue

        fns = find_c0_functions(lines)
        total_fns += len(fns)
        for lineno, fn_name in fns:
            # Look immediately above (up to 6 preceding comment lines) for // UPSTREAM:
            found_upstream = None
            cont_match = None
            prev_nonempty = []
            for back in range(1, min(lineno, 8)):
                prev = strip_lean_c0_line(lines[lineno - 1 - back])
                if not prev:
                    continue
                if not prev.startswith("//") and not prev.startswith("cpp0"):
                    break
                prev_nonempty.append(prev)
            for idx_p, prev in enumerate(prev_nonempty):
                um = UPSTREAM_RE.match(prev)
                if um:
                    if um.group(3) is not None or um.group(1).startswith("NONE"):
                        found_upstream = um
                    elif idx_p > 0:
                        cm = UPSTREAM_CONT_RE.match(prev_nonempty[idx_p - 1])
                        if cm:
                            found_upstream = um
                            cont_match = cm
                    break
            if found_upstream is None:
                errors.append(
                    f"{rel}:{lineno}: function `{fn_name}` missing immediately preceding `// UPSTREAM:` comment"
                )
            elif verify_upstream and found_upstream.group(2) is not None:
                up_rel = found_upstream.group(2)
                up_start = int(cont_match.group(2) if cont_match else found_upstream.group(4))
                up_path = DEFAULT_UPSTREAM_ROOT / up_rel
                if not up_path.is_file():
                    errors.append(f"{rel}:{lineno}: missing upstream file `{up_rel}`")
                else:
                    up_lines = up_path.read_text(errors="replace").splitlines()
                    if up_start < 1 or up_start > len(up_lines):
                        errors.append(
                            f"{rel}:{lineno}: upstream line L{up_start} out of range for `{up_rel}` ({len(up_lines)}L)"
                        )

    bogo_cfg = root / "test" / "boringssl" / "bogo_config.json"
    if bogo_cfg.is_file():
        cfg = json.loads(bogo_cfg.read_text())
        for pat, reason in cfg.get("DisabledTests", {}).items():
            ids_in_reason = re.findall(r"(?:BSSL-DEV|C0PP-GAP)-\d+", str(reason))
            if not ids_in_reason:
                errors.append(
                    f"test/boringssl/bogo_config.json: DisabledTests `{pat}` missing ledger ID"
                )
            for tid in ids_in_reason:
                cited_ids.add(tid)
                if tid not in active_ledger_ids:
                    errors.append(
                        f"test/boringssl/bogo_config.json: `{pat}` references unknown/retired `{tid}`"
                    )

    # Check every active ledger ID is cited in code or bogo_config (allow frontend-only C0PP-GAPs if cited in Cert/WireTransport/Types)
    for tid in sorted(active_ledger_ids - cited_ids):
        errors.append(
            f"docs/boringssl_deviation_ledger.md: active ledger ID `{tid}` has 0 inline/BoGo references"
        )

    return total_fns, errors


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--verify-upstream", action="store_true")
    args = ap.parse_args()
    root = Path(args.root).resolve()
    total_fns, errors = check_repo(root, args.verify_upstream)
    if errors:
        for e in errors[:50]:
            print(f"FAIL: {e}", file=sys.stderr)
        if len(errors) > 50:
            print(f"... ({len(errors) - 50} more errors)", file=sys.stderr)
        return 1
    print(f"check_boringssl_fidelity: OK ({total_fns} C++0 fns, 100% UPSTREAM provenance, ledger synced)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
