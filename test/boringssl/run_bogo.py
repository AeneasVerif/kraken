#!/usr/bin/env python3
"""Build bogo_shim against LeanQbe-compiled BoringSSL X64 ELF and run upstream BoGo."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

G3_ROOT = Path("/google/src/files/head/depot/google3")
BSSL_SRC = G3_ROOT / "third_party" / "openssl" / "boringssl" / "src"
FULLMOD_OLEAN_REL = (
    Path(".lake")
    / "build"
    / "lib"
    / "lean"
    / "LeanQbe"
    / "T"
    / "Examples"
    / "BoringSsl"
    / "Src"
    / "Full.olean"
)

GO_PACKAGES = [
    ("third_party/openssl/boringssl/src/ssl/test/runner", "ssl/test/runner"),
    ("third_party/openssl/boringssl/src/ssl/test/runner/hpke", "ssl/test/runner/hpke"),
    (
        "third_party/openssl/boringssl/src/ssl/test/runner/spake2plus",
        "ssl/test/runner/spake2plus",
    ),
    ("third_party/openssl/boringssl/src/util/testresult", "util/testresult"),
    ("third_party/golang/go_crypto/chacha20", "golang.org/x/crypto/chacha20"),
    (
        "third_party/golang/go_crypto/chacha20poly1305",
        "golang.org/x/crypto/chacha20poly1305",
    ),
    ("third_party/golang/go_crypto/cryptobyte", "golang.org/x/crypto/cryptobyte"),
    (
        "third_party/golang/go_crypto/cryptobyte/asn1",
        "golang.org/x/crypto/cryptobyte/asn1",
    ),
    ("third_party/golang/go_crypto/curve25519", "golang.org/x/crypto/curve25519"),
    (
        "third_party/golang/go_crypto/curve25519/internal/field",
        "golang.org/x/crypto/curve25519/internal/field",
    ),
    ("third_party/golang/go_crypto/hkdf", "golang.org/x/crypto/hkdf"),
    ("third_party/golang/go_crypto/pbkdf2", "golang.org/x/crypto/pbkdf2"),
    ("third_party/golang/go_crypto/poly1305", "golang.org/x/crypto/poly1305"),
    ("third_party/golang/go_crypto/scrypt", "golang.org/x/crypto/scrypt"),
    ("third_party/golang/go_crypto/sha3", "golang.org/x/crypto/sha3"),
    (
        "third_party/golang/go_crypto/internal/alias",
        "golang.org/x/crypto/internal/alias",
    ),
    (
        "third_party/golang/go_crypto/internal/poly1305",
        "golang.org/x/crypto/internal/poly1305",
    ),
    ("third_party/golang/go_term", "golang.org/x/term"),
    ("third_party/golang/go_sys/cpu", "golang.org/x/sys/cpu"),
    ("third_party/golang/go_sys/unix", "golang.org/x/sys/unix"),
]


def _rewrite_go_imports(txt: str) -> str:
    txt = txt.replace(
        '"google3/third_party/openssl/boringssl/src/ssl/test/runner/hpke/hpke"',
        '"bogo_local/ssl/test/runner/hpke"',
    )
    txt = txt.replace(
        '"google3/third_party/openssl/boringssl/src/ssl/test/runner/spake2plus/spake2plus"',
        '"bogo_local/ssl/test/runner/spake2plus"',
    )
    txt = txt.replace(
        '"google3/third_party/openssl/boringssl/src/util/testresult/testresult"',
        '"bogo_local/util/testresult"',
    )
    txt = re.sub(
        r'"google3/third_party/golang/go_crypto/([^"]+)/[^"/]+"',
        r'"bogo_local/golang.org/x/crypto/\1"',
        txt,
    )
    txt = txt.replace(
        '"google3/third_party/golang/go_term/term"',
        '"bogo_local/golang.org/x/term"',
    )
    txt = re.sub(
        r'"google3/third_party/golang/go_sys/([^"]+)/[^"/]+"',
        r'"bogo_local/golang.org/x/sys/\1"',
        txt,
    )
    return re.sub(r'"google3/go/tools/nogo/allowlist/([^"]+)"', r'"\1"', txt)


def ensure_bogo_runner(cache_dir: Path) -> Path:
    runner_bin = cache_dir / "bogo_runner.test"
    if runner_bin.is_file():
        return runner_bin
    ws = cache_dir / "bogo_ws"
    if ws.exists():
        shutil.rmtree(ws)
    ws.mkdir(parents=True)
    (ws / "go.mod").write_text("module bogo_local\ngo 1.27.4\n")
    for src_rel, dst_rel in GO_PACKAGES:
        src_dir = G3_ROOT / src_rel
        if not src_dir.is_dir():
            continue
        dst_dir = ws / dst_rel
        dst_dir.mkdir(parents=True, exist_ok=True)
        for item in src_dir.iterdir():
            if item.is_file() and item.suffix in (".go", ".pem", ".s", ".h"):
                if item.suffix == ".go":
                    (dst_dir / item.name).write_text(_rewrite_go_imports(item.read_text()))
                else:
                    shutil.copy2(item, dst_dir / item.name)
    subprocess.run(
        ["go", "test", "-c", "./ssl/test/runner", "-o", str(runner_bin)],
        cwd=ws,
        check=True,
    )
    return runner_bin


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_bssl_obj(
    root: Path,
    cache_dir: Path,
    explicit_obj: str | None,
    force_emit: bool,
) -> Path:
    if explicit_obj is not None:
        obj_path = Path(explicit_obj)
        if obj_path.is_file() and not force_emit:
            return obj_path
    else:
        obj_path = cache_dir / "bssl_qbe_x64.o"

    olean_path = root / FULLMOD_OLEAN_REL
    olean_hash = sha256_file(olean_path) if olean_path.is_file() else None
    hash_path = obj_path.with_suffix(obj_path.suffix + ".sha256")
    if (
        explicit_obj is None
        and not force_emit
        and obj_path.is_file()
        and olean_hash is not None
        and hash_path.is_file()
        and hash_path.read_text().strip() == olean_hash
    ):
        return obj_path

    tmp_obj = obj_path.with_suffix(obj_path.suffix + f".tmp.{os.getpid()}")
    try:
        subprocess.run(
            ["lake", "env", "lean", "--run", "test/boringssl/emit_bssl_x64.lean", str(tmp_obj)],
            cwd=root,
            check=True,
        )
        os.replace(tmp_obj, obj_path)
    finally:
        if tmp_obj.exists():
            tmp_obj.unlink()
    if olean_hash is not None:
        hash_path.write_text(olean_hash + "\n")
    return obj_path


def extract_header(root: Path, out_hdr: Path) -> None:
    types_src = (
        root / "LeanQbe" / "T" / "Examples" / "BoringSsl" / "Src" / "Header.lean"
    ).read_text()
    m = re.search(r'cpp0_header!\s+"bssl_tls13\.hpp"\s+"(.*?)\n"\n', types_src, re.S)
    if not m:
        raise RuntimeError("failed to extract bssl_tls13.hpp from Src/Header.lean")
    out_hdr.write_text(m.group(1) + "\n")


def build_shim(
    root: Path,
    obj_path: Path,
    tmp: Path,
    asan: bool,
) -> Path:
    extract_header(root, tmp / "bssl_tls13.hpp")
    shim_bin = tmp / "bogo_shim"
    cmd = ["clang++", "-std=c++20"]
    if asan:
        cmd.extend(["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"])
    else:
        cmd.append("-O2")
    cmd.extend(
        [
            f"-I{tmp}",
            str(root / "test" / "boringssl" / "bogo_shim.cc"),
            str(obj_path),
            "-o",
            str(shim_bin),
        ]
    )
    subprocess.run(cmd, check=True)
    return shim_bin


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--obj", default=None, help="Pre-emitted bssl_qbe_x64.o path")
    ap.add_argument("--force-emit", action="store_true", help="Re-emit bssl_qbe_x64.o")
    ap.add_argument("--test", default="TLS13-", help="BoGo -test filter")
    ap.add_argument("--cache-dir", default="/tmp/bssl_bogo_cache")
    ap.add_argument("--json-out", default=None)
    ap.add_argument("--num-workers", type=int, default=16)
    ap.add_argument("--asan", action="store_true", help="Build shim with ASan+UBSan")
    ap.add_argument(
        "--strict-alerts",
        action="store_true",
        help="Drop -loose-errors to enforce exact RFC 8446 / BoringSSL alerts",
    )
    ap.add_argument(
        "--strict-fail",
        action="store_true",
        help="Exit nonzero on any test failure",
    )
    args = ap.parse_args()

    root = Path(args.root).resolve()
    cache_dir = Path(args.cache_dir)
    cache_dir.mkdir(parents=True, exist_ok=True)
    runner_bin = ensure_bogo_runner(cache_dir)
    obj_path = ensure_bssl_obj(root, cache_dir, args.obj, args.force_emit)

    with tempfile.TemporaryDirectory(prefix="bogo_shim_") as tmpdir:
        tmp = Path(tmpdir)
        shim_bin = build_shim(root, obj_path, tmp, args.asan)
        json_out = Path(args.json_out) if args.json_out else (tmp / "results.json")
        cmd = [
            str(runner_bin),
            "-shim-path",
            str(shim_bin),
            "-shim-config",
            str(root / "test" / "boringssl" / "bogo_config.json"),
            "-test",
            args.test,
            "-num-workers",
            str(args.num_workers),
            "-allow-unimplemented",
            "-pipe=false",
            "-json-output",
            str(json_out),
        ]
        if not args.strict_alerts:
            cmd.append("-loose-errors")
        proc = subprocess.run(cmd, cwd=BSSL_SRC / "ssl" / "test" / "runner", check=False)
        data = json.loads(json_out.read_text()) if json_out.is_file() else {}
        tests = data.get("tests", {})
        passed = [k for k, v in tests.items() if v.get("actual") == "PASS"]
        skipped = [k for k, v in tests.items() if v.get("actual") == "SKIP"]
        failed = [k for k, v in tests.items() if v.get("actual") not in ("PASS", "SKIP")]
        mode = "strict-alerts" if args.strict_alerts else "loose-errors"
        if args.asan:
            mode += "+asan"
        print(
            f"BoGo summary (filter={args.test}, mode={mode}): total={len(tests)} "
            f"passed={len(passed)} skipped={len(skipped)} failed={len(failed)}"
        )
        if passed:
            print("Sample PASS:", ", ".join(sorted(passed)[:15]))
        if failed:
            print("Sample FAIL:", ", ".join(sorted(failed)[:15]))
        if args.strict_fail and (failed or proc.returncode != 0):
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
