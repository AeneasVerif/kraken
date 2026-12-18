#!/usr/bin/env python3
"""Build bogo_shim against LeanQbe-compiled BoringSSL M7 X64 ELF/archives and run upstream BoGo."""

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
FULLM7_OLEAN_REL = (
    Path(".lake")
    / "build"
    / "lib"
    / "lean"
    / "LeanQbe"
    / "T"
    / "Examples"
    / "BoringSsl"
    / "Src"
    / "FullM7.olean"
)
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


def resolve_link_inputs(
    root: Path,
    cache_dir: Path,
    explicit_obj: str | None,
    ssl_archive: str | None,
    crypto_archive: str | None,
    emitter: str | None,
    force_emit: bool,
) -> list[Path]:
    if ssl_archive or crypto_archive:
        if not (ssl_archive and crypto_archive):
            raise RuntimeError("both --ssl-archive and --crypto-archive must be specified")
        return [Path(ssl_archive).resolve(), Path(crypto_archive).resolve()]

    if explicit_obj is not None:
        obj_path = Path(explicit_obj).resolve()
        if obj_path.is_file() and not force_emit:
            return [obj_path]
    else:
        obj_path = cache_dir / "bssl_m7_x64.o"

    olean_path = root / FULLM7_OLEAN_REL
    if not olean_path.is_file():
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
        return [obj_path]

    if emitter is not None:
        emit_path = Path(emitter).resolve()
    elif (root / "test" / "boringssl" / "emit_bssl_libs.lean").is_file():
        emit_path = root / "test" / "boringssl" / "emit_bssl_libs.lean"
    else:
        emit_path = root / "test" / "boringssl" / "emit_bssl_x64.lean"

    tmp_obj = obj_path.with_suffix(obj_path.suffix + f".tmp.{os.getpid()}")
    try:
        if emit_path.name == "emit_bssl_libs.lean":
            cmd = [
                "lake",
                "env",
                "lean",
                "--run",
                str(emit_path),
                "--arch=x64",
                "--mode=full",
                f"--script-dir={emit_path.parent}",
                f"--out={tmp_obj}",
            ]
        else:
            cmd = ["lake", "env", "lean", "--run", str(emit_path), str(tmp_obj)]
        subprocess.run(cmd, cwd=root, check=True)
        os.replace(tmp_obj, obj_path)
    finally:
        if tmp_obj.exists():
            tmp_obj.unlink()
    if olean_hash is not None:
        hash_path.write_text(olean_hash + "\n")
    return [obj_path]


def _extract_cpp0_header(lean_path: Path, hdr_name: str, out_hdr: Path) -> None:
    src = lean_path.read_text()
    pat = rf'cpp0_header!\s+"{re.escape(hdr_name)}"\s+"(.*?)\n"\n'
    m = re.search(pat, src, re.S)
    if not m:
        raise RuntimeError(f"failed to extract {hdr_name} from {lean_path}")
    body = m.group(1).replace('\\"', '"').replace("\\\\", "\\")
    out_hdr.write_text(body + "\n")


def extract_headers(root: Path, out_dir: Path) -> None:
    src_dir = root / "LeanQbe" / "T" / "Examples" / "BoringSsl" / "Src"
    _extract_cpp0_header(src_dir / "Header.lean", "bssl_tls13.hpp", out_dir / "bssl_tls13.hpp")
    m7b_lean = src_dir / "Ssl" / "HeaderM7b.lean"
    if m7b_lean.is_file():
        _extract_cpp0_header(m7b_lean, "bssl_tls13_m7b.hpp", out_dir / "bssl_tls13_m7b.hpp")


def build_shim(
    root: Path,
    shim_src: Path,
    link_inputs: list[Path],
    tmp: Path,
    asan: bool,
) -> Path:
    extract_headers(root, tmp)
    shim_bin = tmp / "bogo_shim"
    cmd = [*_pick_cxx_prefix(), "-std=c++20", "-Wall", "-Wextra", "-Werror"]
    if asan:
        cmd.extend(["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"])
    else:
        cmd.append("-O2")
    cmd.extend([f"-I{tmp}", str(shim_src), *(str(p) for p in link_inputs), "-o", str(shim_bin)])
    subprocess.run(cmd, check=True)
    return shim_bin


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--obj", default=None, help="Pre-emitted bssl_m7_x64.o / bssl_qbe_x64.o path")
    ap.add_argument("--ssl-archive", default=None, help="Pre-built libssl_verified_x64.a path")
    ap.add_argument("--crypto-archive", default=None, help="Pre-built libcrypto_verified_x64.a path")
    ap.add_argument("--emitter", default=None, help="Lean emitter script (default: emit_bssl_libs.lean)")
    ap.add_argument("--shim-src", default=None, help="Override bogo_shim.cc source path")
    ap.add_argument("--force-emit", action="store_true", help="Re-emit bssl X64 ELF object")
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
    shim_src = (
        Path(args.shim_src).resolve()
        if args.shim_src
        else (root / "test" / "boringssl" / "bogo_shim.cc")
    )
    cache_dir = Path(args.cache_dir)
    cache_dir.mkdir(parents=True, exist_ok=True)
    runner_bin = ensure_bogo_runner(cache_dir)
    link_inputs = resolve_link_inputs(
        root,
        cache_dir,
        args.obj,
        args.ssl_archive,
        args.crypto_archive,
        args.emitter,
        args.force_emit,
    )

    with tempfile.TemporaryDirectory(prefix="bogo_shim_") as tmpdir:
        tmp = Path(tmpdir)
        shim_bin = build_shim(root, shim_src, link_inputs, tmp, args.asan)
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
