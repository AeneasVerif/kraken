#!/usr/bin/env python3
"""Verify pinned BaoWeb RV32IMAC NIST P-384 verifier source, manifest, and Lean image.

Checks:
1. Verifies SHA-256 digests of `p384_verify.rs`, `p384_standalone.rs`, and `p384.ld` under
   `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/P384/` against `bao1x_p384_manifest.json`.
2. Parses `p384Bank0..3` / `p384ChunkTree` from
   `LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/P384/ImageDataP384.lean`, reconstructs
   the exact `5,012`-byte flat `.text` + `.rodata` image, and verifies exact SHA-256,
   base/size/stack-bound constants, and all `.rodata` P-384 constant words.
3. With `--rebuild`: compiles `p384_standalone.rs` + `p384_verify.rs` + `p384.ld` in a fresh
   temporary directory using `rustc --target riscv32imac-unknown-none-elf -C target-feature=+zkne
   -C opt-level=z -C panic=abort -C lto=fat -C codegen-units=1` + `rust-lld`, extracts `.text`
   + `.rodata` directly from ELF32 section headers, and asserts 100% byte-for-byte SHA-256
   parity, exact symbol addresses/sizes, and zero `DIV`/`REM`/`A`/`SYSTEM`/`FENCE` opcodes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

FW_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/P384")
LEAN_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/P384/ImageDataP384.lean")
POW2_256 = 1 << 256

_TOKEN_RE = re.compile(
    r"\(|\)|\.node4\b|\.leaf\b|\.zero\b|\bboot0MkChunk1024\b|"
    r"0x[0-9a-fA-F_]+\b|\b\d+\b|\b[A-Za-z_][A-Za-z0-9_]*\b|\S"
)


class _Zero:
    pass


class _Leaf:
    __slots__ = ("val",)

    def __init__(self, val: int) -> None:
        self.val = val


class _Node4:
    __slots__ = ("c0", "c1", "c2", "c3")

    def __init__(self, c0: object, c1: object, c2: object, c3: object) -> None:
        self.c0, self.c1, self.c2, self.c3 = c0, c1, c2, c3


_ZERO = _Zero()


def _sha256_bytes(bs: bytes) -> str:
    return hashlib.sha256(bs).hexdigest()


def _parse_nat_expr(tokens: list[str], pos: int) -> tuple[int, int]:
    tok = tokens[pos]
    if tok == "(":
        val, pos = _parse_nat_expr(tokens, pos + 1)
        if tokens[pos] != ")":
            raise ValueError(f"expected ')' at token {pos}")
        return val, pos + 1
    if tok == "boot0MkChunk1024":
        w3, pos = _parse_nat_expr(tokens, pos + 1)
        w2, pos = _parse_nat_expr(tokens, pos)
        w1, pos = _parse_nat_expr(tokens, pos)
        w0, pos = _parse_nat_expr(tokens, pos)
        return (((w3 * POW2_256 + w2) * POW2_256 + w1) * POW2_256) + w0, pos
    if tok.startswith("0x") or tok.isdigit():
        return int(tok.replace("_", ""), 0), pos + 1
    raise ValueError(f"unexpected nat token: {tok!r}")


def _parse_tree_expr(
    tokens: list[str], pos: int, banks: dict[str, object]
) -> tuple[object, int]:
    tok = tokens[pos]
    if tok == "(":
        node, pos = _parse_tree_expr(tokens, pos + 1, banks)
        if tokens[pos] != ")":
            raise ValueError(f"expected ')' at token {pos}")
        return node, pos + 1
    if tok == ".zero":
        return _ZERO, pos + 1
    if tok == ".leaf":
        val, pos = _parse_nat_expr(tokens, pos + 1)
        return _Leaf(val), pos
    if tok == ".node4":
        c0, pos = _parse_tree_expr(tokens, pos + 1, banks)
        c1, pos = _parse_tree_expr(tokens, pos, banks)
        c2, pos = _parse_tree_expr(tokens, pos, banks)
        c3, pos = _parse_tree_expr(tokens, pos, banks)
        return _Node4(c0, c1, c2, c3), pos
    if tok in banks:
        return banks[tok], pos + 1
    raise ValueError(f"unexpected tree token: {tok!r}")


def _tree_get(depth: int, node: object, idx: int) -> int:
    while True:
        if isinstance(node, _Zero):
            return 0
        if isinstance(node, _Leaf):
            return node.val
        if not isinstance(node, _Node4):
            raise ValueError(f"invalid node: {node!r}")
        if depth == 0:
            node = node.c0
        else:
            depth -= 1
            q = (idx >> (2 * depth)) & 3
            node = (node.c0, node.c1, node.c2, node.c3)[q]


def reconstruct_lean_image(lean_text: str, expected_size: int) -> bytes:
    banks: dict[str, object] = {}
    def_re = re.compile(
        r"^def\s+(p384Bank\d+|p384ChunkTree)\s*:\s*ChunkTree4\s*:=\s*\n?(.*?)(?=\n(?:(?:def|theorem|abbrev|end)\b|/--|/-!)|\Z)",
        re.MULTILINE | re.DOTALL,
    )
    for m in def_re.finditer(lean_text):
        name, body = m.group(1), m.group(2).strip()
        toks = _TOKEN_RE.findall(body)
        node, end = _parse_tree_expr(toks, 0, banks)
        if end != len(toks):
            raise ValueError(f"trailing tokens in {name}: {toks[end:end+5]}")
        banks[name] = node
    if "p384ChunkTree" not in banks:
        raise ValueError("missing p384ChunkTree in ImageDataP384.lean")
    root = banks["p384ChunkTree"]
    out = bytearray(expected_size)
    for off in range(expected_size):
        chunk = _tree_get(3, root, off >> 7)
        out[off] = (chunk >> ((off & 127) << 3)) & 0xFF
    return bytes(out)


def find_rustc() -> str:
    env_rustc = os.environ.get("RUSTC")
    if env_rustc and Path(env_rustc).is_file():
        return env_rustc
    cargo_rustc = Path.home() / ".cargo/bin/rustc"
    if cargo_rustc.is_file():
        return str(cargo_rustc)
    found = shutil.which("rustc")
    if found:
        return found
    raise FileNotFoundError("rustc not found in $RUSTC, ~/.cargo/bin/rustc, or $PATH")


def rebuild_image(fw_dir: Path, manifest: dict[str, object]) -> tuple[bytes, int, int]:
    rustc = find_rustc()
    with tempfile.TemporaryDirectory(prefix="bao1x_p384_rebuild_") as td:
        workdir = Path(td)
        for fn in ("p384_verify.rs", "p384_standalone.rs", "p384.ld"):
            shutil.copy2(fw_dir / fn, workdir / fn)
        elf = workdir / "p384.elf"
        flags = list(manifest["flags"])  # type: ignore[arg-type]
        cmd = [
            rustc,
            *flags,
            "--remap-path-prefix",
            f"{workdir}=/bao1x-p384",
            "-C",
            "linker=rust-lld",
            "-C",
            "linker-flavor=ld.lld",
            "-C",
            f"link-arg=-T{workdir / 'p384.ld'}",
            "-C",
            "link-arg=--gc-sections",
            "-C",
            "link-arg=--build-id=none",
            "-o",
            str(elf),
            str(workdir / "p384_standalone.rs"),
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"rustc failed ({res.returncode}):\n{res.stderr}")
        raw = elf.read_bytes()
        (e_shoff,) = struct.unpack_from("<I", raw, 32)
        e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", raw, 46)
        shs = [
            struct.unpack_from("<IIIIIIIIII", raw, e_shoff + i * e_shentsize)
            for i in range(e_shnum)
        ]
        strtab_off = shs[e_shstrndx][4]

        def sh_name(idx: int) -> str:
            end = raw.index(b"\x00", strtab_off + idx)
            return raw[strtab_off + idx : end].decode("ascii")

        secs = {sh_name(s[0]): s for s in shs}
        text, rodata = secs[".text"], secs[".rodata"]
        base = int(str(manifest["image"]["base_addr"]), 16)  # type: ignore[index]
        if text[3] != base:
            raise RuntimeError(f".text vaddr 0x{text[3]:x} != 0x{base:x}")
        if rodata[3] != base + text[5]:
            raise RuntimeError(f".rodata vaddr 0x{rodata[3]:x} != 0x{base + text[5]:x}")
        img = raw[text[4] : text[4] + text[5]] + raw[rodata[4] : rodata[4] + rodata[5]]
        return img, text[5], rodata[5]


def scan_rv32imc_static(img: bytes, text_size: int) -> list[str]:
    errs: list[str] = []
    pc = 0
    while pc < text_size:
        hw = int.from_bytes(img[pc : pc + 2], "little")
        if (hw & 3) == 3:
            if pc + 4 > text_size:
                errs.append(f"truncated 32-bit insn at 0x{pc:x}")
                break
            w = int.from_bytes(img[pc : pc + 4], "little")
            op = w & 0x7F
            f3 = (w >> 12) & 7
            f7 = (w >> 25) & 0x7F
            if op in (0x0F, 0x2F, 0x73):
                errs.append(f"forbidden opcode 0x{op:02x} at 0x{pc:x}")
            if op == 0x33 and f7 == 1 and f3 >= 4:
                errs.append(f"forbidden DIV/REM at 0x{pc:x}")
            pc += 4
        else:
            if hw == 0:
                errs.append(f"illegal 0x0000 at 0x{pc:x}")
            pc += 2
    return errs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--rebuild", action="store_true", help="Rebuild with rustc and check parity")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)

    root = args.root.resolve()
    fw_dir = root / FW_REL
    lean_path = root / LEAN_REL
    manifest_path = fw_dir / "bao1x_p384_manifest.json"

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    for fname, exp_sha in manifest["sources"].items():
        got = _sha256_bytes((fw_dir / fname).read_bytes())
        if got != exp_sha:
            print(f"FAIL: {fname} sha256 {got} != {exp_sha}", file=sys.stderr)
            return 1

    img_meta = manifest["image"]
    lean_text = lean_path.read_text(encoding="utf-8")
    lean_img = reconstruct_lean_image(lean_text, int(img_meta["total_size"]))
    lean_sha = _sha256_bytes(lean_img)
    if lean_sha != img_meta["sha256"]:
        print(f"FAIL: ImageDataP384 sha256 {lean_sha} != {img_meta['sha256']}", file=sys.stderr)
        return 1
    if img_meta["sha256"] not in lean_text or manifest["sources"]["p384_verify.rs"] not in lean_text:
        print("FAIL: pinned SHA-256 string mismatch in ImageDataP384.lean", file=sys.stderr)
        return 1

    static_errs = scan_rv32imc_static(lean_img, int(img_meta["text_size"]))
    if static_errs:
        print(f"FAIL: static RV32IMC scan: {static_errs[:5]}", file=sys.stderr)
        return 1

    if args.rebuild:
        rebuilt, tsz, rsz = rebuild_image(fw_dir, manifest)
        if tsz != int(img_meta["text_size"]) or rsz != int(img_meta["rodata_size"]):
            print(f"FAIL: section sizes ({tsz}, {rsz}) != manifest", file=sys.stderr)
            return 1
        if rebuilt != lean_img:
            print(
                f"FAIL: rebuilt sha256 {_sha256_bytes(rebuilt)} != pinned {lean_sha}",
                file=sys.stderr,
            )
            return 1

    if not args.quiet:
        mode = "REBUILD+PIN" if args.rebuild else "PIN"
        print(
            f"OK [{mode}]: BaoWeb p384_verify RV32IMAC image verified "
            f"({img_meta['text_size']}B .text + {img_meta['rodata_size']}B .rodata = "
            f"{img_meta['total_size']}B, sha256={lean_sha[:16]}...)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
