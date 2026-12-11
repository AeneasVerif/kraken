#!/usr/bin/env python3
"""Verify canonical `bao1xBoot0Bytes` length (`93296`) and pinned SHA-256 digest.

Supports both:
- Legacy single-file `Boot0ImageData.lean` (`.leaf 0x<256hex>`), and
- Sharded `Boot0ImageData{Types,Lo,Hi}.lean` (`.leaf (boot0MkChunk1024 w3 w2 w1 w0)`).
"""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
from pathlib import Path

EXPECTED_SIZE = 93296
EXPECTED_PARTITION_SIZE = 0x20000
EXPECTED_CODE_OFF = 0x300
EXPECTED_SHA256 = "c16498abcbbdd4d5eadc9cfb9bc2db4087b54bdc98bb3d10a29bd1b30f6ab97f"
EXPECTED_MD5 = "33df6f9f2b4eabd569a125895f8bc1fa"
EXPECTED_V0100_PARTITION_SHA512 = (
    "a0680a73106600c4ece34f9393fc5c8eed4885e844b1b78b58fb3a8a299a885c"
    "d794c667a5e787083bce46bf7aff8d3f4affa6a93a38ba7b507bb0d47c70fa01"
)
EXPECTED_V0100_CODE_ONLY_SHA512 = (
    "563802e7f10fd0ca0a1c700c6313eff624aa57d9cd88d3c33af4b720eff548043"
    "2e01c116925a324a96e12d92953d7cb6076ea4557a22058e1a61be4c2b4dee2"
)
POW2_256 = 1 << 256

_TOKEN_RE = re.compile(
    r"\(|\)|\.node4|\.leaf|\.zero|\bboot0MkChunk1024\b|"
    r"0x[0-9a-fA-F_]+|\b\d+\b|\bboot0Bank\d+\b"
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


def _parse_nat_expr(tokens: list[str], pos: int) -> tuple[int, int]:
    if pos >= len(tokens):
        raise ValueError("unexpected end of Nat expression in .leaf")
    tok = tokens[pos]
    if tok == "(":
        val, pos = _parse_nat_expr(tokens, pos + 1)
        if pos >= len(tokens) or tokens[pos] != ")":
            raise ValueError(f"expected ')' closing Nat expr at token index {pos}")
        return val, pos + 1
    if tok == "boot0MkChunk1024":
        w3, pos = _parse_nat_expr(tokens, pos + 1)
        w2, pos = _parse_nat_expr(tokens, pos)
        w1, pos = _parse_nat_expr(tokens, pos)
        w0, pos = _parse_nat_expr(tokens, pos)
        val = (((w3 * POW2_256 + w2) * POW2_256 + w1) * POW2_256) + w0
        return val, pos
    if tok.startswith("0x") or tok.isdigit():
        return int(tok.replace("_", ""), 0), pos + 1
    raise ValueError(f"unexpected token in Nat expr: {tok!r}")


def _parse_expr(tokens: list[str], pos: int, banks: dict[str, object]) -> tuple[object, int]:
    if pos >= len(tokens):
        raise ValueError("unexpected end of ChunkTree4 expression")
    tok = tokens[pos]
    if tok == "(":
        node, pos = _parse_expr(tokens, pos + 1, banks)
        if pos >= len(tokens) or tokens[pos] != ")":
            raise ValueError(f"expected ')' at token index {pos}")
        return node, pos + 1
    if tok == ".zero":
        return _ZERO, pos + 1
    if tok == ".leaf":
        val, pos = _parse_nat_expr(tokens, pos + 1)
        return _Leaf(val), pos
    if tok == ".node4":
        c0, pos = _parse_expr(tokens, pos + 1, banks)
        c1, pos = _parse_expr(tokens, pos, banks)
        c2, pos = _parse_expr(tokens, pos, banks)
        c3, pos = _parse_expr(tokens, pos, banks)
        return _Node4(c0, c1, c2, c3), pos
    if tok in banks:
        return banks[tok], pos + 1
    raise ValueError(f"unexpected token in ChunkTree4: {tok!r}")


def _tree_get(depth: int, node: object, idx: int) -> int:
    while True:
        if isinstance(node, _Zero):
            return 0
        if isinstance(node, _Leaf):
            return node.val
        if not isinstance(node, _Node4):
            raise ValueError(f"invalid ChunkTree4 node: {node!r}")
        if depth == 0:
            node = node.c0
            continue
        depth -= 1
        q = (idx >> (2 * depth)) & 3
        node = (node.c0, node.c1, node.c2, node.c3)[q]


def _extract_chunk_defs(text: str) -> list[tuple[str, str]]:
    """Extract `def <name> : ChunkTree4 := <body...>` definitions (single or multi-line)."""
    def_re = re.compile(
        r"^(?:private\s+|public\s+)?def\s+(boot0Bank\d+|boot0ChunkTree)\s*:\s*ChunkTree4\s*:=",
        re.M,
    )
    matches = list(def_re.finditer(text))
    defs: list[tuple[str, str]] = []
    next_decl_re = re.compile(
        r"^(?:--.*|/-!|/--|end\b|theorem\b|private\b|public\b|"
        r"def\b|abbrev\b|inductive\b|structure\b)",
        re.M,
    )
    for idx, m in enumerate(matches):
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        body = text[start:end]
        nd = next_decl_re.search(body)
        if nd:
            body = body[: nd.start()]
        defs.append((m.group(1), body))
    return defs


def _eval_root_tree(root_tree: object) -> bytes:
    out = bytearray(EXPECTED_SIZE)
    chunk_cache: dict[int, int] = {}
    for off in range(EXPECTED_SIZE):
        cidx = off >> 7
        chunk = chunk_cache.get(cidx)
        if chunk is None:
            chunk = _tree_get(5, root_tree, cidx)
            chunk_cache[cidx] = chunk
        out[off] = (chunk >> ((off & 127) << 3)) & 0xFF
    return bytes(out)


def _parse_banks_from_texts(texts: list[str]) -> tuple[dict[str, object], object | None]:
    banks: dict[str, object] = {}
    root_tree: object | None = None
    for text in texts:
        for name, body in _extract_chunk_defs(text):
            tokens = _TOKEN_RE.findall(body)
            if not tokens:
                raise ValueError(f"empty ChunkTree4 definition for {name}")
            node, end_pos = _parse_expr(tokens, 0, banks)
            if end_pos != len(tokens):
                raise ValueError(f"trailing tokens in {name}: {tokens[end_pos:end_pos + 4]}")
            if name == "boot0ChunkTree":
                root_tree = node
            else:
                banks[name] = node
    return banks, root_tree


def reconstruct_boot0_bytes(root: Path, *, force_shards: bool = False) -> bytes:
    boot0_dir = root / "LeanQbe" / "T" / "Examples" / "Quartz" / "Bao1x" / "Verify" / "Boot0"
    main_path = boot0_dir / "Boot0ImageData.lean"
    if not main_path.is_file():
        raise ValueError(f"missing {main_path.relative_to(root)}")
    main_text = main_path.read_text(encoding="utf-8")
    if f"bao1xBoot0Size : Nat := {EXPECTED_SIZE}" not in main_text:
        raise ValueError(f"Boot0ImageData.lean missing `bao1xBoot0Size : Nat := {EXPECTED_SIZE}`")
    if f'"{EXPECTED_SHA256}"' not in main_text:
        raise ValueError("Boot0ImageData.lean missing pinned SHA-256 constant")
    if f"bao1xBoot0Bytes.size = {EXPECTED_SIZE}" not in main_text:
        raise ValueError(f"Boot0ImageData.lean missing `bao1xBoot0Bytes.size = {EXPECTED_SIZE}`")

    lo_path = boot0_dir / "Boot0ImageDataLo.lean"
    hi_path = boot0_dir / "Boot0ImageDataHi.lean"
    uses_shards = force_shards or (
        "Boot0ImageDataLo" in main_text and "Boot0ImageDataHi" in main_text
    )

    if uses_shards:
        if not (lo_path.is_file() and hi_path.is_file()):
            raise ValueError("missing Boot0ImageDataLo.lean / Boot0ImageDataHi.lean")
        shard_texts = [lo_path.read_text(encoding="utf-8"), hi_path.read_text(encoding="utf-8")]
        banks, _ = _parse_banks_from_texts(shard_texts)
        for i in range(12, 16):
            banks.setdefault(f"boot0Bank{i:02d}", _ZERO)
        root_tree = _Node4(
            _Node4(banks["boot0Bank00"], banks["boot0Bank01"],
                   banks["boot0Bank02"], banks["boot0Bank03"]),
            _Node4(banks["boot0Bank04"], banks["boot0Bank05"],
                   banks["boot0Bank06"], banks["boot0Bank07"]),
            _Node4(banks["boot0Bank08"], banks["boot0Bank09"],
                   banks["boot0Bank10"], banks["boot0Bank11"]),
            _Node4(banks["boot0Bank12"], banks["boot0Bank13"],
                   banks["boot0Bank14"], banks["boot0Bank15"]),
        )
        return _eval_root_tree(root_tree)

    _, root_tree = _parse_banks_from_texts([main_text])
    if root_tree is None:
        raise ValueError("missing `def boot0ChunkTree : ChunkTree4`")
    return _eval_root_tree(root_tree)


def _check_digest(label: str, bs: bytes, ext: bytes | None) -> bool:
    digest = hashlib.sha256(bs).hexdigest()
    md5 = hashlib.md5(bs).hexdigest()
    part_sha512 = hashlib.sha512(bs + bytes(EXPECTED_PARTITION_SIZE - len(bs))).hexdigest()
    code_sha512 = hashlib.sha512(bs[EXPECTED_CODE_OFF:]).hexdigest()
    if (
        len(bs) != EXPECTED_SIZE
        or digest != EXPECTED_SHA256
        or md5 != EXPECTED_MD5
        or part_sha512 != EXPECTED_V0100_PARTITION_SHA512
        or code_sha512 != EXPECTED_V0100_CODE_ONLY_SHA512
    ):
        print(
            f"FAIL ({label}): len={len(bs)} (exp {EXPECTED_SIZE}) sha256={digest} md5={md5} "
            f"part_sha512={part_sha512} code_sha512={code_sha512}",
            file=sys.stderr,
        )
        return False
    if ext is not None and ext != bs:
        print(f"FAIL ({label}): byte mismatch vs --img", file=sys.stderr)
        return False
    print(
        f"check_boot0_bytes_sha256 ({label}): OK "
        f"(len={len(bs)}, sha256={digest}, md5={md5}, "
        f"v0.10.0 part_sha512={part_sha512[:16]}..., code_sha512={code_sha512[:16]}...)"
    )
    return True


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--img", type=Path, default=None, help="Optional bao1x-boot0.img to compare")
    ap.add_argument(
        "--shards",
        action="store_true",
        help="Explicitly verify Boot0ImageData{Lo,Hi}.lean shards",
    )
    args = ap.parse_args(argv)
    root = args.root.resolve()
    ext = args.img.read_bytes() if args.img is not None else None

    if args.shards:
        bs = reconstruct_boot0_bytes(root, force_shards=True)
        return 0 if _check_digest("Boot0ImageData{Lo,Hi}", bs, ext) else 1

    bs = reconstruct_boot0_bytes(root, force_shards=False)
    if not _check_digest("Boot0ImageData", bs, ext):
        return 1
    boot0_dir = root / "LeanQbe" / "T" / "Examples" / "Quartz" / "Bao1x" / "Verify" / "Boot0"
    if (boot0_dir / "Boot0ImageDataLo.lean").is_file() and (
        boot0_dir / "Boot0ImageDataHi.lean"
    ).is_file():
        bs_sh = reconstruct_boot0_bytes(root, force_shards=True)
        if not _check_digest("Boot0ImageData{Lo,Hi}", bs_sh, ext):
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
