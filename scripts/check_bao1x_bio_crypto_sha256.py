#!/usr/bin/env python3
"""Verify all 17 finalized Baochip-1x BIO Curve25519 firmware images and Lean data shards.

Checks:
1. Every checked-in `.S` (17) and `.inc` (8) source file under
   `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Curve25519/` matches its pinned SHA-256
   in `bao1x_crypto_manifest.json`.
2. Parses `LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/ImageData{X25519,Ed25519}.lean`,
   reconstructs each binary's exact linked bytes (`.text` + 4B-align pad + `.rodata` + 4B tail
   pad), and verifies SHA-256, section sizes, `.rodata` base, stack bound, and symbol addresses
   against `bao1x_crypto_manifest.json` for all 17 binaries.
3. With `--rebuild`: assembles all 17 `.S` sources in a temporary directory via
   `clang --target=riscv32-unknown-elf -march=rv32imc -mno-relax -c`, resolves RV32IMC ELF
   relocations, and verifies byte-for-byte identity against both the Lean shards and manifest.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

FW_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Curve25519")
LEAN_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto")

_TOK_RE = re.compile(
    r'"(?:\\.|[^"\\])*"|'
    r'0x[0-9a-fA-F]+#(?:16|32)\b|'
    r'0x[0-9a-fA-F]+\b|'
    r'\b\d+\b|'
    r'\.[A-Za-z_][A-Za-z0-9_]*|'
    r':=|'
    r'[A-Za-z_][A-Za-z0-9_]*|'
    r'[:\[\]\{\}\(\),]'
)


def _sha256_bytes(bs: bytes) -> str:
    return hashlib.sha256(bs).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    if block_depth != 0:
        raise ValueError("unterminated Lean block comment `/-`")
    return "".join(out)


class _Parser:
    def __init__(self, tokens: list[str], word_consts: dict[str, list[int]]) -> None:
        self.toks = tokens
        self.pos = 0
        self.word_consts = word_consts

    def peek(self) -> str:
        if self.pos >= len(self.toks):
            raise ValueError("unexpected end of tokens")
        return self.toks[self.pos]

    def eat(self, expected: str | None = None) -> str:
        tok = self.peek()
        if expected is not None and tok != expected:
            raise ValueError(f"expected {expected!r}, got {tok!r} at token {self.pos}")
        self.pos += 1
        return tok

    def parse_str(self) -> str:
        tok = self.eat()
        if not (tok.startswith('"') and tok.endswith('"')):
            raise ValueError(f"expected string literal, got {tok!r}")
        return json.loads(tok)

    def parse_int(self) -> int:
        tok = self.eat()
        if tok.startswith("0x"):
            return int(tok, 16)
        if tok.isdigit():
            return int(tok, 10)
        raise ValueError(f"expected integer literal, got {tok!r}")

    def parse_bv(self, width: int) -> int:
        tok = self.eat()
        suffix = f"#{width}"
        if not tok.endswith(suffix):
            raise ValueError(f"expected BitVec {width} literal, got {tok!r}")
        return int(tok[: -len(suffix)], 0)

    def parse_list(self, parse_elem) -> list:
        self.eat("[")
        items = []
        if self.peek() != "]":
            while True:
                items.append(parse_elem())
                if self.peek() == ",":
                    self.eat(",")
                else:
                    break
        self.eat("]")
        return items

    def parse_word32_list(self) -> list[int]:
        tok = self.peek()
        if tok in self.word_consts:
            self.eat()
            return list(self.word_consts[tok])
        return self.parse_list(lambda: self.parse_bv(32))

    def parse_region(self) -> tuple[str, object]:
        tag = self.eat()
        if tag == ".exec":
            chunks = self.parse_list(lambda: self.parse_list(lambda: self.parse_bv(16)))
            return ("exec", chunks)
        if tag == ".haltTrap":
            return ("haltTrap", self.parse_int())
        if tag == ".inlinePool":
            return ("inlinePool", self.parse_word32_list())
        raise ValueError(f"unknown BioTextRegion constructor: {tag!r}")

    def parse_sym_pair(self) -> tuple[str, int]:
        self.eat("(")
        k = self.parse_str()
        self.eat(",")
        v = self.parse_int()
        self.eat(")")
        return (k, v)

    def parse_image_record(self) -> dict[str, object]:
        self.eat("{")
        rec: dict[str, object] = {}
        while self.peek() != "}":
            field = self.eat()
            self.eat(":=")
            if field in ("name", "binSha256"):
                rec[field] = self.parse_str()
            elif field in (
                "textBytes",
                "padBytes",
                "rodataBytes",
                "rodataBase",
                "imageBytes",
                "peakStackBytes",
            ):
                rec[field] = self.parse_int()
            elif field == "textRegions":
                rec[field] = self.parse_list(self.parse_region)
            elif field == "rodataChunks":
                rec[field] = self.parse_list(lambda: self.parse_list(lambda: self.parse_bv(32)))
            elif field == "symbols":
                rec[field] = dict(self.parse_list(self.parse_sym_pair))
            else:
                raise ValueError(f"unknown BioCryptoImage field: {field!r}")
        self.eat("}")
        return rec


def _extract_defs(text: str, word_consts: dict[str, list[int]]) -> dict[str, dict[str, object]]:
    clean = _strip_lean_comments(text)
    toks = _TOK_RE.findall(clean)
    p = _Parser(toks, word_consts)
    images: dict[str, dict[str, object]] = {}
    while p.pos < len(toks):
        tok = toks[p.pos]
        if tok == "def" and p.pos + 3 < len(toks):
            name = toks[p.pos + 1]
            if name == "safeGcdE0Words":
                # Skip to `:=`
                while p.peek() != ":=":
                    p.eat()
                p.eat(":=")
                word_consts[name] = p.parse_list(lambda: p.parse_bv(32))
                continue
            if p.pos + 4 < len(toks) and toks[p.pos + 2] == ":" and toks[p.pos + 3] == "BioCryptoImage" and toks[p.pos + 4] == ":=":
                p.pos += 5
                rec = p.parse_image_record()
                if name in images:
                    raise ValueError(f"duplicate BioCryptoImage def: {name}")
                if rec.get("name") != name:
                    raise ValueError(f"def {name} has mismatched name field {rec.get('name')!r}")
                images[name] = rec
                continue
        p.pos += 1
    return images


def reconstruct_image_bytes(rec: dict[str, object]) -> tuple[bytes, bytes, bytes]:
    """Reconstruct exact (text_bytes, rodata_bytes, linked_image_bytes) from parsed Lean record."""
    hws: list[int] = []
    for kind, val in rec["textRegions"]:  # type: ignore[union-attr]
        if kind == "exec":
            for ch in val:
                hws.extend(ch)
        elif kind == "haltTrap":
            hws.extend([0] * val)
        elif kind == "inlinePool":
            for w in val:
                hws.append(w & 0xFFFF)
                hws.append((w >> 16) & 0xFFFF)
        else:
            raise ValueError(f"unknown region kind: {kind}")

    text = bytearray()
    for hw in hws:
        text.extend(struct.pack("<H", hw))

    rodata = bytearray()
    for ch in rec["rodataChunks"]:  # type: ignore[union-attr]
        for w in ch:
            rodata.extend(struct.pack("<I", w))

    pad_bytes = int(rec["padBytes"])  # type: ignore[arg-type]
    img = bytearray(text) + bytearray(pad_bytes) + bytearray(rodata)
    while len(img) % 4 != 0:
        img.append(0)
    return bytes(text), bytes(rodata), bytes(img)


def assemble_from_source(
    asm_path: Path, *, has_rodata: bool, rodata_align: int = 4
) -> tuple[bytes, bytes, bytes, dict[str, int]]:
    """Assemble one `.S` file with clang RV32IMC and resolve ELF relocations into flat bytes."""
    with tempfile.TemporaryDirectory() as td:
        obj_path = Path(td) / (asm_path.stem + ".o")
        subprocess.run(
            [
                "clang",
                "--target=riscv32-unknown-elf",
                "-march=rv32imc",
                "-mno-relax",
                "-c",
                "-o",
                str(obj_path),
                str(asm_path),
            ],
            check=True,
        )
        data = obj_path.read_bytes()

    e_shoff = struct.unpack_from("<I", data, 32)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 46)
    sections = [
        struct.unpack_from("<IIIIIIIIII", data, e_shoff + i * e_shentsize) for i in range(e_shnum)
    ]
    shstr_off = sections[e_shstrndx][4]

    def shname(idx: int) -> str:
        return data[shstr_off + idx : data.index(b"\x00", shstr_off + idx)].decode()

    by_name = {shname(s[0]): (i, s) for i, s in enumerate(sections)}
    _, text_sh = by_name[".text"]
    _, sym_sh = by_name[".symtab"]
    _, str_sh = by_name[".strtab"]

    text = bytearray(data[text_sh[4] : text_sh[4] + text_sh[5]])
    code_end = len(text)

    rodata = b""
    rodata_idx: int | None = None
    rodata_base = code_end
    pad_bytes = 0
    if has_rodata and ".rodata" in by_name:
        rodata_idx, ro_sh = by_name[".rodata"]
        rodata = data[ro_sh[4] : ro_sh[4] + ro_sh[5]]
        rodata_base = (code_end + rodata_align - 1) & ~(rodata_align - 1)
        pad_bytes = rodata_base - code_end

    syms: list[tuple[str, int, int]] = []
    sym_map: dict[str, int] = {}
    for i in range(sym_sh[5] // 16):
        sn, sv, _ss, _si, _so, sx = struct.unpack_from("<IIIBBH", data, sym_sh[4] + i * 16)
        nm = data[str_sh[4] + sn : data.index(b"\x00", str_sh[4] + sn)].decode()
        addr = sv + (rodata_base if (rodata_idx is not None and sx == rodata_idx) else 0)
        syms.append((nm, sx, addr))
        if nm and not nm.startswith("$") and not nm.startswith(".L"):
            sym_map[nm] = addr

    if ".rela.text" in by_name:
        _, rela_sh = by_name[".rela.text"]
        for i in range(rela_sh[5] // 12):
            r_off, r_info, r_add = struct.unpack_from("<IIi", data, rela_sh[4] + i * 12)
            r_type, r_sym = r_info & 0xFF, r_info >> 8
            target = syms[r_sym][2] + r_add
            d = target - r_off
            if r_type == 19:  # R_RISCV_CALL / CALL_PLT
                hi20 = ((d + 0x800) >> 12) & 0xFFFFF
                lo12 = d - ((hi20 - (0x100000 if hi20 >= 0x80000 else 0)) << 12)
                i0, i1 = struct.unpack_from("<II", text, r_off)
                struct.pack_into(
                    "<II",
                    text,
                    r_off,
                    (i0 & 0xFFF) | (hi20 << 12),
                    (i1 & 0xFFFFF) | ((lo12 & 0xFFF) << 20),
                )
            elif r_type == 17:  # R_RISCV_JAL
                imm = (
                    (((d >> 20) & 1) << 31)
                    | (((d >> 1) & 0x3FF) << 21)
                    | (((d >> 11) & 1) << 20)
                    | (((d >> 12) & 0xFF) << 12)
                )
                insn = struct.unpack_from("<I", text, r_off)[0]
                struct.pack_into("<I", text, r_off, (insn & 0xFFF) | imm)
            elif r_type == 16:  # R_RISCV_BRANCH
                imm = (
                    (((d >> 12) & 1) << 31)
                    | (((d >> 5) & 0x3F) << 25)
                    | (((d >> 1) & 0xF) << 8)
                    | (((d >> 11) & 1) << 7)
                )
                insn = struct.unpack_from("<I", text, r_off)[0]
                struct.pack_into("<I", text, r_off, (insn & 0x01FFF07F) | imm)
            elif r_type == 45:  # R_RISCV_RVC_JUMP
                imm = (
                    (((d >> 11) & 1) << 12)
                    | (((d >> 4) & 1) << 11)
                    | (((d >> 8) & 3) << 9)
                    | (((d >> 10) & 1) << 8)
                    | (((d >> 6) & 1) << 7)
                    | (((d >> 7) & 1) << 6)
                    | (((d >> 1) & 7) << 3)
                    | (((d >> 5) & 1) << 2)
                )
                insn = struct.unpack_from("<H", text, r_off)[0]
                struct.pack_into("<H", text, r_off, (insn & 0xE003) | imm)
            elif r_type == 44:  # R_RISCV_RVC_BRANCH
                imm = (
                    (((d >> 8) & 1) << 12)
                    | (((d >> 3) & 3) << 10)
                    | (((d >> 6) & 3) << 5)
                    | (((d >> 1) & 3) << 3)
                    | (((d >> 5) & 1) << 2)
                )
                insn = struct.unpack_from("<H", text, r_off)[0]
                struct.pack_into("<H", text, r_off, (insn & 0xE383) | imm)
            elif r_type == 26:  # R_RISCV_HI20
                hi20 = ((target + 0x800) >> 12) & 0xFFFFF
                insn = struct.unpack_from("<I", text, r_off)[0]
                struct.pack_into("<I", text, r_off, (insn & 0xFFF) | (hi20 << 12))
            elif r_type == 27:  # R_RISCV_LO12_I
                lo12 = target & 0xFFF
                insn = struct.unpack_from("<I", text, r_off)[0]
                struct.pack_into("<I", text, r_off, (insn & 0xFFFFF) | (lo12 << 20))
            elif r_type not in (43, 51):  # R_RISCV_ALIGN, R_RISCV_RELAX
                raise RuntimeError(f"Unhandled relocation type {r_type} at 0x{r_off:x} in {asm_path.name}")

    img = bytearray(text) + bytearray(pad_bytes) + bytearray(rodata)
    while len(img) % 4 != 0:
        img.append(0)
    return bytes(text), bytes(rodata), bytes(img), sym_map


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument(
        "--rebuild",
        action="store_true",
        help="Assemble all 17 `.S` sources with clang RV32IMC and verify byte-for-byte SHA-256 match",
    )
    args = ap.parse_args(argv)
    root = args.root.resolve()
    fw_dir = root / FW_REL
    lean_dir = root / LEAN_REL
    manifest_path = fw_dir / "bao1x_crypto_manifest.json"
    if not manifest_path.is_file():
        print(f"FAIL: missing manifest {manifest_path}", file=sys.stderr)
        return 1

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    rodata_align = int(manifest.get("rodata_alignment_bytes", 4))

    # 1. Verify all checked-in `.S` and `.inc` source SHA-256 digests.
    checked_sources = 0
    expected_bins: dict[str, tuple[str, dict[str, object]]] = {}
    for tname, tinfo in manifest["targets"].items():
        for inc_name, exp_hash in tinfo["includes"].items():
            inc_path = fw_dir / inc_name
            if not inc_path.is_file():
                print(f"FAIL: missing include {inc_path}", file=sys.stderr)
                return 1
            got = _sha256_file(inc_path)
            if got != exp_hash:
                print(f"FAIL: {inc_name} SHA-256 mismatch: {got} != {exp_hash}", file=sys.stderr)
                return 1
            checked_sources += 1
        for b in tinfo["binaries"]:
            src_path = fw_dir / b["source"]
            if not src_path.is_file():
                print(f"FAIL: missing source {src_path}", file=sys.stderr)
                return 1
            got = _sha256_file(src_path)
            if got != b["source_sha256"]:
                print(
                    f"FAIL: {b['source']} SHA-256 mismatch: {got} != {b['source_sha256']}",
                    file=sys.stderr,
                )
                return 1
            checked_sources += 1
            bname = b["bin"].removesuffix(".bin")
            expected_bins[bname] = (tname, b)

    # 2. Parse ImageDataX25519.lean and ImageDataEd25519.lean.
    x_path = lean_dir / "ImageDataX25519.lean"
    e_path = lean_dir / "ImageDataEd25519.lean"
    for p in (x_path, e_path):
        if not p.is_file():
            print(f"FAIL: missing Lean shard {p}", file=sys.stderr)
            return 1

    word_consts: dict[str, list[int]] = {}
    x_imgs = _extract_defs(x_path.read_text(encoding="utf-8"), word_consts)
    e_imgs = _extract_defs(e_path.read_text(encoding="utf-8"), word_consts)
    all_imgs = {**x_imgs, **e_imgs}

    if set(all_imgs.keys()) != set(expected_bins.keys()):
        missing = sorted(set(expected_bins.keys()) - set(all_imgs.keys()))
        extra = sorted(set(all_imgs.keys()) - set(expected_bins.keys()))
        print(f"FAIL: binary set mismatch: missing={missing} extra={extra}", file=sys.stderr)
        return 1

    # 3. Verify all 17 reconstructed binaries (and optionally `--rebuild` via clang).
    for bname, (tname, b) in expected_bins.items():
        rec = all_imgs[bname]
        text, rodata, img = reconstruct_image_bytes(rec)
        got_sha = _sha256_bytes(img)
        exp_sha = b["bin_sha256"]
        exp_ro_base = 0 if b["rodata_base"] is None else int(b["rodata_base"], 16)
        exp_syms = {k: int(v, 16) for k, v in b["symbols"].items()}

        checks = [
            (len(text) == b["text_bytes"] == rec["textBytes"], f"textBytes {len(text)}"),
            (rec["padBytes"] == b["pad_bytes"], f"padBytes {rec['padBytes']}"),
            (len(rodata) == b["rodata_bytes"] == rec["rodataBytes"], f"rodataBytes {len(rodata)}"),
            (rec["rodataBase"] == exp_ro_base and exp_ro_base % 4 == 0, f"rodataBase {rec['rodataBase']}"),
            (len(img) == b["image_bytes"] == rec["imageBytes"], f"imageBytes {len(img)}"),
            (rec["peakStackBytes"] == b["peak_stack_bytes"], f"peakStackBytes {rec['peakStackBytes']}"),
            (int(rec["imageBytes"]) + int(rec["peakStackBytes"]) <= 4096, "SRAM <= 4096"),
            (rec["symbols"] == exp_syms, "symbols match"),
            (rec["binSha256"] == exp_sha and got_sha == exp_sha, f"sha256 {got_sha} vs {exp_sha}"),
        ]
        for ok, msg in checks:
            if not ok:
                print(f"FAIL ({bname}): {msg}", file=sys.stderr)
                return 1

        if args.rebuild:
            r_text, r_rodata, r_img, r_syms = assemble_from_source(
                fw_dir / b["source"],
                has_rodata=int(b["rodata_bytes"]) > 0,
                rodata_align=rodata_align,
            )
            if r_text != text or r_rodata != rodata or r_img != img:
                print(
                    f"FAIL ({bname} --rebuild): assembled bytes differ from Lean ImageData "
                    f"(rebuild sha256={_sha256_bytes(r_img)} vs expected={exp_sha})",
                    file=sys.stderr,
                )
                return 1
            if r_syms != exp_syms:
                print(f"FAIL ({bname} --rebuild): assembled symbols differ from manifest", file=sys.stderr)
                return 1

        mode = "lean+rebuild" if args.rebuild else "lean"
        print(
            f"  PASS [{mode:12s}] {tname:12s} | {bname:24s} | "
            f"img={len(img):4d} + stk={rec['peakStackBytes']:3d} = {len(img) + int(rec['peakStackBytes']):4d}/4096 | "
            f"sha256={got_sha[:16]}..."
        )

    print(
        f"check_bao1x_bio_crypto_sha256: OK "
        f"(17/17 binaries verified, {checked_sources}/25 sources+includes SHA-256 locked"
        f"{', clang --rebuild exact byte match' if args.rebuild else ''})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
