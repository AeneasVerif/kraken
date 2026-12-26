#!/usr/bin/env python3
"""Verify all 17 finalized Baochip-1x BIO Curve25519 firmware images and Lean data shards.

Checks:
1. Every checked-in `.S` (17) and `.inc` (8) source file under
   `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Curve25519/` matches its pinned SHA-256
   in `bao1x_crypto_manifest.json`.
2. Parses all `bio_crypto_image!` declarations in
   `LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/ImageData{X25519,Ed25519}.lean` and verifies
   that every binary's name, `.S` source filename, peak stack bound, and pinned SHA-256 digest
   matches `bao1x_crypto_manifest.json`.
3. With `--rebuild`: assembles all 17 `.S` sources in a temporary directory via
   `clang --target=riscv32-unknown-elf -march=rv32imc -mno-relax -I <fw_dir> -c`, resolves RV32IMC
   ELF32 relocations, and verifies exact byte-for-byte SHA-256, section sizes, `.rodata` base,
   and symbol addresses against both `bao1x_crypto_manifest.json` and the Lean pinned hashes.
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

_BIO_IMAGE_DECL_RE = re.compile(
    r'\bbio_crypto_image!\s+'
    r'(?:\(\s*symOrder\s*:=\s*(?P<sym_order>sorted|elf)\s*\)\s+)?'
    r'(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s+'
    r'"(?P<source>[^"\\]+)"\s+'
    r'(?P<stack>\d+)\s+'
    r'"(?P<sha256>[0-9a-f]{64})"'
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


def _extract_image_decls(text: str) -> dict[str, dict[str, object]]:
    """Extract all `bio_crypto_image!` declarations from a Lean shard."""
    clean = _strip_lean_comments(text)
    decls: dict[str, dict[str, object]] = {}
    for m in _BIO_IMAGE_DECL_RE.finditer(clean):
        name = m.group("name")
        if name in decls:
            raise ValueError(f"duplicate bio_crypto_image! declaration: {name}")
        decls[name] = {
            "name": name,
            "source": m.group("source"),
            "peakStackBytes": int(m.group("stack"), 10),
            "binSha256": m.group("sha256"),
            "symOrder": m.group("sym_order") or "sorted",
        }
    return decls


def assemble_from_source(
    asm_path: Path, *, has_rodata: bool, rodata_align: int = 4
) -> tuple[bytes, bytes, int, int, bytes, dict[str, int]]:
    """Assemble one `.S` file with clang RV32IMC and resolve ELF relocations into flat bytes."""
    with tempfile.TemporaryDirectory() as td:
        obj_path = Path(td) / (asm_path.stem + ".o")
        subprocess.run(
            [
                "clang",
                "--target=riscv32-unknown-elf",
                "-march=rv32imc",
                "-mno-relax",
                "-I",
                str(asm_path.parent),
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
    rodata_base = 0
    pad_bytes = 0
    if has_rodata and ".rodata" in by_name:
        rodata_idx, ro_sh = by_name[".rodata"]
        if ro_sh[5] > 0:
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
                raise RuntimeError(
                    f"Unhandled relocation type {r_type} at 0x{r_off:x} in {asm_path.name}"
                )

    img = bytearray(text) + bytearray(pad_bytes) + bytearray(rodata)
    while len(img) % 4 != 0:
        img.append(0)
    return bytes(text), bytes(rodata), pad_bytes, rodata_base, bytes(img), sym_map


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

    # 2. Parse pinned `bio_crypto_image!` declarations in ImageData{X25519,Ed25519}.lean.
    x_path = lean_dir / "ImageDataX25519.lean"
    e_path = lean_dir / "ImageDataEd25519.lean"
    for p in (lean_dir / "BioImageTypes.lean", lean_dir / "BioImageElab.lean", x_path, e_path):
        if not p.is_file():
            print(f"FAIL: missing Lean BioCrypto module {p}", file=sys.stderr)
            return 1

    x_decls = _extract_image_decls(x_path.read_text(encoding="utf-8"))
    e_decls = _extract_image_decls(e_path.read_text(encoding="utf-8"))
    dup_across = sorted(set(x_decls.keys()) & set(e_decls.keys()))
    if dup_across:
        print(f"FAIL: duplicate declarations across X25519/Ed25519: {dup_across}", file=sys.stderr)
        return 1
    all_decls = {**x_decls, **e_decls}

    if set(all_decls.keys()) != set(expected_bins.keys()):
        missing = sorted(set(expected_bins.keys()) - set(all_decls.keys()))
        extra = sorted(set(all_decls.keys()) - set(expected_bins.keys()))
        print(f"FAIL: binary set mismatch: missing={missing} extra={extra}", file=sys.stderr)
        return 1

    # 3. Verify all 17 pinned declarations (and with `--rebuild`, fresh clang assembly).
    for bname, (tname, b) in expected_bins.items():
        decl = all_decls[bname]
        exp_sha = str(b["bin_sha256"])
        exp_ro_base = 0 if b["rodata_base"] is None else int(str(b["rodata_base"]), 16)
        exp_syms = {k: int(v, 16) for k, v in b["symbols"].items()}  # type: ignore[union-attr]
        img_bytes = int(b["image_bytes"])  # type: ignore[arg-type]
        stk_bytes = int(decl["peakStackBytes"])  # type: ignore[arg-type]

        checks = [
            (decl["source"] == b["source"], f"source {decl['source']} != {b['source']}"),
            (stk_bytes == b["peak_stack_bytes"], f"peakStackBytes {stk_bytes}"),
            (img_bytes + stk_bytes <= 4096, f"SRAM {img_bytes + stk_bytes} > 4096"),
            (exp_ro_base % 4 == 0, f"rodataBase 0x{exp_ro_base:x} not 4B aligned"),
            (decl["binSha256"] == exp_sha, f"pinned sha256 {decl['binSha256']} != {exp_sha}"),
        ]
        for ok, msg in checks:
            if not ok:
                print(f"FAIL ({bname}): {msg}", file=sys.stderr)
                return 1

        got_sha = exp_sha
        if args.rebuild:
            r_text, r_rodata, r_pad, r_robase, r_img, r_syms = assemble_from_source(
                fw_dir / str(b["source"]),
                has_rodata=int(b["rodata_bytes"]) > 0,  # type: ignore[arg-type]
                rodata_align=rodata_align,
            )
            got_sha = _sha256_bytes(r_img)
            rebuild_checks = [
                (len(r_text) == b["text_bytes"], f"textBytes {len(r_text)} != {b['text_bytes']}"),
                (r_pad == b["pad_bytes"], f"padBytes {r_pad} != {b['pad_bytes']}"),
                (len(r_rodata) == b["rodata_bytes"], f"rodataBytes {len(r_rodata)}"),
                (r_robase == exp_ro_base, f"rodataBase 0x{r_robase:x} != 0x{exp_ro_base:x}"),
                (len(r_img) == img_bytes, f"imageBytes {len(r_img)} != {img_bytes}"),
                (r_syms == exp_syms, "assembled symbols differ from manifest"),
                (got_sha == exp_sha, f"rebuild sha256 {got_sha} != {exp_sha}"),
            ]
            for ok, msg in rebuild_checks:
                if not ok:
                    print(f"FAIL ({bname} --rebuild): {msg}", file=sys.stderr)
                    return 1

        mode = "lean+rebuild" if args.rebuild else "lean"
        print(
            f"  PASS [{mode:12s}] {tname:12s} | {bname:24s} | "
            f"img={img_bytes:4d} + stk={stk_bytes:3d} = {img_bytes + stk_bytes:4d}/4096 | "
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
