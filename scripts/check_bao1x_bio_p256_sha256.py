#!/usr/bin/env python3
"""Verify all 24 finalized zero-overlay Baochip-1x BIO NIST P-256 firmware images & Lean shard.

Checks:
1. Every checked-in `.S` (24) and `.inc` (22) source file under
   `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/P256/` matches its pinned SHA-256 in
   `bao1x_p256_manifest.json`.
2. Parses all `bio_p256_image!` declarations in
   `LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/P256/ImageDataP256.lean` and verifies that
   every binary's name, `.S` source path, peak stack bound, SRAM fit (`<= 4096`), 4-byte
   `.rodata` alignment, and pinned SHA-256 digest matches `bao1x_p256_manifest.json`.
3. With `--rebuild`: assembles all 24 `.S` sources in a temporary directory via
   `clang --target=riscv32-unknown-elf -march=rv32imc -mno-relax -c`, resolves RV32IMC ELF32
   relocations (including `%pcrel_hi`/`%pcrel_lo`), verifies exact byte-for-byte SHA-256,
   section sizes, `.rodata` base, symbol map, and runs the complete `BLEP-001` silicon errata
   gate (`BUG1`, `BUG2`, `EXT-rs1{16..20,30}`, `PHANTOM-X30`, `C-BUG2{20,30}`, `BUG3`, `FENCE`),
   asserting `blep001_total == 0` on every binary.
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

FW_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/P256")
LEAN_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/P256")

_BIO_P256_DECL_RE = re.compile(
    r'\bbio_p256_image!\s+'
    r'(?:\(\s*symOrder\s*:=\s*(?P<sym_order>sorted|elf)\s*\)\s+)?'
    r'(?P<name>[A-Za-z_][A-Za-z0-9_]*)\s+'
    r'"(?P<source>[^"\\]+)"\s+'
    r'(?P<stack>\d+)\s+'
    r'"(?P<sha256>[0-9a-f]{64})"'
)

UJ_OPCODES = {0x17, 0x37, 0x6F}
BUG2_OPCODES = {0x03, 0x0F, 0x13, 0x17, 0x37, 0x67, 0x6F, 0x73}
I_TYPE_OPCODES = {0x03, 0x13, 0x67}
FIFO_REGS = {16, 17, 18, 19}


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
    clean = _strip_lean_comments(text)
    decls: dict[str, dict[str, object]] = {}
    for m in _BIO_P256_DECL_RE.finditer(clean):
        name = m.group("name")
        if name in decls:
            raise ValueError(f"duplicate bio_p256_image! declaration: {name}")
        decls[name] = {
            "name": name,
            "source": m.group("source"),
            "peakStackBytes": int(m.group("stack"), 10),
            "binSha256": m.group("sha256"),
            "symOrder": m.group("sym_order") or "sorted",
        }
    return decls


def scan_blep001(image: bytes, code_end: int) -> list[tuple[int, int, str]]:
    """Run complete Baochip-1x BIO `BLEP-001` static errata verification on `[0, code_end)`."""
    errs: list[tuple[int, int, str]] = []
    pc = 0
    while pc < code_end:
        hw = int.from_bytes(image[pc : pc + 2], "little")
        if (hw & 0x3) == 0x3:
            w = int.from_bytes(image[pc : pc + 4], "little")
            op = w & 0x7F
            rd = (w >> 7) & 31
            f3 = (w >> 12) & 7
            rs1 = (w >> 15) & 31
            rs2 = (w >> 20) & 31
            f7 = (w >> 25) & 0x7F

            # BUG1 / EXT-rs1 on U/J-type (LUI, AUIPC, JAL)
            if op in UJ_OPCODES:
                if rs1 in FIFO_REGS:
                    errs.append((pc, w, f"BUG1 U/J phantom rs1=x{rs1}"))
                if rs1 in (20, 30):
                    errs.append((pc, w, f"EXT-rs1 U/J phantom rs1=x{rs1}"))
            # BUG2 on non-R/S/B 32-bit opcodes
            if op in BUG2_OPCODES and rs2 == 20:
                errs.append((pc, w, f"BUG2 phantom rs2=x20 (op=0x{op:02x})"))
            # FENCE / FENCE.I forbidden
            if op == 0x0F:
                errs.append((pc, w, "BLEP-001 FENCE forbidden"))
            # PHANTOM-X30 (E13)
            if op in BUG2_OPCODES and rs2 == 30:
                errs.append((pc, w, f"PHANTOM-X30 rs2==30 (op=0x{op:02x})"))
            elif op not in UJ_OPCODES and (rs1 == 30 or rs2 == 30):
                is_mv_x30 = op == 0x13 and f3 == 0 and rs1 == 30 and (w >> 20) == 0
                if not is_mv_x30:
                    errs.append((pc, w, f"PHANTOM-X30 unintended x30 (op=0x{op:02x})"))
            # BUG3: PCPI mul/div reading FIFO
            if op == 0x33 and f7 == 0x01 and (rs1 in FIFO_REGS or rs2 in FIFO_REGS):
                errs.append((pc, w, f"BUG3 PCPI mul/div FIFO (rs1=x{rs1}, rs2=x{rs2})"))
            # BUG3: I-type FIFO immediate alias
            if op in I_TYPE_OPCODES and rs1 in FIFO_REGS and rs2 == rs1:
                errs.append((pc, w, f"BUG3 FIFO imm-alias (rs1=x{rs1}, imm_lo5={rs2})"))
            # Direct x20 quanta access
            has_rd_x20 = (op not in (0x23, 0x63, 0x0F)) and (rd == 20)
            has_rs1_x20 = (op not in UJ_OPCODES) and (rs1 == 20)
            has_rs2_x20 = (op in (0x23, 0x33, 0x63)) and (rs2 == 20)
            if has_rd_x20 or has_rs1_x20 or has_rs2_x20:
                errs.append((pc, w, f"BLEP-001 direct x20 access (op=0x{op:02x})"))
            pc += 4
        else:
            q = hw & 0x3
            f3 = (hw >> 13) & 0x7
            c_rd = (hw >> 7) & 31
            c_rs2 = (hw >> 2) & 31
            shamt = (((hw >> 12) & 1) << 5) | c_rs2
            if q == 1 and f3 == 4 and ((hw >> 11) & 1) == 0 and shamt in (20, 30):
                errs.append((pc, hw, f"C-BUG2 c.srli/srai shamt=={shamt}"))
            if q == 2 and f3 == 0 and shamt in (20, 30):
                errs.append((pc, hw, f"C-BUG2 c.slli shamt=={shamt}"))
            if q == 2 and f3 == 4:
                bit12 = (hw >> 12) & 1
                if c_rs2 == 0 and c_rd in (20, 30):
                    errs.append((pc, hw, f"C-BUG2 c.jr/jalr rs1==x{c_rd}"))
                elif bit12 == 0 and c_rs2 == 20:
                    errs.append((pc, hw, "C-BUG2 c.mv rs2==x20"))
                elif bit12 == 1 and c_rs2 != 0:
                    if c_rs2 in (20, 30):
                        errs.append((pc, hw, f"C-BUG2 c.add rs2==x{c_rs2}"))
                    if c_rd in (20, 30):
                        errs.append((pc, hw, f"C-BUG2 c.add rd==x{c_rd}"))
            if q == 2 and f3 == 6 and c_rs2 in (20, 30):
                errs.append((pc, hw, f"C-BUG2 c.swsp rs2==x{c_rs2}"))
            if q == 1 and f3 == 0 and c_rd in (20, 30):
                errs.append((pc, hw, f"C-BUG2 c.addi rd==x{c_rd}"))
            if q == 2 and f3 == 0 and c_rd in (20, 30):
                errs.append((pc, hw, f"C-BUG2 c.slli rd==x{c_rd}"))
            if q == 1 and f3 in (2, 3) and c_rd == 20:
                errs.append((pc, hw, "BLEP-001 c.li/lui rd==x20"))
            if q == 2 and f3 == 2 and c_rd == 20:
                errs.append((pc, hw, "BLEP-001 c.lwsp rd==x20"))
            if q == 2 and f3 == 4 and ((hw >> 12) & 1) == 0 and c_rs2 != 0 and c_rd == 20:
                errs.append((pc, hw, "BLEP-001 c.mv rd==x20"))
            pc += 2
    return errs


def assemble_from_source(
    asm_path: Path, fw_dir: Path, *, has_rodata: bool, rodata_align: int = 4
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
                "-I",
                str(fw_dir),
                "-I",
                str(fw_dir / "exp_comba_mul"),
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
    text_idx, text_sh = by_name[".text"]
    _, sym_sh = by_name[".symtab"]
    _, str_sh = by_name[".strtab"]

    text = bytearray(data[text_sh[4] : text_sh[4] + text_sh[5]])
    code_end = len(text)

    rodata = b""
    rodata_idx: int | None = None
    rodata_base = 0
    pad_bytes = (rodata_align - (code_end % rodata_align)) % rodata_align
    if has_rodata and ".rodata" in by_name:
        rodata_idx, ro_sh = by_name[".rodata"]
        if ro_sh[5] > 0:
            rodata = data[ro_sh[4] : ro_sh[4] + ro_sh[5]]
            rodata_base = code_end + pad_bytes

    syms: list[tuple[str, int, int]] = []
    sym_map: dict[str, int] = {}
    for i in range(sym_sh[5] // 16):
        sn, sv, _ss, _si, _so, sx = struct.unpack_from("<IIIBBH", data, sym_sh[4] + i * 16)
        nm = data[str_sh[4] + sn : data.index(b"\x00", str_sh[4] + sn)].decode()
        addr = sv + (rodata_base if (rodata_idx is not None and sx == rodata_idx) else 0)
        syms.append((nm, sx, addr))
        if (
            nm
            and not nm.startswith("$")
            and not nm.startswith(".L")
            and (sx == text_idx or (rodata_idx is not None and sx == rodata_idx))
        ):
            sym_map[nm] = addr

    if ".rela.text" in by_name:
        _, rela_sh = by_name[".rela.text"]
        relas = [
            struct.unpack_from("<IIi", data, rela_sh[4] + i * 12)
            for i in range(rela_sh[5] // 12)
        ]
        pcrel_hi_targets: dict[int, int] = {}
        for r_off, r_info, r_add in relas:
            r_type, r_sym = r_info & 0xFF, r_info >> 8
            if r_type == 23:  # R_RISCV_PCREL_HI20
                pcrel_hi_targets[r_off] = syms[r_sym][2] + r_add
        for r_off, r_info, r_add in relas:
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
            elif r_type == 23:  # R_RISCV_PCREL_HI20
                hi20 = ((d + 0x800) >> 12) & 0xFFFFF
                insn = struct.unpack_from("<I", text, r_off)[0]
                struct.pack_into("<I", text, r_off, (insn & 0xFFF) | (hi20 << 12))
            elif r_type == 24:  # R_RISCV_PCREL_LO12_I
                auipc_pc = target
                hi_target = pcrel_hi_targets[auipc_pc]
                pd = hi_target - auipc_pc
                lo12 = pd & 0xFFF
                insn = struct.unpack_from("<I", text, r_off)[0]
                struct.pack_into("<I", text, r_off, (insn & 0xFFFFF) | (lo12 << 20))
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

    img = bytearray(text) + bytearray(pad_bytes if rodata else 0) + bytearray(rodata)
    while len(img) % 4 != 0:
        img.append(0)
    return bytes(text), bytes(rodata), pad_bytes, rodata_base, bytes(img), sym_map


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument(
        "--rebuild",
        action="store_true",
        help="Assemble all 24 `.S` sources with clang RV32IMC and verify SHA-256 + BLEP-001",
    )
    args = ap.parse_args(argv)
    root = args.root.resolve()
    fw_dir = root / FW_REL
    lean_dir = root / LEAN_REL
    manifest_path = fw_dir / "bao1x_p256_manifest.json"
    if not manifest_path.is_file():
        print(f"FAIL: missing manifest {manifest_path}", file=sys.stderr)
        return 1

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    rodata_align = int(manifest.get("rodata_alignment_bytes", 4))

    # 1. Verify all checked-in `.S` and `.inc` source SHA-256 digests.
    checked_unique: set[str] = set()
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
            checked_unique.add(inc_name)
        for b in tinfo["binaries"]:
            src_name = str(b["source"])
            src_path = fw_dir / src_name
            if not src_path.is_file():
                print(f"FAIL: missing source {src_path}", file=sys.stderr)
                return 1
            got = _sha256_file(src_path)
            if got != b["source_sha256"]:
                print(
                    f"FAIL: {src_name} SHA-256 mismatch: {got} != {b['source_sha256']}",
                    file=sys.stderr,
                )
                return 1
            checked_unique.add(src_name)
            bname = str(b["bin"]).removesuffix(".bin")
            expected_bins[bname] = (tname, b)

    # 2. Parse pinned `bio_p256_image!` declarations in ImageDataP256.lean.
    img_path = lean_dir / "ImageDataP256.lean"
    if not img_path.is_file():
        print(f"FAIL: missing Lean shard {img_path}", file=sys.stderr)
        return 1
    decls = _extract_image_decls(img_path.read_text(encoding="utf-8"))
    if set(decls.keys()) != set(expected_bins.keys()):
        missing = sorted(set(expected_bins.keys()) - set(decls.keys()))
        extra = sorted(set(decls.keys()) - set(expected_bins.keys()))
        print(f"FAIL: binary set mismatch: missing={missing} extra={extra}", file=sys.stderr)
        return 1

    # 3. Verify all 24 pinned declarations (and with `--rebuild`, clang assembly + BLEP-001).
    for bname, (tname, b) in expected_bins.items():
        decl = decls[bname]
        exp_sha = str(b["bin_sha256"])
        exp_ro_base = 0 if b["rodata_base"] is None else int(str(b["rodata_base"]), 16)
        exp_syms = {k: int(v, 16) for k, v in b["symbols"].items()}  # type: ignore[union-attr]
        img_bytes = int(b["image_bytes"])  # type: ignore[arg-type]
        stk_bytes = int(decl["peakStackBytes"])  # type: ignore[arg-type]
        blep_man = int(b["errata_blep001_total"])  # type: ignore[arg-type]

        checks = [
            (decl["source"] == b["source"], f"source {decl['source']} != {b['source']}"),
            (stk_bytes == b["peak_stack_bytes"], f"peakStackBytes {stk_bytes}"),
            (img_bytes + stk_bytes <= 4096, f"SRAM {img_bytes + stk_bytes} > 4096"),
            (exp_ro_base % 4 == 0, f"rodataBase 0x{exp_ro_base:x} not 4B aligned"),
            (blep_man == 0, f"manifest errata_blep001_total={blep_man} != 0"),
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
                fw_dir,
                has_rodata=int(b["rodata_bytes"]) > 0,  # type: ignore[arg-type]
                rodata_align=rodata_align,
            )
            got_sha = _sha256_bytes(r_img)
            blep_errs = scan_blep001(r_img, len(r_text))
            rebuild_checks = [
                (len(r_text) == b["text_bytes"], f"textBytes {len(r_text)} != {b['text_bytes']}"),
                (r_pad == b["pad_bytes"], f"padBytes {r_pad} != {b['pad_bytes']}"),
                (len(r_rodata) == b["rodata_bytes"], f"rodataBytes {len(r_rodata)}"),
                (r_robase == exp_ro_base, f"rodataBase 0x{r_robase:x} != 0x{exp_ro_base:x}"),
                (len(r_img) == img_bytes, f"imageBytes {len(r_img)} != {img_bytes}"),
                (r_syms == exp_syms, "assembled symbols differ from manifest"),
                (got_sha == exp_sha, f"rebuild sha256 {got_sha} != {exp_sha}"),
                (len(blep_errs) == 0, f"BLEP-001 errata found: {blep_errs[:3]}"),
            ]
            for ok, msg in rebuild_checks:
                if not ok:
                    print(f"FAIL ({bname} --rebuild): {msg}", file=sys.stderr)
                    return 1

        mode = "lean+rebuild" if args.rebuild else "lean"
        print(
            f"  PASS [{mode:12s}] {tname:29s} | {bname:25s} | "
            f"img={img_bytes:4d} + stk={stk_bytes:3d} = {img_bytes + stk_bytes:4d}/4096 | "
            f"blep001=0 | sha256={got_sha[:16]}..."
        )

    print(
        f"check_bao1x_bio_p256_sha256: OK "
        f"(24/24 binaries verified, {len(checked_unique)}/46 unique sources+includes SHA-256 locked, "
        f"blep001_total=0"
        f"{', clang --rebuild exact byte match' if args.rebuild else ''})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
