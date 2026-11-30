#!/usr/bin/env python3
"""Verify ELF64 .o hygiene, pure-Lean .a member parity, and exact .text copy in .so."""

from __future__ import annotations

import argparse
import re
import struct
import subprocess
import sys
from pathlib import Path

SYM_RE = re.compile(
    r"^\s*(\d+):\s+([0-9a-fA-F]+)\s+(\d+|0x[0-9a-fA-F]+)\s+"
    r"(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s*(.*)$"
)
SEC_RE = re.compile(
    r"^\s*\[\s*(\d+)\]\s+(\S+)\s+(\S+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)"
)


def read_elf_section_bytes(elf_path: Path, sec_name: str) -> tuple[int, int, bytes]:
    """Return (sh_addr, sh_offset, raw_bytes) for section `sec_name` in ELF64 `elf_path`."""
    raw = elf_path.read_bytes()
    if len(raw) < 64 or raw[:4] != b"\x7fELF" or raw[4] != 2 or raw[5] != 1:
        raise ValueError(f"{elf_path}: not a 64-bit little-endian ELF")
    e_shoff = struct.unpack_from("<Q", raw, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", raw, 58)
    if e_shstrndx >= e_shnum:
        raise ValueError(f"{elf_path}: invalid e_shstrndx")
    shstr_hdr = e_shoff + e_shstrndx * e_shentsize
    shstr_off = struct.unpack_from("<Q", raw, shstr_hdr + 24)[0]
    shstr_sz = struct.unpack_from("<Q", raw, shstr_hdr + 32)[0]
    shstr = raw[shstr_off : shstr_off + shstr_sz]
    for i in range(e_shnum):
        hdr = e_shoff + i * e_shentsize
        name_off = struct.unpack_from("<I", raw, hdr)[0]
        end = shstr.index(b"\x00", name_off)
        nm = shstr[name_off:end].decode("utf-8", errors="replace")
        if nm == sec_name:
            sh_addr = struct.unpack_from("<Q", raw, hdr + 16)[0]
            sh_offset = struct.unpack_from("<Q", raw, hdr + 24)[0]
            sh_size = struct.unpack_from("<Q", raw, hdr + 32)[0]
            return sh_addr, sh_offset, raw[sh_offset : sh_offset + sh_size]
    raise ValueError(f"{elf_path}: section '{sec_name}' not found")


def extract_ar_member(ar_path: Path, member_name: str) -> bytes:
    """Extract member `member_name` from a POSIX `ar` archive."""
    raw = ar_path.read_bytes()
    if not raw.startswith(b"!<arch>\n"):
        raise ValueError(f"{ar_path}: missing POSIX ar magic")
    pos = 8
    target = member_name + "/"
    while pos + 60 <= len(raw):
        hdr = raw[pos : pos + 60]
        if hdr[58:60] != b"`\n":
            raise ValueError(f"{ar_path}: malformed ar member header at offset {pos}")
        nm = hdr[0:16].decode("ascii", errors="replace").strip()
        sz = int(hdr[48:58].decode("ascii").strip())
        data_start = pos + 60
        data_end = data_start + sz
        if nm == target or nm == member_name:
            return raw[data_start:data_end]
        pos = data_end + (sz % 2)
    raise ValueError(f"{ar_path}: member '{member_name}' not found")


def parse_syms(path: Path) -> list[tuple[int, int, str, str, str, str, str]]:
    """Return [(value, size, stype, bind, vis, ndx, name)] from `readelf -sW`."""
    out = subprocess.check_output(["readelf", "-sW", str(path)], text=True)
    syms = []
    in_symtab = False
    for ln in out.splitlines():
        if ln.startswith("Symbol table '.symtab'"):
            in_symtab = True
            continue
        if ln.startswith("Symbol table '") and ".symtab" not in ln:
            in_symtab = False
            continue
        if not in_symtab:
            continue
        m = SYM_RE.match(ln)
        if not m:
            continue
        val = int(m.group(2), 16)
        sz = int(m.group(3), 0)
        syms.append((val, sz, m.group(4), m.group(5), m.group(6), m.group(7), m.group(8).strip()))
    return syms


def check_obj_hygiene(obj_path: Path, exports: list[str], arch: str) -> tuple[bytes, str]:
    """Verify 0 relocs, .note.GNU-stack, STT_FUNC, STV_HIDDEN, and return (.text, first_sym)."""
    rel = subprocess.check_output(["readelf", "-rW", str(obj_path)], text=True)
    if "no relocations" not in rel:
        raise ValueError(f"{obj_path}: expected 0 relocations, got:\n{rel}")

    secs = subprocess.check_output(["readelf", "-SW", str(obj_path)], text=True)
    if ".note.GNU-stack" not in secs:
        raise ValueError(f"{obj_path}: missing .note.GNU-stack section")

    syms = parse_syms(obj_path)
    def_globals = [
        (val, sz, stype, vis, nm)
        for val, sz, stype, bind, vis, ndx, nm in syms
        if bind == "GLOBAL" and ndx != "UND" and nm
    ]
    if not def_globals:
        raise ValueError(f"{obj_path}: no defined global symbols found")

    exp_set = set(exports)
    seen_default: set[str] = set()
    hidden_cnt = 0
    for val, sz, stype, vis, nm in def_globals:
        if stype != "FUNC":
            raise ValueError(f"{obj_path}: symbol '{nm}' has type {stype}, expected FUNC")
        if sz <= 0:
            raise ValueError(f"{obj_path}: symbol '{nm}' has size {sz}, expected > 0")
        if nm in exp_set:
            if vis != "DEFAULT":
                raise ValueError(f"{obj_path}: exported '{nm}' has vis {vis}, expected DEFAULT")
            seen_default.add(nm)
        else:
            if vis != "HIDDEN":
                raise ValueError(f"{obj_path}: internal '{nm}' has vis {vis}, expected HIDDEN")
            hidden_cnt += 1

    missing = exp_set - seen_default
    if missing:
        raise ValueError(f"{obj_path}: missing exported symbols {sorted(missing)}")

    if arch == "arm64":
        map_names = {nm for _, _, _, _, _, _, nm in syms if nm.startswith("$")}
        if "$x" not in map_names:
            raise ValueError(f"{obj_path}: missing AArch64 '$x' mapping symbol")

    first_syms = [nm for val, _, _, _, nm in def_globals if val == 0]
    if not first_syms:
        raise ValueError(f"{obj_path}: no defined function symbol at .text offset 0")

    _, _, text_bytes = read_elf_section_bytes(obj_path, ".text")
    print(
        f"obj hygiene OK ({obj_path.name}: {len(text_bytes)} B .text, 0 relocs, "
        f"{len(seen_default)} GLOBAL DEFAULT FUNC, {hidden_cnt} GLOBAL HIDDEN FUNC, .note.GNU-stack)"
    )
    return text_bytes, first_syms[0]


def check_so_verbatim_text(
    so_path: Path, obj_text: bytes, anchor_sym: str, expected_exports: list[str]
) -> None:
    """Verify .so has GNU_STACK RW, TEXTREL=0, clean dynsym, and exact obj_text bytes."""
    dyn = subprocess.check_output(["readelf", "-d", str(so_path)], text=True)
    if "TEXTREL" in dyn:
        raise ValueError(f"{so_path}: unexpected TEXTREL")

    ph = subprocess.check_output(["readelf", "-lW", str(so_path)], text=True)
    for ln in ph.splitlines():
        if "GNU_STACK" in ln and "RWE" in ln:
            raise ValueError(f"{so_path}: executable GNU_STACK:\n{ln}")

    nm_d = subprocess.check_output(["nm", "-D", "--defined-only", str(so_path)], text=True)
    dynsyms = {ln.split()[-1] for ln in nm_d.splitlines() if ln.strip()}
    for ex in expected_exports:
        if ex not in dynsyms:
            raise ValueError(f"{so_path}: missing dynamic export '{ex}'")

    so_syms = parse_syms(so_path)
    anchor_addrs = [val for val, _, _, _, _, ndx, nm in so_syms if nm == anchor_sym and ndx != "UND"]
    if len(anchor_addrs) != 1:
        raise ValueError(f"{so_path}: expected 1 '{anchor_sym}' in .symtab, found {len(anchor_addrs)}")
    anchor_vma = anchor_addrs[0]
    so_text_vma, _, so_text_bytes = read_elf_section_bytes(so_path, ".text")
    if anchor_vma < so_text_vma:
        raise ValueError(f"{so_path}: anchor VMA {hex(anchor_vma)} < .text VMA {hex(so_text_vma)}")
    rel_off = anchor_vma - so_text_vma
    so_slice = so_text_bytes[rel_off : rel_off + len(obj_text)]
    if so_slice != obj_text:
        mismatch = next((i for i, (a, b) in enumerate(zip(obj_text, so_slice)) if a != b), len(so_slice))
        raise ValueError(
            f"{so_path}: .text slice at {anchor_sym} ({hex(anchor_vma)}) differs from .o "
            f"(obj={len(obj_text)}B, slice={len(so_slice)}B, first diff at +{mismatch})"
        )
    print(
        f"so verbatim .text OK ({so_path.name} @ {anchor_sym}={hex(anchor_vma)}: "
        f"{len(obj_text)} B byte-identical to verified .o, TEXTREL=0, GNU_STACK RW)"
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--arch", required=True, choices=["x64", "arm64"])
    ap.add_argument("--obj", required=True, type=Path)
    ap.add_argument("--export", action="append", required=True, dest="exports")
    ap.add_argument("--ar", type=Path, default=None)
    ap.add_argument("--ar-member", default=None)
    ap.add_argument("--so", type=Path, default=None)
    ap.add_argument("--so-export", action="append", default=[], dest="so_exports")
    ap.add_argument("--ref-obj", type=Path, default=None)
    args = ap.parse_args(argv)

    obj_text, first_sym = check_obj_hygiene(args.obj, args.exports, args.arch)

    if args.ar is not None:
        member = args.ar_member or args.obj.name
        ar_bytes = extract_ar_member(args.ar, member)
        if ar_bytes != args.obj.read_bytes():
            raise SystemExit(
                f"ERROR: archive {args.ar} member '{member}' differs from {args.obj}"
            )
        print(f"ar member parity OK ({args.ar.name}[{member}]: {len(ar_bytes)} B exact)")

    if args.ref_obj is not None:
        _, _, ref_text = read_elf_section_bytes(args.ref_obj, ".text")
        if obj_text != ref_text:
            mismatch = next((i for i, (a, b) in enumerate(zip(obj_text, ref_text)) if a != b), min(len(obj_text), len(ref_text)))
            raise SystemExit(
                f"ERROR: .text mismatch vs reference assembler {args.ref_obj} "
                f"(ours={len(obj_text)}B, ref={len(ref_text)}B, first diff at +{mismatch})"
            )
        print(f"ref assembler .text parity OK ({args.obj.name} == {args.ref_obj.name}: {len(obj_text)} B exact)")

    if args.so is not None:
        check_so_verbatim_text(args.so, obj_text, first_sym, args.so_exports or args.exports)

    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1)
