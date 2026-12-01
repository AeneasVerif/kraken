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
REL_SEC_RE = re.compile(r"^Relocation section '([^']+)'")
REL_ENT_RE = re.compile(
    r"^\s*([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+(\S+)\s+([0-9a-fA-F]+)\s+(\S+)(?:\s+([+-])\s+([0-9a-fA-F]+))?"
)

ALLOWED_RELOC_TYPES: dict[str, set[str]] = {
    "x64": {"R_X86_64_PLT32", "R_X86_64_PC32"},
    "arm64": {"R_AARCH64_CALL26", "R_AARCH64_JUMP26"},
}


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


def parse_relocs_with_addend(path: Path) -> list[tuple[str, int, str, str, int]]:
    """Return [(section, offset, rtype, sym, addend)] from `readelf -rW`."""
    out = subprocess.check_output(["readelf", "-rW", str(path)], text=True)
    if "no relocations" in out:
        return []
    cur_sec = ""
    relocs: list[tuple[str, int, str, str, int]] = []
    for ln in out.splitlines():
        msec = REL_SEC_RE.match(ln.strip())
        if msec:
            cur_sec = msec.group(1)
            continue
        ment = REL_ENT_RE.match(ln)
        if not ment:
            continue
        off = int(ment.group(1), 16)
        rtype = ment.group(3)
        sym = ment.group(5)
        addend = 0
        if ment.group(6) and ment.group(7):
            mag = int(ment.group(7), 16)
            addend = -mag if ment.group(6) == "-" else mag
        relocs.append((cur_sec, off, rtype, sym, addend))
    return relocs


def parse_relocs(path: Path) -> list[tuple[str, int, str, str]]:
    """Return [(section, offset, rtype, sym)] from `readelf -rW`."""
    return [(s, o, t, sym) for s, o, t, sym, _ in parse_relocs_with_addend(path)]


def check_obj_hygiene(
    obj_path: Path,
    exports: list[str],
    arch: str,
    allow_extern_relocs: list[str] | None = None,
) -> tuple[bytes, str, list[tuple[int, str, str]]]:
    """Verify relocs, .note.GNU-stack, STT_FUNC, STV_HIDDEN; return (.text, first_sym, relocs)."""
    allowed_set = set(allow_extern_relocs or [])
    raw_relocs = parse_relocs(obj_path)
    text_relocs: list[tuple[int, str, str]] = []
    if not allowed_set:
        if raw_relocs:
            raise ValueError(f"{obj_path}: expected 0 relocations, got {len(raw_relocs)}")
    else:
        valid_types = ALLOWED_RELOC_TYPES[arch]
        seen_syms: set[str] = set()
        for sec, off, rtype, sym in raw_relocs:
            if sec != ".rela.text":
                raise ValueError(
                    f"{obj_path}: unexpected relocation in section '{sec}' (sym={sym})"
                )
            if rtype not in valid_types:
                raise ValueError(
                    f"{obj_path}: unexpected relocation type '{rtype}' for '{sym}' (arch={arch})"
                )
            if sym not in allowed_set:
                raise ValueError(
                    f"{obj_path}: unexpected relocation symbol '{sym}' "
                    f"(allowed={sorted(allowed_set)})"
                )
            seen_syms.add(sym)
            text_relocs.append((off, rtype, sym))
        missing_relocs = allowed_set - seen_syms
        if missing_relocs:
            raise ValueError(
                f"{obj_path}: expected relocation(s) for {sorted(missing_relocs)}, "
                f"found {sorted(seen_syms)}"
            )

    secs = subprocess.check_output(["readelf", "-SW", str(obj_path)], text=True)
    if ".note.GNU-stack" not in secs:
        raise ValueError(f"{obj_path}: missing .note.GNU-stack section")

    syms = parse_syms(obj_path)
    undef_syms = [nm for _, _, _, _, _, ndx, nm in syms if ndx == "UND" and nm]
    bad_undef = [nm for nm in undef_syms if nm not in allowed_set]
    if bad_undef:
        raise ValueError(f"{obj_path}: unexpected undefined symbol(s) {bad_undef}")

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
        f"obj hygiene OK ({obj_path.name}: {len(text_bytes)} B .text, "
        f"{len(text_relocs)} reloc(s), {len(seen_default)} GLOBAL DEFAULT FUNC, "
        f"{hidden_cnt} GLOBAL HIDDEN FUNC, .note.GNU-stack)"
    )
    return text_bytes, first_syms[0], text_relocs


def check_so_verbatim_text(
    so_path: Path,
    obj_text: bytes,
    anchor_sym: str,
    expected_exports: list[str],
    arch: str = "x64",
    relocs: list[tuple[int, str, str]] | None = None,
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
    if len(so_slice) != len(obj_text):
        raise ValueError(
            f"{so_path}: .text slice at {anchor_sym} truncated "
            f"(obj={len(obj_text)}B, slice={len(so_slice)}B)"
        )

    reloc_list = relocs or []
    patched_bytes: set[int] = set()
    if reloc_list:
        sym_vmas: dict[str, list[int]] = {}
        for val, _, _, _, _, ndx, nm in so_syms:
            if ndx != "UND" and nm:
                sym_vmas.setdefault(nm, []).append(val)
        for r_off, r_type, r_sym in reloc_list:
            if r_off + 4 > len(obj_text):
                raise ValueError(f"{so_path}: relocation offset +{r_off} out of .text bounds")
            cands = sym_vmas.get(r_sym, [])
            if len(cands) != 1:
                raise ValueError(
                    f"{so_path}: expected 1 defined '{r_sym}' in .symtab, found {len(cands)}"
                )
            sym_vma = cands[0]
            if arch == "x64":
                disp = struct.unpack_from("<i", so_slice, r_off)[0]
                target_vma = anchor_vma + r_off + 4 + disp
                if target_vma != sym_vma:
                    raise ValueError(
                        f"{so_path}: x64 reloc '{r_sym}' at +{r_off} resolves to "
                        f"{hex(target_vma)}, expected direct {hex(sym_vma)} (PLT indirection?)"
                    )
            else:
                obj_word = struct.unpack_from("<I", obj_text, r_off)[0]
                so_word = struct.unpack_from("<I", so_slice, r_off)[0]
                if (so_word & 0xFC000000) != (obj_word & 0xFC000000):
                    raise ValueError(
                        f"{so_path}: arm64 reloc '{r_sym}' opcode changed at +{r_off}"
                    )
                imm26 = so_word & 0x03FFFFFF
                if imm26 & 0x02000000:
                    imm26 -= 0x04000000
                target_vma = anchor_vma + r_off + (imm26 << 2)
                if target_vma != sym_vma:
                    raise ValueError(
                        f"{so_path}: arm64 reloc '{r_sym}' at +{r_off} resolves to "
                        f"{hex(target_vma)}, expected direct {hex(sym_vma)} (PLT veneer?)"
                    )
            for b in range(r_off, r_off + 4):
                patched_bytes.add(b)

    if not patched_bytes:
        if so_slice != obj_text:
            mismatch = next((i for i, (a, b) in enumerate(zip(obj_text, so_slice)) if a != b), len(so_slice))
            raise ValueError(
                f"{so_path}: .text slice at {anchor_sym} ({hex(anchor_vma)}) differs from .o "
                f"(obj={len(obj_text)}B, slice={len(so_slice)}B, first diff at +{mismatch})"
            )
    else:
        for i, (a, b) in enumerate(zip(obj_text, so_slice)):
            if i not in patched_bytes and a != b:
                raise ValueError(
                    f"{so_path}: non-reloc .text byte at {anchor_sym}+{i} differs from .o "
                    f"(obj={a:#04x}, so={b:#04x})"
                )
    rel_note = (
        f", {len(reloc_list)} direct PC-rel reloc(s) verified (0 PLT)"
        if reloc_list
        else ""
    )
    print(
        f"so verbatim .text OK ({so_path.name} @ {anchor_sym}={hex(anchor_vma)}: "
        f"{len(obj_text)} B byte-identical to verified .o{rel_note}, TEXTREL=0, GNU_STACK RW)"
    )


def resolve_ref_obj_text(
    ref_obj: Path,
    arch: str,
    ours_relocs: list[tuple[int, str, str]],
) -> tuple[bytes, int]:
    """Read ref_obj .text, resolving intra-object PC-rel relocs (for .globl calls left
    unresolved by llvm-mc/gas) and checking external relocs match `ours_relocs`."""
    _, _, raw_text = read_elf_section_bytes(ref_obj, ".text")
    ref_text = bytearray(raw_text)
    ref_relocs = parse_relocs_with_addend(ref_obj)
    if not ref_relocs and not ours_relocs:
        return bytes(ref_text), 0

    ref_syms = parse_syms(ref_obj)
    def_vals: dict[str, int] = {}
    for val, _, _, _, _, ndx, nm in ref_syms:
        if ndx != "UND" and nm:
            def_vals[nm] = val

    valid_types = ALLOWED_RELOC_TYPES[arch]
    ref_ext: list[tuple[int, str]] = []
    local_resolved = 0
    for sec, r_off, r_type, r_sym, r_addend in ref_relocs:
        if sec != ".rela.text":
            raise ValueError(f"{ref_obj}: unexpected ref reloc in '{sec}' ({r_sym})")
        if r_type not in valid_types:
            raise ValueError(f"{ref_obj}: unexpected ref reloc type '{r_type}' ({r_sym})")
        if r_sym in def_vals:
            if r_off + 4 > len(ref_text):
                raise ValueError(f"{ref_obj}: local reloc +{r_off} out of .text bounds")
            delta = def_vals[r_sym] + r_addend - r_off
            if arch == "x64":
                struct.pack_into("<i", ref_text, r_off, delta)
            else:
                if (delta & 3) != 0:
                    raise ValueError(f"{ref_obj}: unaligned arm64 reloc delta {delta}")
                word = struct.unpack_from("<I", ref_text, r_off)[0]
                word = (word & 0xFC000000) | ((delta >> 2) & 0x03FFFFFF)
                struct.pack_into("<I", ref_text, r_off, word)
            local_resolved += 1
        else:
            ref_ext.append((r_off, r_sym))

    ours_ext = sorted((off, sym) for off, _, sym in ours_relocs)
    if sorted(ref_ext) != ours_ext:
        raise ValueError(
            f"{ref_obj}: external relocs {sorted(ref_ext)} != verified .o {ours_ext}"
        )
    return bytes(ref_text), local_resolved


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--arch", required=True, choices=["x64", "arm64"])
    ap.add_argument("--obj", required=True, type=Path)
    ap.add_argument("--export", action="append", required=True, dest="exports")
    ap.add_argument("--allow-extern-reloc", action="append", default=[], dest="allow_extern_relocs")
    ap.add_argument("--ar", type=Path, default=None)
    ap.add_argument("--ar-member", default=None)
    ap.add_argument("--so", type=Path, default=None)
    ap.add_argument("--so-export", action="append", default=[], dest="so_exports")
    ap.add_argument("--ref-obj", type=Path, default=None)
    args = ap.parse_args(argv)

    obj_text, first_sym, text_relocs = check_obj_hygiene(
        args.obj, args.exports, args.arch, args.allow_extern_relocs
    )

    if args.ar is not None:
        member = args.ar_member or args.obj.name
        ar_bytes = extract_ar_member(args.ar, member)
        if ar_bytes != args.obj.read_bytes():
            raise SystemExit(
                f"ERROR: archive {args.ar} member '{member}' differs from {args.obj}"
            )
        print(f"ar member parity OK ({args.ar.name}[{member}]: {len(ar_bytes)} B exact)")

    if args.ref_obj is not None:
        ref_text, local_res = resolve_ref_obj_text(args.ref_obj, args.arch, text_relocs)
        if obj_text != ref_text:
            mismatch = next((i for i, (a, b) in enumerate(zip(obj_text, ref_text)) if a != b), min(len(obj_text), len(ref_text)))
            raise SystemExit(
                f"ERROR: .text mismatch vs reference assembler {args.ref_obj} "
                f"(ours={len(obj_text)}B, ref={len(ref_text)}B, first diff at +{mismatch})"
            )
        res_note = f", {local_res} intra-.o .globl reloc(s) resolved" if local_res else ""
        print(
            f"ref assembler .text parity OK ({args.obj.name} == {args.ref_obj.name}: "
            f"{len(obj_text)} B exact{res_note})"
        )

    if args.so is not None:
        check_so_verbatim_text(
            args.so,
            obj_text,
            first_sym,
            args.so_exports or args.exports,
            arch=args.arch,
            relocs=text_relocs,
        )

    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1)
