#!/usr/bin/env python3
"""
TTIHP27a Compiled-ELF `.text.hot` Extractor for Lean 4 Formal Proof Closure.

Parses a real RV32EMC+Zcb+Zba+Zbb+Zbs+Zbkb+Zbkc+Zicond+BIO-Light ELF32 binary
(`x4pro_companion_fw.elf`), extracts the exact `.text.hot` section bytes,
VMA range `[start, end)`, SHA-256 digest, 128 B I-Cache line boundaries,
mixed 16-bit/32-bit instruction stream, and `.symtab` hot functions, and emits
the Lean 4 data module `Ttihp27aElfHotData.lean`.

Cleanly re-runnable whenever `x4pro_companion_fw.elf` is rebuilt.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import struct
import sys
from pathlib import Path

DEFAULT_ELF = (
    "/usr/local/google/home/andreser/.gemini/jetski/scratch/"
    "baochip_ttihp27a_ereader_pcb/fw/ttihp27a/build/x4pro_companion_fw.elf"
)
DEFAULT_OUT = (
    "/usr/local/google/home/andreser/.gemini/jetski/scratch/"
    "baochip_ttihp27a_ereader_pcb/proofs/ttihp27a/Ttihp27aElfHotData.lean"
)

EM_RISCV = 243
SHT_SYMTAB = 2
STT_FUNC = 2
ICACHE_LINE_BYTES = 128
ICACHE_NUM_LINES = 4


def read_cstr(buf: bytes, off: int) -> str:
    end = buf.find(b"\x00", off)
    if end == -1:
        end = len(buf)
    return buf[off:end].decode("utf-8", errors="replace")


def parse_elf32_hot(elf_path: Path) -> dict:
    blob = elf_path.read_bytes()
    if len(blob) < 52 or blob[:4] != b"\x7fELF":
        raise ValueError(f"Not a valid ELF file: {elf_path}")
    ei_class, ei_data = blob[4], blob[5]
    if ei_class != 1 or ei_data != 1:
        raise ValueError(
            f"Expected ELF32 little-endian (class=1, data=1), got ({ei_class}, {ei_data})"
        )
    e_type, e_machine = struct.unpack_from("<HH", blob, 16)
    if e_machine != EM_RISCV:
        raise ValueError(f"Expected EM_RISCV ({EM_RISCV}), got e_machine={e_machine}")

    (e_shoff,) = struct.unpack_from("<I", blob, 32)
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", blob, 46)
    if e_shoff == 0 or e_shnum == 0:
        raise ValueError("ELF contains no section headers")

    shstr_hdr_off = e_shoff + e_shstrndx * e_shentsize
    _, _, _, _, shstr_off, shstr_sz, _, _, _, _ = struct.unpack_from("<10I", blob, shstr_hdr_off)
    shstr = blob[shstr_off : shstr_off + shstr_sz]

    sections = []
    hot_sec = None
    symtab_sec = None
    for idx in range(e_shnum):
        hdr_off = e_shoff + idx * e_shentsize
        fields = struct.unpack_from("<10I", blob, hdr_off)
        (
            sh_name,
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            sh_info,
            sh_addralign,
            sh_entsize,
        ) = fields
        name = read_cstr(shstr, sh_name)
        sec = {
            "index": idx,
            "name": name,
            "type": sh_type,
            "flags": sh_flags,
            "addr": sh_addr,
            "offset": sh_offset,
            "size": sh_size,
            "link": sh_link,
            "info": sh_info,
            "align": sh_addralign,
            "entsize": sh_entsize,
        }
        sections.append(sec)
        if name == ".text.hot":
            hot_sec = sec
        elif sh_type == SHT_SYMTAB:
            symtab_sec = sec

    if hot_sec is None:
        raise ValueError("Section `.text.hot` not found in ELF")

    hot_start = hot_sec["addr"]
    hot_size = hot_sec["size"]
    hot_end = hot_start + hot_size
    hot_align = hot_sec["align"]
    hot_bytes = blob[hot_sec["offset"] : hot_sec["offset"] + hot_size]
    if len(hot_bytes) != hot_size:
        raise ValueError("Truncated `.text.hot` section in ELF")
    if hot_size == 0 or (hot_size % 2) != 0:
        raise ValueError(f"Invalid `.text.hot` byte length: {hot_size}")

    hot_sha256 = hashlib.sha256(hot_bytes).hexdigest()

    # Decode mixed 16-bit (RV32C/Zcb) + 32-bit instruction stream
    instrs = []
    off = 0
    count_16 = 0
    count_32 = 0
    straddle_4b = 0
    straddle_line = 0
    while off < hot_size:
        vma = hot_start + off
        if off + 2 > hot_size:
            raise ValueError(f"Truncated halfword at offset {off}")
        (lo16,) = struct.unpack_from("<H", hot_bytes, off)
        if (lo16 & 0x3) == 0x3:
            if off + 4 > hot_size:
                raise ValueError(f"Truncated 32-bit instruction at VMA 0x{vma:08x}")
            (word32,) = struct.unpack_from("<I", hot_bytes, off)
            if (vma % 4) != 0:
                straddle_4b += 1
            if (vma // ICACHE_LINE_BYTES) != ((vma + 3) // ICACHE_LINE_BYTES):
                straddle_line += 1
            instrs.append({"kind": "ins32", "vma": vma, "raw": word32})
            count_32 += 1
            off += 4
        else:
            instrs.append({"kind": "ins16", "vma": vma, "raw": lo16})
            count_16 += 1
            off += 2

    # Compute 128 B cache-line boundaries and (set_idx, tag) descriptors
    line_start = hot_start // ICACHE_LINE_BYTES
    line_last = (hot_end - 1) // ICACHE_LINE_BYTES
    line_count = line_last - line_start + 1
    spanned_lines = []
    for line_no in range(line_start, line_last + 1):
        line_addr = line_no * ICACHE_LINE_BYTES
        set_idx = line_no % ICACHE_NUM_LINES  # pc[8:7]
        tag = (line_addr >> 9) & 0xFFF  # pc[20:9]
        spanned_lines.append(
            {
                "line_no": line_no,
                "addr": line_addr,
                "set_idx": set_idx,
                "tag": tag,
            }
        )

    # Extract function symbols inside `.text.hot`
    hot_funcs = []
    if symtab_sec is not None and symtab_sec["entsize"] >= 16:
        str_sec = sections[symtab_sec["link"]]
        strtab = blob[str_sec["offset"] : str_sec["offset"] + str_sec["size"]]
        sym_off = symtab_sec["offset"]
        sym_end = sym_off + symtab_sec["size"]
        entsize = symtab_sec["entsize"]
        while sym_off + 16 <= sym_end:
            st_name, st_value, st_size, st_info, _st_other, st_shndx = struct.unpack_from(
                "<IIIBBH", blob, sym_off
            )
            sym_off += entsize
            st_type = st_info & 0xF
            if (
                st_shndx == hot_sec["index"]
                and st_type == STT_FUNC
                and st_size > 0
                and hot_start <= st_value
                and st_value + st_size <= hot_end
            ):
                hot_funcs.append(
                    {
                        "name": read_cstr(strtab, st_name),
                        "start": st_value,
                        "size": st_size,
                    }
                )
        hot_funcs.sort(key=lambda f: f["start"])

    return {
        "elf_path": str(elf_path),
        "elf_sha256": hashlib.sha256(blob).hexdigest(),
        "hot_start": hot_start,
        "hot_size": hot_size,
        "hot_end": hot_end,
        "hot_align": hot_align,
        "hot_sha256": hot_sha256,
        "line_start": line_start,
        "line_last": line_last,
        "line_count": line_count,
        "spanned_lines": spanned_lines,
        "hot_funcs": hot_funcs,
        "count_total": count_16 + count_32,
        "count_16": count_16,
        "count_32": count_32,
        "straddle_4b": straddle_4b,
        "straddle_line": straddle_line,
        "hot_bytes": list(hot_bytes),
        "instrs": instrs,
    }


def emit_lean_data(info: dict) -> str:
    lines: list[str] = []
    lines.append("/-")
    lines.append("AUTO-GENERATED by `extract_elf_hot_proof.py` — DO NOT HAND-EDIT.")
    lines.append(f"Source ELF      : {info['elf_path']}")
    lines.append(f"ELF SHA-256     : {info['elf_sha256']}")
    lines.append(
        f"`.text.hot` VMA : [0x{info['hot_start']:08X}, 0x{info['hot_end']:08X}) "
        f"({info['hot_size']} B, align={info['hot_align']})"
    )
    lines.append(f"`.text.hot` SHA : {info['hot_sha256']}")
    lines.append(
        f"Instructions    : {info['count_total']} total "
        f"({info['count_16']} x 16-bit RV32C/Zcb, {info['count_32']} x 32-bit; "
        f"{info['straddle_4b']} 4B-unaligned, {info['straddle_line']} 128B-line-straddling)"
    )
    lines.append(
        f"128B Cache Lines: {info['line_count']} lines "
        f"(line #{info['line_start']}..#{info['line_last']})"
    )
    lines.append("-/")
    lines.append("")
    lines.append("set_option autoImplicit false")
    lines.append("")
    lines.append("namespace Ttihp27aElfHotData")
    lines.append("")
    lines.append("/-- Decoded mixed 16-bit (RV32C/Zcb) / 32-bit instruction entry from `.text.hot`. -/")
    lines.append("inductive ElfInstr where")
    lines.append("  | ins16 (vma : Nat) (half : BitVec 16)")
    lines.append("  | ins32 (vma : Nat) (word : BitVec 32)")
    lines.append("  deriving DecidableEq, Repr")
    lines.append("")
    lines.append("def ElfInstr.vma : ElfInstr → Nat")
    lines.append("  | .ins16 v _ => v")
    lines.append("  | .ins32 v _ => v")
    lines.append("")
    lines.append("def ElfInstr.byteLen : ElfInstr → Nat")
    lines.append("  | .ins16 _ _ => 2")
    lines.append("  | .ins32 _ _ => 4")
    lines.append("")
    lines.append("def ElfInstr.isComp : ElfInstr → Bool")
    lines.append("  | .ins16 _ _ => true")
    lines.append("  | .ins32 _ _ => false")
    lines.append("")
    lines.append("def ElfInstr.toBytesLE : ElfInstr → List UInt8")
    lines.append("  | .ins16 _ h =>")
    lines.append("      [ UInt8.ofNat (h.toNat % 256)")
    lines.append("      , UInt8.ofNat ((h.toNat / 256) % 256) ]")
    lines.append("  | .ins32 _ w =>")
    lines.append("      [ UInt8.ofNat (w.toNat % 256)")
    lines.append("      , UInt8.ofNat ((w.toNat / 256) % 256)")
    lines.append("      , UInt8.ofNat ((w.toNat / 65536) % 256)")
    lines.append("      , UInt8.ofNat ((w.toNat / 16777216) % 256) ]")
    lines.append("")
    lines.append("/-- Function symbol metadata extracted from ELF `.symtab` inside `.text.hot`. -/")
    lines.append("structure ElfHotFunc where")
    lines.append("  name      : String")
    lines.append("  startVma  : Nat")
    lines.append("  sizeBytes : Nat")
    lines.append("  deriving DecidableEq, Repr")
    lines.append("")
    lines.append("/-- 128 B I-Cache line descriptor (`pc[8:7]` = 2-bit set index, `pc[20:9]` = 12-bit tag). -/")
    lines.append("structure ElfHotCacheLine where")
    lines.append("  lineNo   : Nat")
    lines.append("  baseAddr : Nat")
    lines.append("  setIdx   : BitVec 2")
    lines.append("  tag      : BitVec 12")
    lines.append("  deriving DecidableEq, Repr")
    lines.append("")
    lines.append(f"def elfHotStart     : Nat    := 0x{info['hot_start']:08X}")
    lines.append(f"def elfHotSize      : Nat    := {info['hot_size']}")
    lines.append(f"def elfHotEnd       : Nat    := 0x{info['hot_end']:08X}")
    lines.append(f"def elfHotAlign     : Nat    := {info['hot_align']}")
    lines.append(f"def elfHotSha256    : String := \"{info['hot_sha256']}\"")
    lines.append(f"def elfHotLineStart : Nat    := {info['line_start']}")
    lines.append(f"def elfHotLineLast  : Nat    := {info['line_last']}")
    lines.append(f"def elfHotLineCount : Nat    := {info['line_count']}")
    lines.append("")

    # Spanned 128 B I-Cache lines
    lines.append("def elfHotSpannedLines : List ElfHotCacheLine := [")
    for idx, ln in enumerate(info["spanned_lines"]):
        comma = "," if idx + 1 < len(info["spanned_lines"]) else ""
        lines.append(
            f"  {{ lineNo := {ln['line_no']}, baseAddr := 0x{ln['addr']:08X}, "
            f"setIdx := {ln['set_idx']}#2, tag := 0x{ln['tag']:03X}#12 }}{comma}"
        )
    lines.append("]")
    lines.append("")

    # Precomputed warmed 4-line direct-mapped I-Cache tag/valid registers (pure literal BitVecs)
    valid_mask = 0
    tags = [0, 0, 0, 0]
    for ln in info["spanned_lines"]:
        s = ln["set_idx"]
        valid_mask |= 1 << s
        tags[s] = ln["tag"]
    lines.append(f"def elfHotWarmIcValid : BitVec 4  := 0x{valid_mask:X}#4")
    for s in range(4):
        lines.append(f"def elfHotWarmIcTag{s}  : BitVec 12 := 0x{tags[s]:03X}#12")
    lines.append("")

    # Hot functions
    lines.append("def elfHotFuncs : List ElfHotFunc := [")
    for idx, fn in enumerate(info["hot_funcs"]):
        comma = "," if idx + 1 < len(info["hot_funcs"]) else ""
        lines.append(
            f"  {{ name := \"{fn['name']}\", startVma := 0x{fn['start']:08X}, "
            f"sizeBytes := {fn['size']} }}{comma}"
        )
    lines.append("]")
    lines.append("")

    # Raw `.text.hot` byte list
    lines.append("def elfHotBytes : List UInt8 := [")
    bs = info["hot_bytes"]
    for row_start in range(0, len(bs), 16):
        chunk = bs[row_start : row_start + 16]
        row_txt = ", ".join(f"0x{b:02X}" for b in chunk)
        comma = "," if row_start + 16 < len(bs) else ""
        lines.append(f"  {row_txt}{comma}")
    lines.append("]")
    lines.append("")
    lines.append("/-- Exact `.text.hot` `ByteArray` image at `baseAddr = BitVec.ofNat 32 elfHotStart`. -/")
    lines.append("def elfHotByteArray : ByteArray := ByteArray.mk #[")
    for row_start in range(0, len(bs), 16):
        chunk = bs[row_start : row_start + 16]
        row_txt = ", ".join(f"0x{b:02X}" for b in chunk)
        comma = "," if row_start + 16 < len(bs) else ""
        lines.append(f"  {row_txt}{comma}")
    lines.append("]")
    lines.append("")

    # Exact mixed 16-bit / 32-bit instruction stream
    lines.append("def elfHotInstrs : List ElfInstr := [")
    instrs = info["instrs"]
    for idx, ins in enumerate(instrs):
        comma = "," if idx + 1 < len(instrs) else ""
        if ins["kind"] == "ins16":
            lines.append(f"  .ins16 0x{ins['vma']:04X} 0x{ins['raw']:04X}#16{comma}")
        else:
            lines.append(f"  .ins32 0x{ins['vma']:04X} 0x{ins['raw']:08X}#32{comma}")
    lines.append("]")
    lines.append("")
    lines.append("end Ttihp27aElfHotData")
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--elf", default=DEFAULT_ELF, help="Path to compiled ELF32 RISC-V binary")
    ap.add_argument("--out", default=DEFAULT_OUT, help="Path to generated Lean 4 data module")
    ap.add_argument("--json", default=None, help="Optional JSON metadata dump path")
    args = ap.parse_args()

    elf_path = Path(args.elf)
    out_path = Path(args.out)

    info = parse_elf32_hot(elf_path)
    lean_src = emit_lean_data(info)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(lean_src, encoding="utf-8")

    if args.json:
        Path(args.json).write_text(json.dumps(info, indent=2) + "\n", encoding="utf-8")

    print(
        f"[extract_elf_hot_proof] ELF={elf_path.name} "
        f".text.hot=[0x{info['hot_start']:08X}, 0x{info['hot_end']:08X}) "
        f"size={info['hot_size']}B align={info['hot_align']} "
        f"lines={info['line_count']} instrs={info['count_total']} "
        f"({info['count_16']}x16b + {info['count_32']}x32b) "
        f"sha256={info['hot_sha256'][:16]}... -> {out_path}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
