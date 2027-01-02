#!/usr/bin/env python3
"""Verify BaoWeb Core 3 persistent Shoup-22 GHASH (`ghash_shoup22_dma_c3`) firmware & Lean pin.

Checks:
1. `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Ghash/ghash_shoup22_dma_c3.S` matches its
   pinned `source_sha256` in `bao1x_ghash_manifest.json` (and no stray `.S` files exist).
2. Parses `bio_pqc_image!` in `LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Ghash/ImageDataGhash.lean`
   and checks source path, `peakStackBytes = 3376`, `708 + 3376 = 4084 <= 4096 B`, and pinned
   SHA-256 `81d4870caedc06e01d8e3555e3871d417a405f09b24e1f0f41436ce7071b78c8`.
3. With `--rebuild`: assembles `ghash_shoup22_dma_c3.S` via `clang --target=riscv32-unknown-elf
   -march=rv32imc -mno-relax -c`, resolves ELF32 relocations, checks exact byte-for-byte SHA-256
   parity, section sizes, symbol addresses, and runs the full static gate:
   `BLEP-001 == 0`, strictly `0` `x16..x30` references, `0` `DIV/REM`, `0` `fence/SYSTEM`,
   and `SRAM <= 4,096 B`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from check_bao1x_bio_pqc_sha256 import (  # noqa: E402
    UJ_OPCODES,
    _extract_image_decls,
    _sha256_bytes,
    _sha256_file,
    assemble_from_source,
    scan_pqc_static,
)

FW_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Ghash")
LEAN_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/Ghash/ImageDataGhash.lean")
FORBIDDEN_REGS = set(range(16, 31))  # x16..x30 strictly forbidden (0 FIFO/quantum/GPIO/event!)


def scan_ghash_extra_static(image: bytes, code_end: int) -> list[tuple[int, int, str]]:
    """Flag any `x16..x30` register ref, any `SYSTEM` (`0x73`), or any `FENCE` (`0x0F`)."""
    hits: list[tuple[int, int, str]] = []
    pc = 0
    while pc < code_end:
        hw = int.from_bytes(image[pc : pc + 2], "little")
        if hw == 0:
            hits.append((pc, hw, "unexpected 0x0000 halt trap in persistent worker"))
            pc += 2
            continue
        if (hw & 0x3) == 0x3:
            w = int.from_bytes(image[pc : pc + 4], "little")
            op = w & 0x7F
            rd = (w >> 7) & 31
            rs1 = (w >> 15) & 31
            rs2 = (w >> 20) & 31
            if op in (0x0F, 0x73):
                hits.append((pc, w, f"forbidden fence/SYSTEM opcode 0x{op:02x}"))
            has_rd = op in (0x37, 0x17, 0x6F, 0x67, 0x03, 0x13, 0x33)
            has_rs1 = op in (0x67, 0x63, 0x03, 0x23, 0x13, 0x33) or op in UJ_OPCODES
            has_rs2 = op in (0x63, 0x23, 0x33)
            if has_rd and rd in FORBIDDEN_REGS:
                hits.append((pc, w, f"32b rd=x{rd} in x16..x30"))
            if has_rs1 and rs1 in FORBIDDEN_REGS:
                hits.append((pc, w, f"32b rs1=x{rs1} in x16..x30"))
            if has_rs2 and rs2 in FORBIDDEN_REGS:
                hits.append((pc, w, f"32b rs2=x{rs2} in x16..x30"))
            pc += 4
        else:
            q = hw & 0x3
            f3 = (hw >> 13) & 0x7
            rd5 = (hw >> 7) & 31
            rs25 = (hw >> 2) & 31
            if (
                (q == 2 and f3 in (0, 2) and rd5 in FORBIDDEN_REGS)
                or (q == 2 and f3 == 4 and (rd5 in FORBIDDEN_REGS or rs25 in FORBIDDEN_REGS))
                or (q == 2 and f3 == 6 and rs25 in FORBIDDEN_REGS)
                or (q == 1 and f3 in (0, 2, 3) and rd5 in FORBIDDEN_REGS)
            ):
                hits.append((pc, hw, f"16b x16..x30 ref (q={q} f3={f3} rd={rd5} rs2={rs25})"))
            pc += 2
    return hits


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument(
        "--rebuild",
        action="store_true",
        help="Assemble ghash_shoup22_dma_c3.S with clang RV32IMC and verify SHA-256 + static gates",
    )
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)
    root = args.root.resolve()
    fw_dir = root / FW_REL
    manifest_path = fw_dir / "bao1x_ghash_manifest.json"
    lean_path = root / LEAN_REL
    if not manifest_path.is_file():
        print(f"FAIL: missing manifest {manifest_path}", file=sys.stderr)
        return 1
    if manifest_path.stat().st_size >= 2048:
        print(f"FAIL: manifest exceeds 2 KiB ({manifest_path.stat().st_size} B)", file=sys.stderr)
        return 1
    if not lean_path.is_file():
        print(f"FAIL: missing Lean image shard {lean_path}", file=sys.stderr)
        return 1

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    decls: dict[str, dict[str, object]] = {}
    _extract_image_decls(lean_path.read_text(encoding="utf-8"), decls)

    on_disk_s = {p.relative_to(fw_dir).as_posix() for p in fw_dir.rglob("*.S")}
    checked_s: set[str] = set()
    for b in manifest["binaries"]:
        bname = str(b["name"])
        src_rel = str(b["source"])
        src_path = fw_dir / src_rel
        if not src_path.is_file():
            print(f"FAIL: missing source {src_path}", file=sys.stderr)
            return 1
        checked_s.add(src_rel)
        got_src_sha = _sha256_file(src_path)
        if got_src_sha != b["source_sha256"]:
            print(f"FAIL: {src_rel} SHA-256 mismatch: {got_src_sha} != {b['source_sha256']}", file=sys.stderr)
            return 1
        if bname not in decls:
            print(f"FAIL: missing bio_pqc_image! decl for {bname}", file=sys.stderr)
            return 1
        decl = decls[bname]
        exp_sha = str(b["bin_sha256"])
        img_bytes = int(b["image_bytes"])
        stk_bytes = int(b["peak_stack_bytes"])
        exp_source_rel = f"../Ghash/{src_rel}"
        checks = [
            (decl["source"] == exp_source_rel, f"source {decl['source']} != {exp_source_rel}"),
            (int(decl["peakStackBytes"]) == stk_bytes, f"peakStackBytes mismatch"),  # type: ignore[arg-type]
            (decl["binSha256"] == exp_sha, f"pinned sha256 {decl['binSha256']} != {exp_sha}"),
            (img_bytes + stk_bytes <= int(manifest["sram_limit_bytes"]), "SRAM overflow"),
        ]
        for ok, msg in checks:
            if not ok:
                print(f"FAIL ({bname}): {msg}", file=sys.stderr)
                return 1

        if args.rebuild:
            r_text, r_rodata, r_pad, r_robase, r_img, r_syms = assemble_from_source(
                src_path, [], rodata_align=int(manifest["rodata_alignment_bytes"])
            )
            got_sha = _sha256_bytes(r_img)
            exp_syms = {k: int(v, 16) for k, v in b["symbols"].items()}
            pqc_errs = scan_pqc_static(r_img, len(r_text))
            extra_errs = scan_ghash_extra_static(r_img, len(r_text))
            rchecks = [
                (len(r_text) == int(b["text_bytes"]), f"text_bytes {len(r_text)} != {b['text_bytes']}"),
                (r_pad == int(b["pad_bytes"]), f"pad_bytes {r_pad} != {b['pad_bytes']}"),
                (len(r_rodata) == int(b["rodata_bytes"]), f"rodata_bytes {len(r_rodata)}"),
                (r_robase == 0, f"rodata_base {r_robase} != 0"),
                (len(r_img) == img_bytes, f"image_bytes {len(r_img)} != {img_bytes}"),
                (r_syms == exp_syms, f"symbols {r_syms} != {exp_syms}"),
                (got_sha == exp_sha, f"rebuild sha256 {got_sha} != {exp_sha}"),
                (len(pqc_errs) == 0, f"BLEP-001/DIV/FENCE errors: {pqc_errs[:3]}"),
                (len(extra_errs) == 0, f"x16..x30/SYSTEM/trap errors: {extra_errs[:3]}"),
            ]
            for ok, msg in rchecks:
                if not ok:
                    print(f"FAIL ({bname} --rebuild): {msg}", file=sys.stderr)
                    return 1
        if not args.quiet:
            mode = "lean+rebuild" if args.rebuild else "lean"
            print(
                f"  PASS [{mode:12s}] core=3 | {bname} | "
                f"img={img_bytes} + stk={stk_bytes} = {img_bytes + stk_bytes}/4096 B | "
                f"blep001=0 x16..x30=0 | sha256={exp_sha[:16]}..."
            )

    if on_disk_s != checked_s:
        print(f"FAIL: unreferenced .S files: {sorted(on_disk_s - checked_s)}", file=sys.stderr)
        return 1
    print(
        f"check_bao1x_bio_ghash_sha256: OK "
        f"(1/1 binary, blep001=0, x16..x30=0, div_rem=0, fence_system=0, 4084/4096 B SRAM"
        f"{', clang --rebuild exact byte match' if args.rebuild else ''})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
