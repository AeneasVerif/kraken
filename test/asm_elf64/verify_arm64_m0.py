#!/usr/bin/env python3
"""Differential oracle + ELF64 link/execution verification for Verified Assembler M0 (AArch64)."""

from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parents[2]
EMIT_LEAN = REPO_ROOT / "test" / "asm_elf64" / "emit_m0_test.lean"


def run(cmd: list[str], *, cwd: Path | None = None, timeout: int = 120) -> str:
    res = subprocess.run(
        cmd, cwd=cwd, capture_output=True, text=True, check=False, timeout=timeout
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"command failed ({res.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res.stdout


def extract_text_and_relocs(obj_path: Path, tmp_bin: Path) -> tuple[bytes, str]:
    run(
        ["aarch64-linux-gnu-objcopy", "-O", "binary", "--only-section=.text", str(obj_path), str(tmp_bin)]
    )
    relocs = run(["readelf", "-rW", str(obj_path)])
    return tmp_bin.read_bytes(), relocs


def parse_relocs(readelf_r: str) -> list[tuple[int, str, str]]:
    out = []
    for line in readelf_r.splitlines():
        m = re.match(r"^\s*([0-9a-fA-F]+)\s+[0-9a-fA-F]+\s+(\S+)\s+[0-9a-fA-F]+\s+(\S+)", line)
        if m:
            out.append((int(m.group(1), 16), m.group(2), m.group(3)))
    return out


def verify_elf_mapping_and_symtab(obj_path: Path) -> None:
    re_s = run(["readelf", "-sW", str(obj_path)])
    entries = []
    for line in re_s.splitlines():
        m = re.match(
            r"^\s*(\d+):\s+([0-9a-fA-F]+)\s+\d+\s+(\S+)\s+(\S+)\s+\S+\s+(\S+)\s*(.*)$",
            line,
        )
        if m:
            entries.append(
                (int(m.group(1)), int(m.group(2), 16), m.group(3), m.group(4), m.group(5), m.group(6).strip())
            )
    assert entries, f"empty symtab in {obj_path}"
    saw_global = False
    has_x = False
    for _, _, _, bind, _, name in entries:
        if bind == "GLOBAL":
            saw_global = True
        elif bind == "LOCAL" and saw_global:
            raise AssertionError(f"LOCAL symbol {name} after GLOBAL in {obj_path}")
        if name == "$x":
            has_x = True
    assert has_x, f"missing $x mapping symbol in {obj_path}"


def diff_one(stem: str, s_path: Path, lean_o: Path, out_dir: Path, check_llvm: bool) -> int:
    gas_o = out_dir / f"{stem}.gas.o"
    run(["aarch64-linux-gnu-as", "-o", str(gas_o), str(s_path)])
    lean_txt, lean_rel = extract_text_and_relocs(lean_o, out_dir / f"{stem}.lean.bin")
    gas_txt, gas_rel = extract_text_and_relocs(gas_o, out_dir / f"{stem}.gas.bin")
    if lean_txt != gas_txt:
        for i in range(0, min(len(lean_txt), len(gas_txt)), 4):
            lw = lean_txt[i:i + 4].hex()
            gw = gas_txt[i:i + 4].hex()
            if lw != gw:
                raise AssertionError(
                    f"{stem}: .text mismatch vs GAS at +0x{i:x}: lean={lw} gas={gw} "
                    f"(len lean={len(lean_txt)} gas={len(gas_txt)})"
                )
        raise AssertionError(f"{stem}: .text length mismatch vs GAS: {len(lean_txt)} vs {len(gas_txt)}")
    if parse_relocs(lean_rel) != parse_relocs(gas_rel):
        raise AssertionError(f"{stem}: reloc mismatch vs GAS:\nlean:\n{lean_rel}\ngas:\n{gas_rel}")
    verify_elf_mapping_and_symtab(lean_o)

    if check_llvm:
        llvm_o = out_dir / f"{stem}.llvm.o"
        run(["llvm-mc", "-triple=aarch64", "-filetype=obj", "-o", str(llvm_o), str(s_path)])
        llvm_txt, llvm_rel = extract_text_and_relocs(llvm_o, out_dir / f"{stem}.llvm.bin")
        if lean_txt != llvm_txt:
            raise AssertionError(
                f"{stem}: .text mismatch vs llvm-mc (len lean={len(lean_txt)} llvm={len(llvm_txt)})"
            )
        if parse_relocs(lean_rel) != parse_relocs(llvm_rel):
            raise AssertionError(f"{stem}: reloc mismatch vs llvm-mc")
    return len(lean_txt)


def link_and_run_qemu(out_dir: Path, tag: str) -> int:
    c_harnesses = [
        ("tracer", REPO_ROOT / "test" / "tracer_main.c"),
        ("ifelse", REPO_ROOT / "test" / "ifelse_main.c"),
        ("sumto", REPO_ROOT / "test" / "sumto_main.c"),
        ("evenodd", REPO_ROOT / "test" / "evenodd_main.c"),
        ("nested", REPO_ROOT / "test" / "nested_main.c"),
        ("swap", REPO_ROOT / "test" / "swap_main.c"),
        ("spill10", REPO_ROOT / "test" / "spill10_main.c"),
        ("callinc", REPO_ROOT / "test" / "callinc_main.c"),
        ("twice", REPO_ROOT / "test" / "twice_main.c"),
        ("sumcall", REPO_ROOT / "test" / "sumcall_main.c"),
        ("uf", REPO_ROOT / "test" / "uf_main.c"),
        ("uf", REPO_ROOT / "test" / "arm64" / "unionfind_main.c"),
        ("lrat_trim", REPO_ROOT / "test" / "lrat_trim_main.c"),
        ("lrat_bytes", REPO_ROOT / "test" / "lrat_bytes_main.c"),
        ("chacha20", REPO_ROOT / "test" / "t_chacha" / "chacha_main.c"),
    ]
    ran = 0
    for name, main_c in c_harnesses:
        obj = out_dir / f"{name}_{tag}.lean.o"
        exe = out_dir / f"{name}_{tag}.exe"
        run(["aarch64-linux-gnu-gcc", "-O1", "-o", str(exe), str(main_c), str(obj)])
        run(["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu", str(exe)], timeout=60)
        ran += 1

    # Bignum links 3 .o files together + test_bignum/bignum_main.c
    bn_objs = [
        str(out_dir / f"{s}_{tag}.lean.o")
        for s in ("bignum_mul4x4", "bignum_add25519", "bignum_sub25519")
    ]
    bn_exe = out_dir / f"bignum_{tag}.exe"
    run(["aarch64-linux-gnu-gcc", "-O1", "-o", str(bn_exe), str(REPO_ROOT / "test" / "t_bignum" / "bignum_main.c"), *bn_objs])
    run(["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu", str(bn_exe)], timeout=60)
    ran += 1

    # Shared library link check via aarch64-linux-gnu-ld -shared on sumto + chacha20 + bignum
    so_path = out_dir / f"m0_test_{tag}.so"
    run([
        "aarch64-linux-gnu-ld", "-shared", "-o", str(so_path),
        str(out_dir / f"sumto_{tag}.lean.o"),
        str(out_dir / f"chacha20_{tag}.lean.o"),
        *bn_objs,
    ])
    dyn = run(["readelf", "--dyn-syms", str(so_path)])
    for sym in ("sumto", "chacha20", "mul4x4", "addMod25519", "subMod25519"):
        assert sym in dyn, f"missing dynamic symbol {sym} in {so_path}"
    return ran


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="leanqbe_arm64_m0_") as td:
        out_dir = Path(td)
        cmd = [
            "timeout", "180",
            "systemd-run", "--user", "--scope", "--slice=leanqbe-builds.slice",
            "-p", "MemoryMax=20G", "-p", "OOMPolicy=kill",
            "env", "LEAN_NUM_THREADS=2",
            "lake", "env", "lean", "--run", str(EMIT_LEAN), str(out_dir),
        ]
        emit_out = run(cmd, cwd=REPO_ROOT, timeout=200)
        print(emit_out.strip())

        # Stage 1: unit_all_m0 vs BOTH GAS and llvm-mc
        unit_bytes = diff_one(
            "unit_all_m0",
            out_dir / "unit_all_m0.s",
            out_dir / "unit_all_m0.lean.o",
            out_dir,
            check_llvm=True,
        )
        print(f"Stage 1 PASS: unit_all_m0 ({unit_bytes} B .text) 100% byte-for-byte identical vs GAS 2.47 and llvm-mc 21.1.8")

        # Stage 2: all 18 suites in noalign + align vs GAS (plus llvm-mc check where no 1-chunk lit pool opt occurs)
        s_files = sorted(p for p in out_dir.glob("*_noalign.s"))
        suite_names = [p.name[:-len("_noalign.s")] for p in s_files]
        total_suite_bytes = 0
        llvm_suites = 0
        for name in suite_names:
            for tag in ("noalign", "align"):
                stem = f"{name}_{tag}"
                # llvm-mc optimizes small 1-chunk `ldr x, =small` to `mov`, so check llvm-mc on suites without `=`:
                s_txt = (out_dir / f"{stem}.s").read_text()
                no_lit = ("=" not in s_txt)
                if no_lit:
                    llvm_suites += 1
                total_suite_bytes += diff_one(
                    stem, out_dir / f"{stem}.s", out_dir / f"{stem}.lean.o", out_dir, check_llvm=no_lit
                )
        print(f"Stage 2 PASS: {len(suite_names)} suites x 2 modes ({total_suite_bytes} B .text) "
              f"100% byte-for-byte identical vs GAS 2.47 (+ {llvm_suites} suite-modes vs llvm-mc 21.1.8)")

        # Stage 3: ELF64 link (gcc + ld -shared + readelf --dyn-syms) + qemu-aarch64 execution
        ran_no = link_and_run_qemu(out_dir, "noalign")
        ran_al = link_and_run_qemu(out_dir, "align")
        print(f"Stage 3 PASS: {ran_no + ran_al} qemu-aarch64 binary executions + ld -shared clean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
