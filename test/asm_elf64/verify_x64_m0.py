#!/usr/bin/env python3
"""Differential oracle + ELF64 link/execution verification for Verified Assembler M0 (x86-64)."""

from __future__ import annotations

from pathlib import Path
import re
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parents[2]
EMIT_LEAN = REPO_ROOT / "test" / "asm_elf64" / "emit_x64_m0_test.lean"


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
    run(["objcopy", "-O", "binary", "--only-section=.text", str(obj_path), str(tmp_bin)])
    relocs = run(["readelf", "-rW", str(obj_path)])
    return tmp_bin.read_bytes(), relocs


def parse_relocs(readelf_r: str) -> list[tuple[int, str, str]]:
    out = []
    for line in readelf_r.splitlines():
        m = re.match(
            r"^\s*([0-9a-fA-F]+)\s+[0-9a-fA-F]+\s+(\S+)\s+[0-9a-fA-F]+\s+(\S+.*)$",
            line,
        )
        if m:
            out.append((int(m.group(1), 16), m.group(2), m.group(3).strip()))
    return sorted(out)


def verify_elf_symtab(obj_path: Path) -> None:
    re_s = run(["readelf", "-sW", str(obj_path)])
    entries = []
    for line in re_s.splitlines():
        m = re.match(
            r"^\s*(\d+):\s+([0-9a-fA-F]+)\s+\d+\s+(\S+)\s+(\S+)\s+\S+\s+(\S+)\s*(.*)$",
            line,
        )
        if m:
            entries.append((int(m.group(1)), m.group(4), m.group(6).strip()))
    assert entries, f"empty symtab in {obj_path}"
    saw_global = False
    for _, bind, name in entries:
        if bind == "GLOBAL":
            saw_global = True
        elif bind == "LOCAL" and saw_global:
            raise AssertionError(f"LOCAL symbol {name} after GLOBAL in {obj_path}")


def check_text_eq(stem: str, oracle: str, lean_txt: bytes, ref_txt: bytes) -> None:
    if lean_txt == ref_txt:
        return
    for i in range(min(len(lean_txt), len(ref_txt))):
        if lean_txt[i] != ref_txt[i]:
            lw = lean_txt[i:i + 16].hex()
            rw = ref_txt[i:i + 16].hex()
            raise AssertionError(
                f"{stem}: .text mismatch vs {oracle} at +0x{i:x}: lean={lw} {oracle}={rw} "
                f"(len lean={len(lean_txt)} {oracle}={len(ref_txt)})"
            )
    raise AssertionError(
        f"{stem}: .text length mismatch vs {oracle}: {len(lean_txt)} vs {len(ref_txt)}"
    )


def diff_one(
    stem: str, s_path: Path, lean_o: Path, out_dir: Path, require_both: bool
) -> tuple[int, str]:
    lean_txt, lean_rel = extract_text_and_relocs(lean_o, out_dir / f"{stem}.lean.bin")
    verify_elf_symtab(lean_o)

    llvm_o = out_dir / f"{stem}.llvm.o"
    run(["llvm-mc", "-triple=x86_64", "-filetype=obj", "-o", str(llvm_o), str(s_path)])
    llvm_txt, llvm_rel = extract_text_and_relocs(llvm_o, out_dir / f"{stem}.llvm.bin")

    gas_o = out_dir / f"{stem}.gas.o"
    run(["as", "-o", str(gas_o), str(s_path)])
    gas_txt, gas_rel = extract_text_and_relocs(gas_o, out_dir / f"{stem}.gas.bin")

    lean_rel_p = parse_relocs(lean_rel)
    llvm_rel_p = parse_relocs(llvm_rel)
    gas_rel_p = parse_relocs(gas_rel)

    if require_both:
        check_text_eq(stem, "llvm-mc", lean_txt, llvm_txt)
        check_text_eq(stem, "GAS", lean_txt, gas_txt)
        if lean_rel_p != llvm_rel_p:
            raise AssertionError(f"{stem}: reloc mismatch vs llvm-mc")
        if lean_rel_p != gas_rel_p:
            raise AssertionError(f"{stem}: reloc mismatch vs GAS")
        return len(lean_txt), "both"

    eq_gas = (lean_txt == gas_txt) and (lean_rel_p == gas_rel_p)
    eq_llvm = (lean_txt == llvm_txt) and (lean_rel_p == llvm_rel_p)
    if not (eq_gas or eq_llvm):
        check_text_eq(stem, "GAS", lean_txt, gas_txt)
        raise AssertionError(f"{stem}: reloc mismatch vs GAS and llvm-mc")
    matched = "both" if (eq_gas and eq_llvm) else ("GAS" if eq_gas else "llvm-mc")
    return len(lean_txt), matched


def link_and_run_native(out_dir: Path, tag: str) -> int:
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
        ("lrat_trim", REPO_ROOT / "test" / "lrat_trim_main.c"),
        ("lrat_bytes", REPO_ROOT / "test" / "lrat_bytes_main.c"),
        ("chacha20", REPO_ROOT / "test" / "t_chacha" / "chacha_main.c"),
    ]
    ran = 0
    for name, main_c in c_harnesses:
        obj = out_dir / f"{name}_{tag}.lean.o"
        exe = out_dir / f"{name}_{tag}.exe"
        run(["gcc", "-O1", "-o", str(exe), str(main_c), str(obj)])
        run([str(exe)], timeout=60)
        ran += 1

    bn_objs = [
        str(out_dir / f"{s}_{tag}.lean.o")
        for s in ("bignum_mul4x4", "bignum_add25519", "bignum_sub25519")
    ]
    bn_exe = out_dir / f"bignum_{tag}.exe"
    bn_main = REPO_ROOT / "test" / "t_bignum" / "bignum_main.c"
    run(["gcc", "-O1", "-o", str(bn_exe), str(bn_main), *bn_objs])
    run([str(bn_exe)], timeout=60)
    ran += 1

    so_path = out_dir / f"m0_test_{tag}.so"
    run([
        "ld", "-shared", "-o", str(so_path),
        str(out_dir / f"sumto_{tag}.lean.o"),
        str(out_dir / f"chacha20_{tag}.lean.o"),
        *bn_objs,
    ])
    dyn = run(["readelf", "--dyn-syms", str(so_path)])
    for sym in ("sumto", "chacha20", "mul4x4", "addMod25519", "subMod25519"):
        assert sym in dyn, f"missing dynamic symbol {sym} in {so_path}"
    return ran


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="leanqbe_x64_m0_") as td:
        out_dir = Path(td)
        cmd = [
            "timeout", "180",
            "systemd-run", "--user", "--scope", "--slice=leanqbe-builds.slice",
            "-p", "MemoryMax=16G", "-p", "OOMPolicy=kill",
            "env", "LEAN_NUM_THREADS=2",
            "lake", "env", "lean", "--run", str(EMIT_LEAN), str(out_dir),
        ]
        emit_out = run(cmd, cwd=REPO_ROOT, timeout=200)
        print(emit_out.strip())

        unit_bytes, _ = diff_one(
            "unit_x64_m0",
            out_dir / "unit_x64_m0.s",
            out_dir / "unit_x64_m0.lean.o",
            out_dir,
            require_both=True,
        )
        print(
            f"Stage 1 PASS: unit_x64_m0 ({unit_bytes} B .text) "
            "100% byte-for-byte identical vs llvm-mc 21.1.8 and GAS 2.47"
        )

        s_files = sorted(p for p in out_dir.glob("*_noalign.s"))
        suite_names = [p.name[:-len("_noalign.s")] for p in s_files]
        total_suite_bytes = 0
        both_cnt = 0
        gas_cnt = 0
        llvm_cnt = 0
        for name in suite_names:
            for tag in ("noalign", "align"):
                stem = f"{name}_{tag}"
                nbytes, matched = diff_one(
                    stem,
                    out_dir / f"{stem}.s",
                    out_dir / f"{stem}.lean.o",
                    out_dir,
                    require_both=(tag == "noalign"),
                )
                total_suite_bytes += nbytes
                if matched == "both":
                    both_cnt += 1
                elif matched == "GAS":
                    gas_cnt += 1
                else:
                    llvm_cnt += 1
        print(
            f"Stage 2 PASS: {len(suite_names)} suites x 2 modes ({total_suite_bytes} B .text) "
            f"100% byte-for-byte identical (both={both_cnt}, GAS={gas_cnt}, llvm-mc={llvm_cnt})"
        )

        ran_no = link_and_run_native(out_dir, "noalign")
        ran_al = link_and_run_native(out_dir, "align")
        print(
            f"Stage 3 PASS: {ran_no + ran_al} native x86-64 executions + ld -shared clean"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
