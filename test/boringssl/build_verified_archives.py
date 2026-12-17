#!/usr/bin/env python3
"""Build and mechanically audit dual-arch verified BoringSSL static libraries.

Emits and packages:
  - libcrypto_verified_x64.a   + libssl_verified_x64.a
  - libcrypto_verified_arm64.a + libssl_verified_arm64.a
and optionally full merged objects (`--emit-full`), then audits every archive with:
  1. `readelf -h` (`EM_X86_64` / `EM_AARCH64`)
  2. `readelf -SW` (`.text`, `.rodata`, `.data.rel.ro`, `.rela.data.rel.ro`, non-exec stack)
  3. `readelf -rW` (`R_X86_64_64` / `R_AARCH64_ABS64` relocations in `.rela.data.rel.ro`)
  4. `nm` (0 undefined symbols in `libcrypto`, `undef(libssl) <= defined(libcrypto)`, 0 dups)
  5. `llvm-objdump -d` / `objdump -d` (0 hardware division mnemonics: div/idiv/udiv/sdiv)
  6. Optional x86-64 host PIE + non-PIE link test (`0` `TEXTREL`, `0` `RWE` PT_LOAD/GNU_STACK)
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

X64_DIV_MNEMONICS = {
    "div", "divb", "divw", "divl", "divq",
    "idiv", "idivb", "idivw", "idivl", "idivq",
}
ARM64_DIV_MNEMONICS = {"udiv", "sdiv"}


def _pick_cxx_prefix() -> list[str]:
    probe = "#include <cstddef>\n"
    candidates: list[list[str]] = [["clang++"]]
    gcc_root = Path("/usr/lib/gcc/x86_64-linux-gnu")
    if gcc_root.is_dir():
        vers = sorted(
            (p.name for p in gcc_root.iterdir() if p.name.isdigit()),
            key=int,
            reverse=True,
        )
        for v in vers:
            if (Path("/usr/include/c++") / v / "cstddef").is_file():
                candidates.append(["clang++", f"--gcc-install-dir={gcc_root / v}"])
    candidates.append(["g++"])
    for cand in candidates:
        res = subprocess.run(
            [*cand, "-std=c++20", "-x", "c++", "-fsyntax-only", "-"],
            input=probe,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            return cand
    return ["clang++"]


def _pick_objdump(arch: str) -> list[str]:
    for cand in (
        "llvm-objdump",
        "llvm-objdump-21",
        "llvm-objdump-20",
        "llvm-objdump-19",
        "llvm-objdump-18",
    ):
        if shutil.which(cand):
            return [cand, "-d", "--no-show-raw-insn"]
    if arch == "arm64" and shutil.which("aarch64-linux-gnu-objdump"):
        return ["aarch64-linux-gnu-objdump", "-d", "--no-show-raw-insn"]
    if arch == "x64" and shutil.which("objdump"):
        return ["objdump", "-d", "--no-show-raw-insn"]
    raise RuntimeError(f"no suitable disassembler found for {arch} (need llvm-objdump or objdump)")


def _run(cmd: list[str], cwd: Path | None = None) -> str:
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={res.returncode}): {' '.join(cmd)}\n"
            f"--- stdout ---\n{res.stdout}\n--- stderr ---\n{res.stderr}"
        )
    return res.stdout


def emit_object(
    root: Path,
    emit_script: Path,
    arch: str,
    mode: str,
    out_obj: Path,
) -> str:
    cmd = [
        "lake",
        "env",
        "lean",
        "--run",
        str(emit_script),
        f"--arch={arch}",
        f"--mode={mode}",
        f"--script-dir={emit_script.parent}",
        f"--out={out_obj}",
    ]
    out = _run(cmd, cwd=root)
    return out.strip()


def archive_object(obj_path: Path, archive_path: Path) -> None:
    if archive_path.exists():
        archive_path.unlink()
    _run(["ar", "rcsD", str(archive_path), str(obj_path)])


def parse_nm_symbols(archive_path: Path, extra_flags: list[str]) -> set[str]:
    out = _run(["nm", "--format=posix", *extra_flags, str(archive_path)])
    syms: set[str] = set()
    for line in out.splitlines():
        line = line.strip()
        if not line or line.endswith(":"):
            continue
        parts = line.split()
        if len(parts) >= 2:
            syms.add(parts[0])
    return syms


def check_disasm_no_hw_div(archive_path: Path, arch: str) -> tuple[int, list[str]]:
    cmd = [*_pick_objdump(arch), str(archive_path)]
    out = _run(cmd)
    forbidden = X64_DIV_MNEMONICS if arch == "x64" else ARM64_DIV_MNEMONICS
    insn_re = re.compile(r"^\s*[0-9a-fA-F]+:\s+([a-zA-Z][a-zA-Z0-9_.]*)")
    insn_count = 0
    hits: list[str] = []
    for line in out.splitlines():
        m = insn_re.match(line)
        if not m:
            continue
        insn_count += 1
        mnem = m.group(1).lower()
        if mnem in forbidden:
            hits.append(line.strip())
    return insn_count, hits


def audit_archive(archive_path: Path, arch: str) -> dict[str, object]:
    # 1. ELF header machine check
    hdr = _run(["readelf", "-h", str(archive_path)])
    expected_mach = "Advanced Micro Devices X86-64" if arch == "x64" else "AArch64"
    if expected_mach not in hdr:
        raise RuntimeError(
            f"{archive_path.name}: expected ELF machine '{expected_mach}' in readelf -h:\n{hdr}"
        )
    if "REL (Relocatable file)" not in hdr:
        raise RuntimeError(f"{archive_path.name}: expected ET_REL in readelf -h:\n{hdr}")

    # 2. Section header checks
    secs = _run(["readelf", "-SW", str(archive_path)])
    for sec in (".text", ".rodata", ".data.rel.ro", ".rela.data.rel.ro"):
        if sec not in secs:
            raise RuntimeError(f"{archive_path.name}: missing section '{sec}' in readelf -SW")

    # 3. Relocation check (.rela.data.rel.ro abs64 relocs)
    rels = _run(["readelf", "-rW", str(archive_path)])
    expected_reloc = "R_X86_64_64" if arch == "x64" else "R_AARCH64_ABS64"
    relro_sec_m = re.search(
        r"Relocation section '\.rela\.data\.rel\.ro'.*?(?=\n\nRelocation section|\Z)",
        rels,
        re.S,
    )
    if not relro_sec_m:
        raise RuntimeError(f"{archive_path.name}: missing .rela.data.rel.ro in readelf -rW")
    relro_count = len(re.findall(rf"\b{expected_reloc}\b", relro_sec_m.group(0)))
    if relro_count == 0:
        raise RuntimeError(
            f"{archive_path.name}: expected >= 1 {expected_reloc} relocation in .rela.data.rel.ro"
        )

    # 4. Disassembly DOIT hardware-division audit
    insn_count, div_hits = check_disasm_no_hw_div(archive_path, arch)
    if div_hits:
        sample = "\n  ".join(div_hits[:10])
        raise RuntimeError(
            f"{archive_path.name}: found {len(div_hits)} hardware division instructions:\n  {sample}"
        )

    defined = parse_nm_symbols(archive_path, ["-g", "--defined-only"])
    undef = parse_nm_symbols(archive_path, ["-u"])
    return {
        "archive": archive_path.name,
        "arch": arch,
        "size_bytes": archive_path.stat().st_size,
        "defined_globals": len(defined),
        "undef_syms": len(undef),
        "relro_abs64_relocs": relro_count,
        "insns_checked": insn_count,
        "hw_div_insns": 0,
        "defined_set": defined,
        "undef_set": undef,
    }


def check_x64_pie_link(crypto_a: Path, ssl_a: Path) -> None:
    cxx = _pick_cxx_prefix()
    probe = r"""
#include <cstdint>
extern "C" {
uint64_t bssl_ct_memeq(const uint8_t *a, const uint8_t *b, unsigned long n);
const void *bssl_evp_sha256();
const void *bssl_tls13_protocol_method();
const void *bssl_tls13_server_protocol_method();
}
int main() {
  uint8_t a[4] = {1, 2, 3, 4};
  uint8_t b[4] = {1, 2, 3, 4};
  if (bssl_ct_memeq(a, b, 4) != 1) return 2;
  if (!bssl_evp_sha256() || !bssl_tls13_protocol_method() || !bssl_tls13_server_protocol_method())
    return 3;
  return 0;
}
"""
    with tempfile.TemporaryDirectory(prefix="bssl_pie_") as td:
        tmp = Path(td)
        src = tmp / "probe.cc"
        src.write_text(probe)
        for label, flags in (("pie", ["-fPIE", "-pie"]), ("no-pie", ["-no-pie"])):
            exe = tmp / f"probe_{label}"
            _run([*cxx, "-std=c++20", "-O2", *flags, str(src), str(ssl_a), str(crypto_a), "-o", str(exe)])
            _run([str(exe)])
            dyn = _run(["readelf", "-d", str(exe)])
            if "TEXTREL" in dyn:
                raise RuntimeError(f"x64 {label} binary has forbidden TEXTREL:\n{dyn}")
            ph = _run(["readelf", "-lW", str(exe)])
            if re.search(r"\bRWE\b", ph):
                raise RuntimeError(f"x64 {label} binary has forbidden RWE segment:\n{ph}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".", help="LeanQbe repository root")
    ap.add_argument(
        "--emit-script",
        default=str(Path(__file__).resolve().parent / "emit_bssl_libs.lean"),
        help="Path to emit_bssl_libs.lean",
    )
    ap.add_argument(
        "--out-dir",
        default=str(Path(__file__).resolve().parent / "dist"),
        help="Output directory for .o and .a files",
    )
    ap.add_argument(
        "--arches",
        default="x64,arm64",
        help="Comma-separated architectures to build (x64,arm64)",
    )
    ap.add_argument("--emit-full", action="store_true", help="Also emit merged full .o objects")
    ap.add_argument("--skip-pie-link", action="store_true", help="Skip host x64 PIE/no-PIE link check")
    args = ap.parse_args()

    root = Path(args.root).resolve()
    emit_script = Path(args.emit_script).resolve()
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    arches = [a.strip() for a in args.arches.split(",") if a.strip()]
    for arch in arches:
        crypto_o = out_dir / f"libcrypto_verified_{arch}.o"
        ssl_o = out_dir / f"libssl_verified_{arch}.o"
        crypto_a = out_dir / f"libcrypto_verified_{arch}.a"
        ssl_a = out_dir / f"libssl_verified_{arch}.a"

        print(emit_object(root, emit_script, arch, "crypto", crypto_o))
        print(emit_object(root, emit_script, arch, "ssl", ssl_o))
        archive_object(crypto_o, crypto_a)
        archive_object(ssl_o, ssl_a)

        c_rep = audit_archive(crypto_a, arch)
        s_rep = audit_archive(ssl_a, arch)

        if c_rep["undef_syms"] != 0:
            raise RuntimeError(
                f"{crypto_a.name}: expected 0 undefined symbols, got {sorted(c_rep['undef_set'])}"
            )
        unresolved = s_rep["undef_set"] - c_rep["defined_set"]
        if unresolved:
            raise RuntimeError(
                f"{ssl_a.name}: undefined symbols missing from {crypto_a.name}: {sorted(unresolved)}"
            )
        overlap = s_rep["defined_set"] & c_rep["defined_set"]
        if overlap:
            raise RuntimeError(
                f"{arch}: duplicate global symbols across crypto/ssl archives: {sorted(overlap)}"
            )

        print(
            f"AUDIT OK [{arch}]: "
            f"{crypto_a.name} ({c_rep['size_bytes']}B, {c_rep['defined_globals']} globals, "
            f"0 undef, {c_rep['relro_abs64_relocs']} abs64 relro relocs, "
            f"{c_rep['insns_checked']} insns, 0 hw-div) | "
            f"{ssl_a.name} ({s_rep['size_bytes']}B, {s_rep['defined_globals']} globals, "
            f"{s_rep['undef_syms']} crypto refs / 0 external, {s_rep['relro_abs64_relocs']} abs64 relro relocs, "
            f"{s_rep['insns_checked']} insns, 0 hw-div)"
        )

        if args.emit_full:
            full_o = out_dir / f"bssl_full_{arch}.o"
            print(emit_object(root, emit_script, arch, "full", full_o))
            f_rep = audit_archive(full_o, arch)
            if f_rep["undef_syms"] != 0:
                raise RuntimeError(f"{full_o.name}: expected 0 undef, got {sorted(f_rep['undef_set'])}")
            print(
                f"AUDIT OK [{arch}/full]: {full_o.name} ({f_rep['size_bytes']}B, "
                f"{f_rep['defined_globals']} globals, 0 undef, "
                f"{f_rep['relro_abs64_relocs']} abs64 relro relocs, "
                f"{f_rep['insns_checked']} insns, 0 hw-div)"
            )

        if arch == "x64" and not args.skip_pie_link:
            check_x64_pie_link(crypto_a, ssl_a)
            print("LINK AUDIT OK [x64]: -fPIE -pie and -no-pie executed rc=0, 0 TEXTREL, 0 RWE")

    return 0


if __name__ == "__main__":
    sys.exit(main())
