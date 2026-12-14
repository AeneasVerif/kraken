#!/usr/bin/env python3
"""Bare-metal RV32EMC+Zcb+Zba+Zbb+Zbs+Zbkb+Zbkc+Zicond+Zifencei firmware builder."""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SDK_DIR = Path(__file__).resolve().parent
SUITE_ROOT = SDK_DIR.parent


def _resolve_llvm_tool(tool: str) -> str:
    env_dir = os.environ.get("TV0BIO_CLANG_DIR")
    if env_dir:
        cand = Path(env_dir) / tool
        if cand.exists():
            return str(cand)
    google_tc = Path("/google/src/head/depot/google3/third_party/crosstool/v18/stable/toolchain/bin") / tool
    if google_tc.exists():
        return str(google_tc)
    found = shutil.which(tool)
    if found:
        return found
    raise FileNotFoundError(f"LLVM tool '{tool}' not found (set TV0BIO_CLANG_DIR or add LLVM to PATH)")


CLANG = _resolve_llvm_tool("clang")
LLD = _resolve_llvm_tool("ld.lld")
OBJCOPY = _resolve_llvm_tool("llvm-objcopy")
SIZE = _resolve_llvm_tool("llvm-size")
OBJDUMP = _resolve_llvm_tool("llvm-objdump")

MARCH = "rv32emc_zcb_zba_zbb_zbs_zbkb_zbkc_zicond_zifencei"
if not os.environ.get("TV0BIO_NO_SCOPE") and shutil.which("systemd-run"):
    SCOPE = [
        "systemd-run", "--user", "--scope", "--quiet",
        "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "-p", "CPUQuota=200%", "--",
        "nice", "-n", "10",
    ]
else:
    SCOPE = ["nice", "-n", "10"] if shutil.which("nice") else []


def build_firmware(
    name: str,
    src_paths: list[Path],
    out_dir: Path,
    extra_cflags: list[str] | None = None,
    opt: str = "-Os",
    hex_pad_bytes: int = 16384,
) -> dict:
    out_dir.mkdir(parents=True, exist_ok=True)
    extra = list(extra_cflags or [])

    common = [
        "--target=riscv32",
        f"-march={MARCH}",
        "-mabi=ilp32e",
        opt,
        "-ffreestanding",
        "-nostdlib",
        "-fno-builtin",
        "-fno-exceptions",
        "-fno-asynchronous-unwind-tables",
        "-ffunction-sections",
        "-fdata-sections",
        "-mno-relax",
        "-Wall",
        "-Wextra",
        "-Wno-unused-function",
        f"-I{SDK_DIR}",
    ] + extra

    crt_o = out_dir / "crt0.o"
    rt_o = out_dir / "compiler_rt.o"
    objs = [crt_o]

    subprocess.run(SCOPE + [CLANG] + common + ["-c", str(SDK_DIR / "crt0.S"), "-o", str(crt_o)], check=True)
    subprocess.run(SCOPE + [CLANG] + common + ["-c", str(SDK_DIR / "compiler_rt.c"), "-o", str(rt_o)], check=True)

    for idx, src in enumerate(src_paths):
        obj = out_dir / f"{src.stem}_{idx}.o"
        subprocess.run(SCOPE + [CLANG] + common + ["-c", str(src), "-o", str(obj)], check=True)
        objs.append(obj)
    objs.append(rt_o)

    elf = out_dir / f"{name}.elf"
    bin_f = out_dir / f"{name}.bin"
    hex_f = out_dir / f"{name}.hex"
    dis_f = out_dir / f"{name}.dis"

    subprocess.run(
        SCOPE + [
            LLD, "-m", "elf32lriscv", "--gc-sections",
            "-T", str(SDK_DIR / "tv0bio.ld"),
            *[str(o) for o in objs],
            "-o", str(elf),
        ],
        check=True,
    )
    subprocess.run(SCOPE + [OBJCOPY, "-O", "binary", str(elf), str(bin_f)], check=True)

    raw = bin_f.read_bytes()
    pad_len = max(hex_pad_bytes, ((len(raw) + 255) // 256) * 256)
    padded = raw + b"\x00" * (pad_len - len(raw))
    hex_f.write_text("\n".join(f"{b:02x}" for b in padded) + "\n")

    dis = subprocess.check_output(SCOPE + [OBJDUMP, "-d", "-M", "no-aliases", str(elf)], text=True)
    dis_f.write_text(dis)

    sz_out = subprocess.check_output(SCOPE + [SIZE, "-A", str(elf)], text=True)
    secs = {}
    for line in sz_out.splitlines():
        m = re.match(r"^(\.\S+)\s+(\d+)\s+(\d+)", line.strip())
        if m:
            secs[m.group(1)] = int(m.group(2))

    # Extract section sizes including dedicated .text.hot (hard <= 512 B 4-line I-Cache gate!)
    text_boot_b = secs.get(".text.boot", 0)
    text_hot_b = secs.get(".text.hot", 0)
    text_cold_b = secs.get(".text", 0)
    text_b = text_boot_b + text_hot_b + text_cold_b
    rodata_b = secs.get(".rodata", 0)
    data_b = secs.get(".data", 0)
    bss_b = secs.get(".bss", 0)
    dtcm_static = data_b + bss_b
    assert text_hot_b <= 512, f".text.hot overflow: {text_hot_b} > 512 B (4-line I-Cache limit!)"
    assert dtcm_static <= 512, f"D-TCM static overflow: {dtcm_static} > 512 B"

    # Count ISA extensions actually emitted in disassembly
    clmul_cnt = len(re.findall(r"\bclmulh?\b", dis))
    zip_cnt = len(re.findall(r"\b(?:zip|unzip)\b", dis))
    bitmanip_cnt = len(re.findall(r"\b(?:brev8|rev8|packh?|ctz|clz|cpop|(?:min|max)u?|bseti?|bclri?|binvi?|bexti?|rori?|rol|andn|orn|xnor|czero\.\w+|sh[123]add)\b", dis))

    def _rel(p: Path) -> str:
        try:
            return str(p.resolve().relative_to(SUITE_ROOT.resolve()))
        except ValueError:
            return str(p)

    return {
        "name": name,
        "elf": _rel(elf),
        "bin": _rel(bin_f),
        "hex": _rel(hex_f),
        "dis": _rel(dis_f),
        "text_bytes": text_b,
        "text_boot_bytes": text_boot_b,
        "text_hot_bytes": text_hot_b,
        "text_hot_headroom_bytes": 512 - text_hot_b,
        "rodata_bytes": rodata_b,
        "data_bytes": data_b,
        "bss_bytes": bss_b,
        "dtcm_static_bytes": dtcm_static,
        "dtcm_headroom_bytes": 512 - dtcm_static,
        "flash_bytes": len(raw),
        "hex_padded_bytes": pad_len,
        "static_clmul_insns": clmul_cnt,
        "static_zip_unzip_insns": zip_cnt,
        "static_bitmanip_insns": bitmanip_cnt,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--name", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--opt", default="-Os")
    ap.add_argument("--pad", type=int, default=16384)
    ap.add_argument("--cflags", action="append", default=[])
    ap.add_argument("srcs", nargs="+")
    args = ap.parse_args()
    meta = build_firmware(
        name=args.name,
        src_paths=[Path(s) for s in args.srcs],
        out_dir=Path(args.out_dir),
        extra_cflags=args.cflags,
        opt=args.opt,
        hex_pad_bytes=args.pad,
    )
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
