#!/usr/bin/env python3
"""Bare-metal RV32EMC+Zcb+Zba+Zbb+Zbs+Zbkb+Zbkc+Zicond+Zifencei firmware builder
for TTIHP27a (`tt_um_tv0bio_harvard` Dec-24 `4x2` Opt 9 C1 `2 MiB` XIP linker guard)."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

FW_DIR = Path(__file__).resolve().parent
ROOT = FW_DIR.parent.parent
DEFAULT_SDK_DIR = Path(
    os.environ.get(
        "TV0BIO_SDK_DIR",
        str(Path.home() / "kraken/leanqbe/main/LeanQbe/T/Examples/Quartz/TinySilicon/Tv0BioHarvard/demos/sdk"),
    )
)
DEFAULT_LD = FW_DIR / "tv0bio_opt9_c1.ld"


def _resolve_llvm_tool(tool: str) -> str:
    env_dir = os.environ.get("TV0BIO_CLANG_DIR", str(ROOT / "bin"))
    if env_dir:
        cand = Path(env_dir) / tool
        if cand.exists():
            return str(cand)
    found = shutil.which(tool)
    if found:
        return found
    raise FileNotFoundError(f"LLVM tool '{tool}' not found in TV0BIO_CLANG_DIR={env_dir} or PATH")


CLANG = _resolve_llvm_tool("clang")
LLD = _resolve_llvm_tool("ld.lld")
OBJCOPY = _resolve_llvm_tool("llvm-objcopy")
SIZE = _resolve_llvm_tool("llvm-size")
OBJDUMP = _resolve_llvm_tool("llvm-objdump")

MARCH = "rv32emc_zcb_zba_zbb_zbs_zbkb_zbkc_zicond_zifencei"
MATTR = "--mattr=+m,+c,+zcb,+zba,+zbb,+zbs,+zbkb,+zbkc,+zicond,+zifencei"

if not os.environ.get("TV0BIO_NO_SCOPE") and shutil.which("systemd-run"):
    SCOPE = [
        "systemd-run", "--user", "--scope", "--quiet",
        "-p", "MemoryMax=6G", "-p", "MemorySwapMax=0", "-p", "CPUQuota=400%", "--",
    ]
else:
    SCOPE = []


def build_firmware(
    name: str,
    src_paths: list[Path],
    out_dir: Path,
    sdk_dir: Path = DEFAULT_SDK_DIR,
    ld_script: Path = DEFAULT_LD,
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
        "-Werror",
        "-Wno-unused-function",
        f"-I{sdk_dir}",
    ] + extra

    crt_o = out_dir / "crt0.o"
    rt_o = out_dir / "compiler_rt.o"
    objs = [crt_o]

    subprocess.run(SCOPE + [CLANG] + common + ["-c", str(sdk_dir / "crt0.S"), "-o", str(crt_o)], check=True)
    subprocess.run(SCOPE + [CLANG] + common + ["-c", str(sdk_dir / "compiler_rt.c"), "-o", str(rt_o)], check=True)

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
            "-T", str(ld_script),
            *[str(o) for o in objs],
            "-o", str(elf),
        ],
        check=True,
    )
    subprocess.run(SCOPE + [OBJCOPY, "-O", "binary", str(elf), str(bin_f)], check=True)

    raw = bin_f.read_bytes()
    assert len(raw) <= 0x00200000, f"Opt9-C1: {name}.bin ({len(raw)} B) exceeds 2 MiB XIP window!"
    if hex_pad_bytes == 65536:
        assert len(raw) <= 65536, f"{name}.bin exceeds 64 KiB flash model!"
        padded = raw + (b"\xff" * (65536 - len(raw)))
        hex_lines = [" ".join(f"{b:02x}" for b in padded[i : i + 16]) for i in range(0, 65536, 16)]
        hex_f.write_text("\n".join(hex_lines) + "\n")
        pad_len = 65536
    else:
        pad_len = max(hex_pad_bytes, ((len(raw) + 255) // 256) * 256)
        padded = raw + (b"\x00" * (pad_len - len(raw)))
        hex_f.write_text("\n".join(f"{b:02x}" for b in padded) + "\n")

    dis = subprocess.check_output(SCOPE + [OBJDUMP, "-d", "-M", "no-aliases", MATTR, str(elf)], text=True)
    dis_f.write_text(dis)

    sz_out = subprocess.check_output(SCOPE + [SIZE, "-A", str(elf)], text=True)
    secs = {}
    for line in sz_out.splitlines():
        m = re.match(r"^(\.\S+)\s+(\d+)\s+(\d+)", line.strip())
        if m:
            secs[m.group(1)] = int(m.group(2))

    hot_bin = out_dir / f"{name}.text.hot.bin"
    subprocess.run(
        SCOPE + [OBJCOPY, "-O", "binary", "--only-section=.text.hot", str(elf), str(hot_bin)],
        check=True,
    )
    hot_bytes = hot_bin.read_bytes()
    hot_sha256 = hashlib.sha256(hot_bytes).hexdigest()
    hot_bin.unlink(missing_ok=True)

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

    clmul_cnt = len(re.findall(r"\bclmulh?\b", dis))
    mul_cnt = len(re.findall(r"\bmul\b", dis))
    zip_cnt = len(re.findall(r"\b(?:zip|unzip)\b", dis))
    bitmanip_cnt = len(
        re.findall(
            r"\b(?:brev8|rev8|packh?|ctz|clz|cpop|(?:min|max)u?|bseti?|bclri?|binvi?|bexti?|rori?|rol|andn|orn|xnor|czero\.\w+|sh[123]add)\b",
            dis,
        )
    )

    return {
        "name": name,
        "board_revision": "Rev K",
        "linker_script": str(ld_script),
        "linker_script_sha256": hashlib.sha256(ld_script.read_bytes()).hexdigest(),
        "opt9_c1_xip_limit_bytes": 0x00200000,
        "elf": str(elf),
        "elf_sha256": hashlib.sha256(elf.read_bytes()).hexdigest(),
        "bin": str(bin_f),
        "bin_sha256": hashlib.sha256(raw).hexdigest(),
        "hex": str(hex_f),
        "hex_sha256": hashlib.sha256(hex_f.read_bytes()).hexdigest(),
        "dis": str(dis_f),
        "objdump_mattr": MATTR,
        "text_bytes": text_b,
        "text_boot_bytes": text_boot_b,
        "text_hot_bytes": text_hot_b,
        "text_hot_sha256": hot_sha256,
        "text_hot_headroom_bytes": 512 - text_hot_b,
        "rodata_bytes": rodata_b,
        "data_bytes": data_b,
        "bss_bytes": bss_b,
        "dtcm_static_bytes": dtcm_static,
        "dtcm_headroom_bytes": 512 - dtcm_static,
        "flash_bytes": len(raw),
        "hex_padded_bytes": pad_len,
        "clmul_insns": clmul_cnt,
        "mul_insns": mul_cnt,
        "bitmanip_insns": bitmanip_cnt,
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
    ap.add_argument("--ld-script", default=str(DEFAULT_LD))
    ap.add_argument("--sdk-dir", default=str(DEFAULT_SDK_DIR))
    ap.add_argument("--cflags", action="append", default=[])
    ap.add_argument("srcs", nargs="+")
    args = ap.parse_args()
    meta = build_firmware(
        name=args.name,
        src_paths=[Path(s) for s in args.srcs],
        out_dir=Path(args.out_dir),
        sdk_dir=Path(args.sdk_dir),
        ld_script=Path(args.ld_script),
        extra_cflags=args.cflags,
        opt=args.opt,
        hex_pad_bytes=args.pad,
    )
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
