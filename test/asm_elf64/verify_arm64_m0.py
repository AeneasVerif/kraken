#!/usr/bin/env python3
"""Differential oracle + ELF64 link/execution verification for Verified Assembler M0 (AArch64)."""

from __future__ import annotations

from pathlib import Path
import sys

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import verify_m0_common as common  # noqa: E402
from verify_m0_common import REPO_ROOT, run  # noqa: E402

EMIT_LEAN = REPO_ROOT / "test" / "asm_elf64" / "emit_m0_test.lean"

ARM64_CONFIG = common.M0ArchConfig(
    arch_key="arm64",
    tmp_prefix="leanqbe_arm64_m0_",
    emit_lean=EMIT_LEAN,
    memory_max="20G",
    unit_stem="unit_all_m0",
    objcopy_bin="aarch64-linux-gnu-objcopy",
    gas_bin="aarch64-linux-gnu-as",
    llvm_triple="aarch64",
    gcc_bin="aarch64-linux-gnu-gcc",
    ld_bin="aarch64-linux-gnu-ld",
    run_prefix=("qemu-aarch64", "-L", "/usr/aarch64-linux-gnu"),
    require_x_mapping=True,
    word_step=4,
    slice_bytes=4,
    extra_harnesses=(("uf", REPO_ROOT / "test" / "arm64" / "unionfind_main.c"),),
    stage3_label="qemu-aarch64 binary executions",
)


def extract_text_and_relocs(obj_path: Path, tmp_bin: Path) -> tuple[bytes, str]:
    return common.extract_text_and_relocs(obj_path, tmp_bin, objcopy_bin=ARM64_CONFIG.objcopy_bin)


def parse_relocs(readelf_r: str) -> list[tuple[int, str, str]]:
    return common.parse_relocs(readelf_r, full_sym=False, sort_out=False)


def verify_elf_mapping_and_symtab(obj_path: Path) -> None:
    common.verify_elf_symtab(obj_path, require_x_mapping=True)


def diff_one(stem: str, s_path: Path, lean_o: Path, out_dir: Path, check_llvm: bool) -> int:
    nbytes, _ = common.diff_one(
        stem, s_path, lean_o, out_dir, ARM64_CONFIG, require_both=True, check_llvm=check_llvm
    )
    return nbytes


def link_and_run_qemu(out_dir: Path, tag: str) -> int:
    return common.link_and_run_harnesses(out_dir, tag, ARM64_CONFIG)


def main() -> int:
    return common.run_m0_verification(ARM64_CONFIG)


if __name__ == "__main__":
    sys.exit(main())
