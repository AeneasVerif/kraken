#!/usr/bin/env python3
"""Differential oracle + ELF64 link/execution verification for Verified Assembler M0 (x86-64)."""

from __future__ import annotations

from pathlib import Path
import sys

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import verify_m0_common as common  # noqa: E402
from verify_m0_common import REPO_ROOT, check_text_eq, run  # noqa: E402

EMIT_LEAN = REPO_ROOT / "test" / "asm_elf64" / "emit_x64_m0_test.lean"

X64_CONFIG = common.M0ArchConfig(
    arch_key="x64",
    tmp_prefix="leanqbe_x64_m0_",
    emit_lean=EMIT_LEAN,
    memory_max="16G",
    unit_stem="unit_x64_m0",
    objcopy_bin="objcopy",
    gas_bin="as",
    llvm_triple="x86_64",
    gcc_bin="gcc",
    ld_bin="ld",
    stage3_label="native x86-64 executions",
)


def extract_text_and_relocs(obj_path: Path, tmp_bin: Path) -> tuple[bytes, str]:
    return common.extract_text_and_relocs(obj_path, tmp_bin, objcopy_bin=X64_CONFIG.objcopy_bin)


def parse_relocs(readelf_r: str) -> list[tuple[int, str, str]]:
    return common.parse_relocs(readelf_r, full_sym=True, sort_out=True)


def verify_elf_symtab(obj_path: Path) -> None:
    common.verify_elf_symtab(obj_path, require_x_mapping=False)


def diff_one(
    stem: str, s_path: Path, lean_o: Path, out_dir: Path, require_both: bool
) -> tuple[int, str]:
    return common.diff_one(
        stem, s_path, lean_o, out_dir, X64_CONFIG, require_both=require_both, check_llvm=True
    )


def link_and_run_native(out_dir: Path, tag: str) -> int:
    return common.link_and_run_harnesses(out_dir, tag, X64_CONFIG)


def main() -> int:
    return common.run_m0_verification(X64_CONFIG)


if __name__ == "__main__":
    sys.exit(main())
