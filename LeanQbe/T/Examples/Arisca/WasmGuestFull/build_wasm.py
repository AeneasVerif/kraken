#!/usr/bin/env python3
"""On-demand reproducible 0-WASI builder for `arisca_certgen_cpp.wasm`.

Compiles the readable C++20 sources under `WasmGuestFull/{src,wasm_shim}` into
`$ARISCA_WASM_DIR/arisca_certgen_cpp.wasm` (default `/tmp/leanqbe_wasm_arisca_full`),
verifying 0 WASI imports, 0 `Sec 4 (Table)`, 0 `Sec 9 (Elem)`, 0 `call_indirect`,
0 floats/SIMD, full `T/Wasm/Decode.lean` opcode coverage, and deterministic SHA-256.
Never writes any binary artifact inside the git repository.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SRC_DIR = HERE / "src"
SHIM_DIR = HERE / "wasm_shim"
INC_DIR = SHIM_DIR / "include"

DEFAULT_WASM_DIR = Path("/tmp/leanqbe_wasm_arisca_full")
WASM_NAME = "arisca_certgen_cpp.wasm"

SOLVER_SRCS = ("io", "circuit", "poly", "art_emit", "reduce")

COMMON_CLANG_FLAGS = [
    "clang++",
    "--target=wasm32-unknown-unknown",
    "-std=c++20",
    "-Oz",
    "-mllvm",
    "-inline-threshold=0",
    "-Xclang",
    "-fmerge-functions",
    "-mllvm",
    "-enable-merge-functions",
    "-fno-exceptions",
    "-fno-rtti",
    "-ftrivial-auto-var-init=zero",
    "-mno-simd128",
    "-mbulk-memory",
    "-DARISCA_FREESTANDING=1",
    "-Wno-unqualified-std-cast-call",
    "-nostdinc++",
    f"-I{INC_DIR}",
    f"-I{SRC_DIR}",
]

WASM_LD_FLAGS = [
    "wasm-ld",
    "--no-entry",
    "--strip-all",
    "-z",
    "stack-size=1048576",
    "--export=arisca_wasm_solve_aig",
    "--export=arisca_wasm_heap_base",
]

# Exact opcode set supported by LeanQbe/T/Wasm/{Decode,Normalize}.lean
SUPPORTED_SINGLE_OPCODES: set[int] = (
    {
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F,
        0x10, 0x1A, 0x1B,
        0x20, 0x21, 0x22, 0x23, 0x24,
        0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F,
        0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
        0x36, 0x37, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E,
        0x3F, 0x40,
        0x41, 0x42,
        0x45, 0x50,
        0x67, 0x68, 0x69,
        0x79, 0x7A, 0x7B,
        0xA7, 0xAC, 0xAD,
        0xC0, 0xC1, 0xC2, 0xC3, 0xC4,
        0xFC,
    }
    | set(range(0x46, 0x50))   # i32 relops (10)
    | set(range(0x51, 0x5B))   # i64 relops (10)
    | set(range(0x6A, 0x79))   # i32 binops (15)
    | set(range(0x7C, 0x8B))   # i64 binops (15)
)

SUPPORTED_0XFC_SUBOPCODES: set[int] = {0x0A, 0x0B}  # memory.copy, memory.fill


def read_uleb(data: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        b = data[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return val, pos
        shift += 7


def skip_sleb(data: bytes, pos: int) -> int:
    while True:
        b = data[pos]
        pos += 1
        if (b & 0x80) == 0:
            return pos


def parse_sections(data: bytes) -> list[tuple[int, bytes]]:
    if data[:8] != b"\x00asm\x01\x00\x00\x00":
        raise RuntimeError("Invalid Wasm magic/version header")
    pos = 8
    secs: list[tuple[int, bytes]] = []
    while pos < len(data):
        sec_id = data[pos]
        pos += 1
        sec_len, pos = read_uleb(data, pos)
        payload = data[pos : pos + sec_len]
        if len(payload) != sec_len:
            raise RuntimeError(f"Truncated section {sec_id}")
        pos += sec_len
        secs.append((sec_id, payload))
    return secs


def skip_block_type(data: bytes, pos: int) -> int:
    b = data[pos]
    if b in (0x40, 0x7F, 0x7E):
        return pos + 1
    if b in (0x7D, 0x7C, 0x7B):
        raise RuntimeError(f"Unsupported float/SIMD block type {b:#x}")
    return skip_sleb(data, pos)


def scan_expr(data: bytes, pos: int, seen_ops: set[str], depth: int = 1) -> int:
    while depth > 0:
        if pos >= len(data):
            raise RuntimeError("Unexpected EOF inside Wasm expression")
        op = data[pos]
        pos += 1
        if op not in SUPPORTED_SINGLE_OPCODES:
            raise RuntimeError(f"Unsupported Wasm opcode {op:#04x} at offset {pos - 1}")
        if op == 0xFC:
            sub, pos = read_uleb(data, pos)
            if sub not in SUPPORTED_0XFC_SUBOPCODES:
                raise RuntimeError(f"Unsupported 0xFC sub-opcode {sub:#x}")
            seen_ops.add(f"0xfc:{sub:#x}")
            if sub == 0x0A:
                pos += 2  # memory.copy dst_mem, src_mem
            elif sub == 0x0B:
                pos += 1  # memory.fill mem
            continue
        seen_ops.add(f"{op:#04x}")
        if op in (0x02, 0x03, 0x04):
            pos = skip_block_type(data, pos)
            depth += 1
        elif op == 0x0B:
            depth -= 1
        elif op in (0x0C, 0x0D, 0x10, 0x20, 0x21, 0x22, 0x23, 0x24):
            _, pos = read_uleb(data, pos)
        elif op == 0x0E:
            cnt, pos = read_uleb(data, pos)
            for _ in range(cnt + 1):
                _, pos = read_uleb(data, pos)
        elif op in (0x3F, 0x40):
            pos += 1
        elif op in (0x41, 0x42):
            pos = skip_sleb(data, pos)
        elif op in (
            0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F,
            0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
            0x36, 0x37, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E,
        ):
            _, pos = read_uleb(data, pos)  # align
            _, pos = read_uleb(data, pos)  # offset
    return pos


def verify_wasm(data: bytes) -> dict[str, object]:
    secs = parse_sections(data)
    sec_ids = [sid for sid, _ in secs if sid != 0]
    forbidden = set(sec_ids) & {2, 4, 8, 9, 12}
    if forbidden:
        raise RuntimeError(f"Forbidden Wasm sections present: {sorted(forbidden)}")

    sec_map = dict(secs)
    num_types = 0
    max_params = 0
    if 1 in sec_map:
        p = sec_map[1]
        pos = 0
        num_types, pos = read_uleb(p, pos)
        for idx in range(num_types):
            if p[pos] != 0x60:
                raise RuntimeError(f"Bad type tag {p[pos]:#x} at type[{idx}]")
            pos += 1
            np, pos = read_uleb(p, pos)
            max_params = max(max_params, np)
            for _ in range(np):
                if p[pos] not in (0x7F, 0x7E):
                    raise RuntimeError(f"Unsupported param valtype {p[pos]:#x}")
                pos += 1
            nr, pos = read_uleb(p, pos)
            for _ in range(nr):
                if p[pos] not in (0x7F, 0x7E):
                    raise RuntimeError(f"Unsupported result valtype {p[pos]:#x}")
                pos += 1

    exports: list[str] = []
    if 7 in sec_map:
        p = sec_map[7]
        pos = 0
        cnt, pos = read_uleb(p, pos)
        for _ in range(cnt):
            nlen, pos = read_uleb(p, pos)
            name = p[pos : pos + nlen].decode("utf-8")
            pos += nlen
            _kind = p[pos]
            pos += 1
            _, pos = read_uleb(p, pos)
            exports.append(name)
    for req in ("memory", "arisca_wasm_solve_aig", "arisca_wasm_heap_base"):
        if req not in exports:
            raise RuntimeError(f"Missing required export {req!r}; got {exports}")

    num_funcs = 0
    seen_ops: set[str] = set()
    if 10 in sec_map:
        p = sec_map[10]
        pos = 0
        num_funcs, pos = read_uleb(p, pos)
        for fidx in range(num_funcs):
            body_sz, pos = read_uleb(p, pos)
            body_end = pos + body_sz
            n_loc_groups, cur = read_uleb(p, pos)
            for _ in range(n_loc_groups):
                _, cur = read_uleb(p, cur)
                vt = p[cur]
                cur += 1
                if vt not in (0x7F, 0x7E):
                    raise RuntimeError(f"Unsupported local valtype {vt:#x} in fn {fidx}")
            end_cur = scan_expr(p, cur, seen_ops)
            if end_cur != body_end:
                raise RuntimeError(
                    f"Func {fidx} code length mismatch: end={end_cur} != {body_end}"
                )
            pos = body_end

    sha256 = hashlib.sha256(data).hexdigest()
    return {
        "size_bytes": len(data),
        "sha256": sha256,
        "sections": sec_ids,
        "num_types": num_types,
        "num_funcs": num_funcs,
        "max_raw_params": max_params,
        "exports": exports,
        "unique_opcodes": len(seen_ops),
        "supported_opcode_table": len(SUPPORTED_SINGLE_OPCODES) - 1 + len(SUPPORTED_0XFC_SUBOPCODES),
        "wasi_imports": 0,
        "tables": 0,
        "elems": 0,
        "floats_simd": 0,
    }


def compile_wasm(out_wasm: Path) -> bytes:
    out_wasm.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="arisca_t1b_build_", dir=str(out_wasm.parent)) as td:
        td_path = Path(td)
        objs: list[Path] = []
        for name in SOLVER_SRCS:
            obj = td_path / f"{name}.o"
            cmd = COMMON_CLANG_FLAGS + [
                "-Werror=unsafe-buffer-usage",
                "-c",
                str(SRC_DIR / f"{name}.cpp"),
                "-o",
                str(obj),
            ]
            subprocess.run(cmd, check=True)
            objs.append(obj)

        entry_obj = td_path / "wasm_entry.o"
        subprocess.run(
            COMMON_CLANG_FLAGS
            + ["-fno-builtin", "-c", str(SHIM_DIR / "wasm_entry.cpp"), "-o", str(entry_obj)],
            check=True,
        )
        objs.append(entry_obj)

        tmp_wasm = td_path / WASM_NAME
        subprocess.run(
            WASM_LD_FLAGS + [str(o) for o in objs] + ["-o", str(tmp_wasm)],
            check=True,
        )
        data = tmp_wasm.read_bytes()
        verify_wasm(data)
        staged = out_wasm.with_suffix(".wasm.tmp")
        staged.write_bytes(data)
        os.replace(staged, out_wasm)
        return data


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    default_dir = os.environ.get("ARISCA_WASM_DIR", str(DEFAULT_WASM_DIR))
    ap.add_argument("--out-dir", default=default_dir, help="Output directory (never inside repo)")
    ap.add_argument("--verify-deterministic", action="store_true", help="Compile twice and assert byte-identical SHA-256")
    ap.add_argument("--print-path", action="store_true", help="Print only the output .wasm path")
    ap.add_argument("--json", action="store_true", help="Print JSON verification summary")
    args = ap.parse_args()

    out_dir = Path(args.out_dir).resolve()
    out_wasm = out_dir / WASM_NAME
    data = compile_wasm(out_wasm)
    info = verify_wasm(data)
    info["wasm_path"] = str(out_wasm)

    if args.verify_deterministic:
        with tempfile.TemporaryDirectory(prefix="arisca_t1b_det_", dir=str(out_dir)) as td:
            data2 = compile_wasm(Path(td) / WASM_NAME)
            if data2 != data:
                raise RuntimeError("Non-deterministic wasm build detected!")
        info["deterministic"] = True

    if args.print_path:
        print(out_wasm)
    elif args.json:
        print(json.dumps(info, indent=2))
    else:
        print(
            f"[WasmGuestFull] built {out_wasm} ({info['size_bytes']} B, "
            f"{info['num_funcs']} fns, sec={info['sections']}, "
            f"ops={info['unique_opcodes']}/{info['supported_opcode_table']}, "
            f"sha256={info['sha256'][:16]}...)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
