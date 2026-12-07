#!/usr/bin/env python3
"""Reproducible 0-WASI builder for `examples/wasm_sfi_lz4/lz4_guest.c`.

Compiles `lz4_guest.c` to `wasm32-unknown-unknown` with `clang` + `wasm-ld`,
checks 0 WASI imports, 0 tables/elems, 0 floats/SIMD, acyclic call graph, and
full `LeanQbe.T.Wasm.Decode` opcode coverage, and generates
`LeanQbe/T/Examples/WasmShowcase/GuestBytes.lean`.
"""

from __future__ import annotations

import hashlib
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[1]
SRC_C = SCRIPT_DIR / "lz4_guest.c"
OUT_LEAN = REPO_ROOT / "LeanQbe/T/Examples/WasmShowcase/GuestBytes.lean"

FALLBACK_LLVM_BIN = pathlib.Path(
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"
)

EXPORTS = (
    "lz4_compress_block",
    "lz4_decompress_block",
    "lz4_decompress_hostile",
    "lz4_crc32",
    "lz4_roundtrip_check",
)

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
    | set(range(0x46, 0x50))
    | set(range(0x51, 0x5B))
    | set(range(0x6A, 0x79))
    | set(range(0x7C, 0x8B))
)

SUPPORTED_0XFC_SUBOPCODES: set[int] = {0x0A, 0x0B}


def find_wasm_toolchain() -> tuple[str, str]:
    wasm_ld = shutil.which("wasm-ld")
    if wasm_ld:
        ld_dir = pathlib.Path(wasm_ld).resolve().parent
        clang = ld_dir / "clang"
        if clang.is_file():
            return str(clang), wasm_ld
        clang_path = shutil.which("clang")
        if clang_path:
            return clang_path, wasm_ld
    fb_clang = FALLBACK_LLVM_BIN / "clang"
    fb_ld = FALLBACK_LLVM_BIN / "wasm-ld"
    if fb_clang.is_file() and fb_ld.is_file():
        return str(fb_clang), str(fb_ld)
    raise RuntimeError("Could not locate wasm32-capable clang and wasm-ld")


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


def read_sleb(data: bytes, pos: int) -> tuple[int, int]:
    val = 0
    shift = 0
    while True:
        b = data[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        shift += 7
        if (b & 0x80) == 0:
            if b & 0x40:
                val |= -(1 << shift)
            return val, pos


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


def verify_wasm(data: bytes) -> dict[str, object]:
    secs = parse_sections(data)
    sec_ids = [sid for sid, _ in secs if sid != 0]
    forbidden = set(sec_ids) & {2, 4, 8, 9}
    if forbidden:
        raise RuntimeError(f"Forbidden Wasm sections present: {sorted(forbidden)}")
    sec_map = dict(secs)

    types: list[tuple[int, int]] = []
    if 1 in sec_map:
        p = sec_map[1]
        pos = 0
        cnt, pos = read_uleb(p, pos)
        for _ in range(cnt):
            if p[pos] != 0x60:
                raise RuntimeError("Bad func type tag")
            pos += 1
            np, pos = read_uleb(p, pos)
            for _ in range(np):
                if p[pos] not in (0x7F, 0x7E):
                    raise RuntimeError(f"Unsupported param type {p[pos]:#x}")
                pos += 1
            nr, pos = read_uleb(p, pos)
            for _ in range(nr):
                if p[pos] not in (0x7F, 0x7E):
                    raise RuntimeError(f"Unsupported result type {p[pos]:#x}")
                pos += 1
            types.append((np, nr))

    exports: list[str] = []
    if 7 in sec_map:
        p = sec_map[7]
        pos = 0
        cnt, pos = read_uleb(p, pos)
        for _ in range(cnt):
            nlen, pos = read_uleb(p, pos)
            exports.append(p[pos : pos + nlen].decode("utf-8"))
            pos += nlen + 1
            _, pos = read_uleb(p, pos)
    for req in ("memory", *EXPORTS):
        if req not in exports:
            raise RuntimeError(f"Missing export {req!r}; got {exports}")

    seen_ops: set[str] = set()
    adj: list[list[int]] = []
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
                if p[cur] not in (0x7F, 0x7E):
                    raise RuntimeError(f"Unsupported local type {p[cur]:#x}")
                cur += 1
            callees: set[int] = set()
            depth = 1
            while depth > 0:
                op = p[cur]
                cur += 1
                if op not in SUPPORTED_SINGLE_OPCODES:
                    raise RuntimeError(f"Unsupported opcode {op:#04x} in fn {fidx}")
                if op == 0xFC:
                    sub, cur = read_uleb(p, cur)
                    if sub not in SUPPORTED_0XFC_SUBOPCODES:
                        raise RuntimeError(f"Unsupported 0xFC sub-opcode {sub:#x}")
                    seen_ops.add(f"0xfc:{sub:#x}")
                    cur += 2 if sub == 0x0A else 1
                    continue
                seen_ops.add(f"{op:#04x}")
                if op in (0x02, 0x03, 0x04):
                    b = p[cur]
                    if b in (0x40, 0x7F, 0x7E):
                        cur += 1
                    else:
                        _, cur = read_sleb(p, cur)
                    depth += 1
                elif op == 0x0B:
                    depth -= 1
                elif op in (0x0C, 0x0D, 0x20, 0x21, 0x22, 0x23, 0x24):
                    _, cur = read_uleb(p, cur)
                elif op == 0x0E:
                    cnt, cur = read_uleb(p, cur)
                    for _ in range(cnt + 1):
                        _, cur = read_uleb(p, cur)
                elif op == 0x10:
                    cidx, cur = read_uleb(p, cur)
                    callees.add(cidx)
                elif op in (0x3F, 0x40):
                    cur += 1
                elif op in (0x41, 0x42):
                    cur = skip_sleb(p, cur)
                elif op in (
                    0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F,
                    0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
                    0x36, 0x37, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E,
                ):
                    _, cur = read_uleb(p, cur)
                    _, cur = read_uleb(p, cur)
            if cur != body_end:
                raise RuntimeError(f"Func {fidx} end mismatch: {cur} != {body_end}")
            pos = body_end
            adj.append(sorted(callees))

    # Acyclic DFS check
    color = [0] * len(adj)
    for start in range(len(adj)):
        if color[start] != 0:
            continue
        stk = [(start, 0)]
        color[start] = 1
        while stk:
            u, ni = stk[-1]
            if ni < len(adj[u]):
                stk[-1] = (u, ni + 1)
                v = adj[u][ni]
                if color[v] == 1:
                    raise RuntimeError(f"Cycle detected involving function {v}")
                if color[v] == 0:
                    color[v] = 1
                    stk.append((v, 0))
            else:
                color[u] = 2
                stk.pop()

    return {
        "size_bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "sections": sec_ids,
        "num_funcs": len(adj),
        "exports": exports,
        "unique_opcodes": len(seen_ops),
        "adj": adj,
    }


def format_chunks(name: str, data: bytes, chunk_bytes: int = 256) -> tuple[list[str], str]:
    lines: list[str] = []
    chunk_names: list[str] = []
    for idx in range(0, len(data), chunk_bytes):
        sub = data[idx : idx + chunk_bytes]
        cname = f"{name}_c{idx // chunk_bytes}"
        chunk_names.append(cname)
        lines.append(f"def {cname} : ByteArray := ByteArray.mk #[")
        for row_off in range(0, len(sub), 16):
            row = sub[row_off : row_off + 16]
            hexes = ", ".join(f"0x{b:02x}" for b in row)
            comma = "," if row_off + 16 < len(sub) else ""
            lines.append(f"  {hexes}{comma}")
        lines.append("]")
        lines.append("")
    concat_expr = " ++ ".join(chunk_names) if chunk_names else "ByteArray.empty"
    return lines, concat_expr


def wrap_concat(expr: str, max_col: int = 98) -> list[str]:
    parts = expr.split(" ++ ")
    out: list[str] = []
    cur = "  " + parts[0]
    for p in parts[1:]:
        if len(cur) + 4 + len(p) <= max_col:
            cur += " ++ " + p
        else:
            out.append(cur + " ++")
            cur = "  " + p
    out.append(cur)
    return out


def emit_guest_bytes_lean(wasm_bytes: bytes, meta: dict[str, object]) -> None:
    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    c_lines, expr = format_chunks("lz4Chunk", wasm_bytes)
    sha = meta["sha256"]
    nf = meta["num_funcs"]
    nops = meta["unique_opcodes"]
    content = [
        "module",
        "",
        "public import LeanQbe.T.Wasm.Pipeline",
        "",
        "/-!",
        "# Embedded Freestanding C11 LZ4 Block Codec Wasm32 Guest",
        "",
        "Auto-generated by `examples/wasm_sfi_lz4/build_wasm.py` from",
        "`examples/wasm_sfi_lz4/lz4_guest.c` (`0` libc/WASI imports, `0` tables/elems,",
        f"`0` floats/SIMD, `{len(wasm_bytes)}` B `.wasm`, `{nf}` functions, `{nops}` opcodes,",
        f"sha256 `{sha[:16]}...`).",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace LeanQbe.T.Examples.WasmShowcase",
        "",
        "open LeanQbe.T",
        "open LeanQbe.T.Wasm",
        "",
        "@[expose] public section",
        "",
        *c_lines,
        f"/-- Freestanding 0-WASI LZ4 block codec + CRC32 `.wasm` bytes ({len(wasm_bytes)} B). -/",
        "def lz4GuestWasmBytes : ByteArray :=",
        *wrap_concat(expr),
        "",
        "/-- Standard 24-byte `WasmVmCtx` normalization config (`auxBytes = 0`). -/",
        "def lz4WNormCfg : WNormConfig :=",
        "  { isolatedState := false, resetSpOnExportedEntry := true }",
        "",
        "/-- Isolated auxiliary-state normalization config (`auxBytes > 0`). -/",
        "def lz4IsoWNormCfg : WNormConfig :=",
        "  { isolatedState := true, resetSpOnExportedEntry := true }",
        "",
        "/-- Decoded, normalized (`auxBytes = 0`), validated, and lowered LZ4 Wasm module. -/",
        "def lz4LoweredRes : Except String (WModule × Module) :=",
        "  decodeNormalizeAndLowerWasm lz4WNormCfg lz4GuestWasmBytes",
        "",
        "/-- Decoded, normalized (isolated `auxBytes > 0`), validated, and lowered module. -/",
        "def lz4IsoLoweredRes : Except String (WModule × Module) :=",
        "  decodeNormalizeAndLowerWasm lz4IsoWNormCfg lz4GuestWasmBytes",
        "",
        "end",
        "",
        "end LeanQbe.T.Examples.WasmShowcase",
        "",
    ]
    for idx, ln in enumerate(content, 1):
        if len(ln) > 100:
            raise RuntimeError(f"Line {idx} exceeds 100 columns ({len(ln)}): {ln}")
    OUT_LEAN.write_text("\n".join(content), encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(content)} lines)")


def compile_wasm(out_wasm: pathlib.Path | None = None) -> tuple[bytes, dict[str, object]]:
    clang, wasm_ld = find_wasm_toolchain()
    with tempfile.TemporaryDirectory(prefix="lz4_wasm_") as td:
        td_path = pathlib.Path(td)
        obj = td_path / "lz4_guest.o"
        wasm = td_path / "lz4_guest.wasm"
        subprocess.run(
            [
                clang,
                "--target=wasm32-unknown-unknown",
                "-std=c11",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-fno-builtin",
                "-mno-simd128",
                "-mbulk-memory",
                "-c",
                str(SRC_C),
                "-o",
                str(obj),
            ],
            check=True,
        )
        ld_cmd = [
            wasm_ld,
            "--no-entry",
            "--strip-all",
            "--no-stack-first",
            "--global-base=4096",
            "-z",
            "stack-size=32768",
            "--initial-memory=524288",
            *[f"--export={name}" for name in EXPORTS],
            str(obj),
            "-o",
            str(wasm),
        ]
        subprocess.run(ld_cmd, check=True)
        data = wasm.read_bytes()
        meta = verify_wasm(data)
        if out_wasm is not None:
            out_wasm.parent.mkdir(parents=True, exist_ok=True)
            out_wasm.write_bytes(data)
        return data, meta


def main() -> None:
    out_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else None
    data, meta = compile_wasm(out_path)
    print(
        f"lz4_guest.wasm: {meta['size_bytes']} B, sha256={meta['sha256']}, "
        f"funcs={meta['num_funcs']}, ops={meta['unique_opcodes']}, adj={meta['adj']}"
    )
    emit_guest_bytes_lean(data, meta)


if __name__ == "__main__":
    main()
