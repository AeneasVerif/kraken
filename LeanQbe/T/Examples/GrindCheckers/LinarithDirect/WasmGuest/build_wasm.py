#!/usr/bin/env python3
"""Deterministic 0-WASI builder for `LinarithDirect` Dual-Simplex Wasm32 guest.

Compiles `simplex_wasm_guest.cpp` (`simplex_core.hpp`) via crosstool `clang++` + `wasm-ld`
into `/tmp/leanqbe_linarith_direct_wasm/simplex_guest.wasm` (never writing compiled binaries
into git), verifies:
  - 0 WASI imports (Sec 2), 0 Table (Sec 4), 0 Start (Sec 8), 0 Elem (Sec 9), 0 DataCount (Sec 12)
  - 0 floats/SIMD, full `LeanQbe/T/Wasm/Decode.lean` opcode coverage
  - 0 cyclic SCCs (`cyclic_sccs == 0`)
  - deterministic SHA-256 across rebuilds
and generates `LeanQbe/T/Examples/GrindCheckers/LinarithDirect/GuestBytes.lean`.

Also supports `--test-native` to compile and run a native C++20 ASan/UBSan test suite verifying
every benchmark family (weighted cycles, base-3 3-limb BigNum chains, 4-limb doubling chains,
equalities, SAT rejection, degenerate LPs) against an exact LFK1 checker.
"""

from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[5]
OUT_LEAN = REPO_ROOT / "LeanQbe/T/Examples/GrindCheckers/LinarithDirect/GuestBytes.lean"
TMP_DIR = Path("/tmp/leanqbe_linarith_direct_wasm")

CROSSTOOL_LLVM_BIN = Path(
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"
)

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
    | set(range(0x46, 0x50))   # i32 relops
    | set(range(0x51, 0x5B))   # i64 relops
    | set(range(0x6A, 0x79))   # i32 binops
    | set(range(0x7C, 0x8B))   # i64 binops
)

SUPPORTED_0XFC_SUBOPCODES: set[int] = {0x0A, 0x0B}  # memory.copy, memory.fill


def find_tool(name: str) -> str:
    env_override = os.environ.get(name.upper().replace("-", "_").replace("+", "X"), "").strip()
    if env_override and Path(env_override).exists():
        return env_override
    cand = CROSSTOOL_LLVM_BIN / name
    if cand.exists():
        return str(cand)
    found = shutil.which(name)
    if found:
        return found
    raise RuntimeError(f"Could not find {name} (checked {cand} and PATH)")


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


def parse_block_sig(data: bytes, pos: int, types: list[tuple[int, int]]) -> int:
    b = data[pos]
    if b in (0x40, 0x7F, 0x7E):
        return pos + 1
    if b in (0x7D, 0x7C, 0x7B):
        raise RuntimeError(f"Unsupported float/SIMD block type {b:#x}")
    idx, pos = read_sleb(data, pos)
    if idx < 0 or idx >= len(types):
        raise RuntimeError(f"Invalid block type index {idx}")
    return pos


def scan_expr(
    data: bytes,
    pos: int,
    seen_ops: set[str],
    types: list[tuple[int, int]],
    callees: set[int],
) -> int:
    depth = 1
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
            pos += 2 if sub == 0x0A else 1
            continue
        seen_ops.add(f"{op:#04x}")
        if op in (0x02, 0x03, 0x04):
            pos = parse_block_sig(data, pos, types)
            depth += 1
        elif op == 0x0B:
            depth -= 1
        elif op in (0x0C, 0x0D, 0x20, 0x21, 0x22, 0x23, 0x24):
            _, pos = read_uleb(data, pos)
        elif op == 0x0E:
            cnt, pos = read_uleb(data, pos)
            for _ in range(cnt + 1):
                _, pos = read_uleb(data, pos)
        elif op == 0x10:
            callee, pos = read_uleb(data, pos)
            callees.add(callee)
        elif op in (0x3F, 0x40):
            pos += 1
        elif op in (0x41, 0x42):
            pos = skip_sleb(data, pos)
        elif op in (
            0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F,
            0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
            0x36, 0x37, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E,
        ):
            _, pos = read_uleb(data, pos)
            _, pos = read_uleb(data, pos)
    return pos


def find_cyclic_sccs(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    index_counter = 0
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    tarjan_stk: list[int] = []
    cyclic: list[list[int]] = []
    for start in range(n):
        if indices[start] != -1:
            continue
        call_stk: list[tuple[int, int]] = [(start, 0)]
        indices[start] = lowlink[start] = index_counter
        index_counter += 1
        tarjan_stk.append(start)
        on_stack[start] = True
        while call_stk:
            v, ni = call_stk[-1]
            nbrs = adj[v]
            if ni < len(nbrs):
                call_stk[-1] = (v, ni + 1)
                w = nbrs[ni]
                if w < 0 or w >= n:
                    continue
                if indices[w] == -1:
                    indices[w] = lowlink[w] = index_counter
                    index_counter += 1
                    tarjan_stk.append(w)
                    on_stack[w] = True
                    call_stk.append((w, 0))
                elif on_stack[w] and indices[w] < lowlink[v]:
                    lowlink[v] = indices[w]
            else:
                call_stk.pop()
                if call_stk:
                    parent = call_stk[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == indices[v]:
                    scc: list[int] = []
                    while True:
                        w = tarjan_stk.pop()
                        on_stack[w] = False
                        scc.append(w)
                        if w == v:
                            break
                    if len(scc) > 1 or (len(scc) == 1 and scc[0] in adj[scc[0]]):
                        cyclic.append(scc)
    return cyclic


def verify_wasm(data: bytes) -> dict[str, object]:
    secs = parse_sections(data)
    sec_ids = [sid for sid, _ in secs if sid != 0]
    forbidden = set(sec_ids) & {2, 4, 8, 9, 12}
    if forbidden:
        raise RuntimeError(f"Forbidden Wasm sections present: {sorted(forbidden)}")

    sec_map = dict(secs)
    types: list[tuple[int, int]] = []
    max_params = 0
    if 1 in sec_map:
        p = sec_map[1]
        pos = 0
        num_types, pos = read_uleb(p, pos)
        for _ in range(num_types):
            if p[pos] != 0x60:
                raise RuntimeError(f"Bad type tag {p[pos]:#x}")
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
            types.append((np, nr))

    func_type_idxs: list[int] = []
    if 3 in sec_map:
        p = sec_map[3]
        pos = 0
        nf_sec, pos = read_uleb(p, pos)
        for _ in range(nf_sec):
            ti, pos = read_uleb(p, pos)
            func_type_idxs.append(ti)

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
    for req in ("memory", "simplex_wasm_solve"):
        if req not in exports:
            raise RuntimeError(f"Missing required export {req!r}; got {exports}")

    seen_ops: set[str] = set()
    locals_per_fn: list[int] = []
    adj: list[list[int]] = []
    if 10 in sec_map:
        p = sec_map[10]
        pos = 0
        num_funcs, pos = read_uleb(p, pos)
        for fidx in range(num_funcs):
            np_fn = types[func_type_idxs[fidx]][0] if fidx < len(func_type_idxs) else 0
            body_sz, pos = read_uleb(p, pos)
            body_end = pos + body_sz
            n_loc_groups, cur = read_uleb(p, pos)
            n_locs = np_fn
            for _ in range(n_loc_groups):
                lcnt, cur = read_uleb(p, cur)
                vt = p[cur]
                cur += 1
                if vt not in (0x7F, 0x7E):
                    raise RuntimeError(f"Unsupported local valtype {vt:#x} in fn {fidx}")
                n_locs += lcnt
            callees: set[int] = set()
            end_cur = scan_expr(p, cur, seen_ops, types, callees)
            if end_cur != body_end:
                raise RuntimeError(f"Func {fidx} code length mismatch: {end_cur} != {body_end}")
            locals_per_fn.append(n_locs)
            adj.append(sorted(callees))
            pos = body_end

    cyclic = find_cyclic_sccs(adj)
    if cyclic:
        raise RuntimeError(f"Cyclic Wasm call-graph SCCs detected: {cyclic[:5]}")

    callee_first = all(all(c < i for c in cs) for i, cs in enumerate(adj))

    return {
        "size_bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "sections": sec_ids,
        "num_funcs": len(adj),
        "max_raw_params": max_params,
        "locals_max": max(locals_per_fn) if locals_per_fn else 0,
        "locals_per_fn": locals_per_fn,
        "adj": adj,
        "callee_first": callee_first,
        "exports": exports,
        "unique_opcodes": len(seen_ops),
    }


def encode_uleb(v: int) -> bytes:
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def rewrite_expr_calls(
    data: bytes,
    pos: int,
    types: list[tuple[int, int]],
    old_to_new: list[int],
) -> tuple[bytes, int]:
    out = bytearray()
    depth = 1
    while depth > 0:
        if pos >= len(data):
            raise RuntimeError("Unexpected EOF inside Wasm expression during rewrite")
        start = pos
        op = data[pos]
        pos += 1
        if op == 0xFC:
            sub, pos = read_uleb(data, pos)
            pos += 2 if sub == 0x0A else 1
            out.extend(data[start:pos])
            continue
        if op == 0x10:
            callee, pos = read_uleb(data, pos)
            out.append(0x10)
            out.extend(encode_uleb(old_to_new[callee]))
            continue
        if op in (0x02, 0x03, 0x04):
            pos = parse_block_sig(data, pos, types)
            depth += 1
        elif op == 0x0B:
            depth -= 1
        elif op in (0x0C, 0x0D, 0x20, 0x21, 0x22, 0x23, 0x24):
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
            _, pos = read_uleb(data, pos)
            _, pos = read_uleb(data, pos)
        out.extend(data[start:pos])
    return bytes(out), pos


def topo_order_callee_first(adj: list[list[int]]) -> list[int]:
    """Return new_to_old list so every callee appears strictly before its callers."""
    n = len(adj)
    visited = [0] * n  # 0=unvisited, 1=visiting, 2=done
    order: list[int] = []
    for start in range(n):
        if visited[start] != 0:
            continue
        stk: list[tuple[int, int]] = [(start, 0)]
        visited[start] = 1
        while stk:
            u, ni = stk[-1]
            if ni < len(adj[u]):
                stk[-1] = (u, ni + 1)
                v = adj[u][ni]
                if visited[v] == 1:
                    raise RuntimeError(f"Cycle detected during topo sort: {u} -> {v}")
                if visited[v] == 0:
                    visited[v] = 1
                    stk.append((v, 0))
            else:
                stk.pop()
                visited[u] = 2
                order.append(u)
    return order


def reorder_wasm_callee_first(data: bytes) -> bytes:
    """Reorder functions in a 0-import/0-table/0-elem Wasm binary into callee-first order."""
    info = verify_wasm(data)
    adj: list[list[int]] = info["adj"]  # type: ignore[assignment]
    if info["callee_first"]:
        return data
    new_to_old = topo_order_callee_first(adj)
    n = len(new_to_old)
    old_to_new = [0] * n
    for new_i, old_i in enumerate(new_to_old):
        old_to_new[old_i] = new_i

    secs = parse_sections(data)
    sec_map = dict(secs)
    types: list[tuple[int, int]] = []
    if 1 in sec_map:
        p = sec_map[1]
        pos = 0
        num_types, pos = read_uleb(p, pos)
        for _ in range(num_types):
            pos += 1  # 0x60
            np, pos = read_uleb(p, pos)
            pos += np
            nr, pos = read_uleb(p, pos)
            pos += nr
            types.append((np, nr))

    out = bytearray(b"\x00asm\x01\x00\x00\x00")
    for sid, payload in secs:
        if sid == 0:
            continue  # drop custom sections
        if sid == 3:
            pos = 0
            nf, pos = read_uleb(payload, pos)
            tidxs = []
            for _ in range(nf):
                ti, pos = read_uleb(payload, pos)
                tidxs.append(ti)
            new_p = bytearray(encode_uleb(nf))
            for old_i in new_to_old:
                new_p.extend(encode_uleb(tidxs[old_i]))
            payload = bytes(new_p)
        elif sid == 7:
            pos = 0
            cnt, pos = read_uleb(payload, pos)
            new_p = bytearray(encode_uleb(cnt))
            for _ in range(cnt):
                nlen, pos = read_uleb(payload, pos)
                name_bs = payload[pos : pos + nlen]
                pos += nlen
                kind = payload[pos]
                pos += 1
                idx_val, pos = read_uleb(payload, pos)
                if kind == 0:
                    idx_val = old_to_new[idx_val]
                new_p.extend(encode_uleb(nlen))
                new_p.extend(name_bs)
                new_p.append(kind)
                new_p.extend(encode_uleb(idx_val))
            payload = bytes(new_p)
        elif sid == 10:
            pos = 0
            nf, pos = read_uleb(payload, pos)
            raw_bodies: list[bytes] = []
            for _ in range(nf):
                bsz, pos = read_uleb(payload, pos)
                body = payload[pos : pos + bsz]
                pos += bsz
                # Split local decls prefix from instruction stream.
                cur = 0
                n_lg, cur = read_uleb(body, cur)
                for _ in range(n_lg):
                    _, cur = read_uleb(body, cur)
                    cur += 1
                loc_prefix = body[:cur]
                rewritten_expr, end_cur = rewrite_expr_calls(body, cur, types, old_to_new)
                if end_cur != len(body):
                    raise RuntimeError(f"Body rewrite length mismatch: {end_cur} != {len(body)}")
                raw_bodies.append(loc_prefix + rewritten_expr)
            new_p = bytearray(encode_uleb(nf))
            for old_i in new_to_old:
                b = raw_bodies[old_i]
                new_p.extend(encode_uleb(len(b)))
                new_p.extend(b)
            payload = bytes(new_p)
        out.append(sid)
        out.extend(encode_uleb(len(payload)))
        out.extend(payload)
    res = bytes(out)
    info2 = verify_wasm(res)
    if not info2["callee_first"]:
        raise RuntimeError("Reordered wasm still not callee-first!")
    return res


def compile_wasm(out_wasm: Path, opt: str) -> bytes:
    clangxx = find_tool("clang++")
    wasm_ld = find_tool("wasm-ld")
    out_wasm.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="lfk_wasm_", dir=str(out_wasm.parent)) as td:
        obj = Path(td) / "simplex_wasm_guest.o"
        cmd_cc = [
            clangxx,
            "--target=wasm32-unknown-unknown",
            "-std=c++20",
            opt,
            "-Wall",
            "-Wextra",
            "-fno-exceptions",
            "-fno-rtti",
            "-fno-strict-aliasing",
            "-fno-delete-null-pointer-checks",
            "-fno-function-sections",
            "-mno-simd128",
            "-mno-bulk-memory",
            "-mcpu=mvp",
            "-mllvm",
            "-unroll-allow-partial=0",
            "-mllvm",
            "-unroll-runtime=0",
            "-c",
            str(SCRIPT_DIR / "simplex_wasm_guest.cpp"),
            "-o",
            str(obj),
        ]
        subprocess.run(cmd_cc, check=True)
        cmd_ld = [
            wasm_ld,
            "--no-entry",
            "--strip-all",
            "--export=simplex_wasm_solve",
            "--global-base=13312",
            "-z",
            "stack-size=12288",
            "--initial-memory=131072",
            "--max-memory=1073741824",
            str(obj),
            "-o",
            str(out_wasm),
        ]
        subprocess.run(cmd_ld, check=True)
        raw = out_wasm.read_bytes()
        ordered = reorder_wasm_callee_first(raw)
        out_wasm.write_bytes(ordered)
        return ordered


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


def wrap_concat(expr: str) -> list[str]:
    parts = expr.split(" ++ ")
    out: list[str] = []
    cur = "  " + parts[0]
    for p in parts[1:]:
        if len(cur) + 4 + len(p) <= 96:
            cur += " ++ " + p
        else:
            out.append(cur + " ++")
            cur = "  " + p
    out.append(cur)
    return out


def emit_guest_bytes_lean_std3(wasm_bs: bytes, info: dict[str, object]) -> None:
    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    v_lines, v_expr = format_chunks("simplexChunk", wasm_bs)
    concat_lines = wrap_concat(v_expr)

    lines: list[str] = [
        "/-",
        "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
        "Released under Apache 2.0 license as described in the file LICENSE.",
        "-/",
        "module",
        "",
        "public import LeanQbe.T.Wasm.Pipeline",
        "",
        "/-!",
        "# Embedded 0-WASI Dual-Simplex Guest Bytes (`LinarithDirect.GuestBytes`)",
        "",
        "Auto-generated by `LinarithDirect/WasmGuest/build_wasm.py` (`<= std3`, `0` sorry).",
        f"Embedded C++20 0-WASI `.wasm` ({len(wasm_bs)} B, {info['num_funcs']} fns,",
        f"sha256 `{str(info['sha256'])[:16]}...`) implementing iterative Dutertre-de Moura Dual",
        "Simplex with transparent arbitrary-precision `BigUInt` promotion for `LFK1`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace LeanQbe.T.Examples.GrindCheckers.LinarithDirect",
        "",
        "open LeanQbe.T",
        "open LeanQbe.T.Wasm",
        "",
        "@[expose] public section",
        "",
        *v_lines,
        f"/-- Embedded 0-WASI `LFK1` Dual-Simplex guest bytes ({len(wasm_bs)} B). -/",
        "def simplexWasmBytes : ByteArray :=",
        *concat_lines,
        "",
        "/-- Normalization config for `simplexWasmBytes` (24-byte `WasmVmCtx`, `auxBytes = 0`). -/",
        "def simplexWNormCfg : WNormConfig :=",
        "  { isolatedState := false, resetSpOnExportedEntry := true,",
        "    inlineMaxInstrs := 0, inlineRounds := 0 }",
        "",
        "/-- Decoded, normalized, validated, and lowered `(WModule, Module)` result. -/",
        "def simplexLoweredRes : Except String (WModule × Module) :=",
        "  decodeNormalizeAndLowerWasm simplexWNormCfg simplexWasmBytes",
        "",
        "end",
        "",
        "public section",
        "",
        "/-- Soundness projection: `validateModule wm = true` and `mod = lowerModule wm`. -/",
        "theorem simplex_decodeNormalizeAndLowerWasm_ok {wm : WModule} {mod : Module}",
        "    (h : simplexLoweredRes = .ok (wm, mod)) :",
        "    validateModule wm = true ∧ mod = lowerModule wm :=",
        "  decodeNormalizeAndLowerWasm_ok h",
        "",
        "/-- Auxiliary-buffer projection: `wm.auxBytes = 0` (`isolatedState = false`). -/",
        "theorem simplex_decodeNormalizeAndLowerWasm_auxBytes {wm : WModule} {mod : Module}",
        "    (h : simplexLoweredRes = .ok (wm, mod)) : wm.auxBytes = 0 :=",
        "  decodeNormalizeAndLowerWasm_auxBytes_of_false rfl h",
        "",
        "/-- Universal `WasmSandboxEnv` soundness for any `simplexLoweredRes = .ok (wm, mod)`. -/",
        "theorem simplex_decodeNormalizeAndLowerWasm_semScc {wm : WModule} {mod : Module}",
        "    (h : simplexLoweredRes = .ok (wm, mod)) (Γext : Env) :",
        "    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))",
        "      (Env.semScc mod Γext) :=",
        "  decodeNormalizeAndLowerWasm_semScc_false rfl h Γext",
        "",
        "end",
        "",
        "end LeanQbe.T.Examples.GrindCheckers.LinarithDirect",
        "",
    ]
    for i, ln in enumerate(lines, 1):
        if len(ln) > 100:
            raise RuntimeError(f"Generated line {i} exceeds 100 chars ({len(ln)}): {ln}")
    OUT_LEAN.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(lines)} lines, {OUT_LEAN.stat().st_size} B)")


NATIVE_TEST_CPP = r"""
#include "simplex_core.hpp"
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

struct Term { uint32_t var; int64_t coeff; };
struct Hyp { uint8_t kind; std::vector<Term> terms; };

static std::vector<uint8_t> encode_prob(uint32_t n_vars, const std::vector<Hyp>& hyps) {
  uint64_t tot_terms = 0;
  for (const auto& h : hyps) tot_terms += h.terms.size();
  std::vector<uint64_t> ws;
  ws.push_back(static_cast<uint64_t>(lfk_simplex::LFK_MAGIC) | (static_cast<uint64_t>(n_vars) << 32u));
  ws.push_back(static_cast<uint64_t>(hyps.size()) | (tot_terms << 32u));
  for (const auto& h : hyps) {
    ws.push_back(static_cast<uint64_t>(h.kind) | (static_cast<uint64_t>(h.terms.size()) << 8u));
    for (const auto& t : h.terms) {
      ws.push_back(static_cast<uint64_t>(t.var));
      ws.push_back(static_cast<uint64_t>(t.coeff));
    }
  }
  std::vector<uint8_t> out(ws.size() * 8u);
  std::memcpy(out.data(), ws.data(), out.size());
  return out;
}

// Exact LFK1 checker mirror (supporting both Mode 0 and Mode 1 arbitrary-precision limbs!)
static bool verify_lfk_cert(const std::vector<uint8_t>& prob_bytes,
                            const uint8_t* cert_bytes, uint32_t cert_len) {
  if (cert_len < 16u || (cert_len & 7u) != 0u) return false;
  const uint64_t* prob = reinterpret_cast<const uint64_t*>(prob_bytes.data());
  const uint64_t* cert = reinterpret_cast<const uint64_t*>(cert_bytes);
  const uint32_t plen_w = static_cast<uint32_t>(prob_bytes.size() / 8u);
  const uint32_t clen_w = cert_len / 8u;
  const uint32_t n_vars = static_cast<uint32_t>(prob[0] >> 32u);
  const uint32_t n_hyps = static_cast<uint32_t>(prob[1] & 0xFFFFFFFFULL);
  if ((cert[0] & 0xFFFFFFFFULL) != n_hyps) return false;
  const uint64_t flags = cert[1];
  if (flags != 0ULL && flags != 1ULL) return false;
  if (flags == 0ULL && clen_w != 2u + n_hyps) return false;

  std::vector<lfk_simplex::BigUInt> pos(n_vars), neg(n_vars);
  for (uint32_t v = 0; v < n_vars; ++v) { pos[v].set_zero(); neg[v].set_zero(); }

  uint32_t p_idx = 2u;
  uint32_t c_idx = 2u;
  bool has_strict = false;
  for (uint32_t h = 0; h < n_hyps; ++h) {
    uint64_t hw = prob[p_idx++];
    uint32_t kind = static_cast<uint32_t>(hw & 255ULL);
    uint32_t nt = static_cast<uint32_t>((hw >> 8u) & 0xFFFFFFULL);
    lfk_simplex::BigUInt wmag;
    bool wneg = false;
    wmag.set_zero();
    if (flags == 0ULL) {
      int64_t w64 = static_cast<int64_t>(cert[2u + h]);
      wneg = (w64 < 0LL);
      wmag.set_u64(lfk_simplex::abs_i64(w64));
    } else {
      if (c_idx >= clen_w) return false;
      uint64_t dw = cert[c_idx++];
      wneg = (dw & 1ULL) != 0ULL;
      uint32_t wlimbs = static_cast<uint32_t>(dw >> 1u);
      if (wlimbs > clen_w - c_idx) return false;
      for (uint32_t li = 0; li < wlimbs; ++li) {
        uint64_t w = cert[c_idx++];
        if (2u * li < lfk_simplex::BIG_MAX_LIMBS) wmag.d[2u * li] = static_cast<uint32_t>(w);
        if (2u * li + 1u < lfk_simplex::BIG_MAX_LIMBS)
          wmag.d[2u * li + 1u] = static_cast<uint32_t>(w >> 32u);
      }
      wmag.len = wlimbs * 2u;
      if (wmag.len > lfk_simplex::BIG_MAX_LIMBS) wmag.len = lfk_simplex::BIG_MAX_LIMBS;
      wmag.trim();
    }
    if (kind != 2u && wneg && !wmag.is_zero()) return false;
    if (kind == 1u && !wneg && !wmag.is_zero()) has_strict = true;
    for (uint32_t t = 0; t < nt; ++t) {
      uint32_t v = static_cast<uint32_t>(prob[p_idx++]);
      int64_t c = static_cast<int64_t>(prob[p_idx++]);
      if (v >= n_vars) return false;
      if (wmag.is_zero() || c == 0LL) continue;
      bool cneg = (c < 0LL);
      lfk_simplex::BigUInt cmag, prod, sum;
      cmag.set_u64(lfk_simplex::abs_i64(c));
      if (!lfk_simplex::bu_mul(wmag, cmag, prod)) return false;
      if (wneg == cneg) {
        if (!lfk_simplex::bu_add(pos[v], prod, sum)) return false;
        pos[v] = sum;
      } else {
        if (!lfk_simplex::bu_add(neg[v], prod, sum)) return false;
        neg[v] = sum;
      }
    }
  }
  if (p_idx != plen_w || !has_strict) return false;
  for (uint32_t v = 0; v < n_vars; ++v) {
    if (lfk_simplex::bu_cmp(pos[v], neg[v]) != 0) return false;
  }
  return true;
}

static uint32_t run_case(const char* name, uint32_t n_vars, const std::vector<Hyp>& hyps,
                         bool expect_unsat, uint32_t mem_bytes = 512u * 1024u) {
  auto prob = encode_prob(n_vars, hyps);
  std::vector<uint8_t> mem(mem_bytes, 0u);
  uint32_t in_off = 16384u;
  uint64_t plen = prob.size();
  std::memcpy(mem.data() + in_off, &plen, 8u);
  std::memcpy(mem.data() + in_off + 8u, prob.data(), prob.size());
  uint32_t cert_off = (in_off + 8u + static_cast<uint32_t>(prob.size()) + 7u) & ~7u;
  uint32_t max_cert = ((mem_bytes - cert_off) >> 2u) & ~7u;

  auto t0 = std::chrono::steady_clock::now();
  uint32_t clen = lfk_simplex::simplex_solve_core(
      lfk_simplex::MemView{mem.data(), mem_bytes}, in_off, cert_off, max_cert);
  auto t1 = std::chrono::steady_clock::now();
  double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

  if (expect_unsat) {
    if (clen == 0u) {
      std::fprintf(stderr, "FAIL [%s]: expected UNSAT cert, got 0\n", name);
      std::exit(1);
    }
    if (!verify_lfk_cert(prob, mem.data() + cert_off, clen)) {
      std::fprintf(stderr, "FAIL [%s]: emitted cert (%u B) FAILED verify_lfk_cert!\n", name, clen);
      std::exit(1);
    }
    uint64_t flags = 0;
    std::memcpy(&flags, mem.data() + cert_off + 8u, 8u);
    std::printf("[ok] %-22s UNSAT cert=%5u B (mode=%llu) %.3f ms\n",
                name, clen, static_cast<unsigned long long>(flags), ms);
  } else {
    if (clen != 0u) {
      std::fprintf(stderr, "FAIL [%s]: expected SAT (0), got %u\n", name, clen);
      std::exit(1);
    }
    std::printf("[ok] %-22s SAT   (rc=0)                  %.3f ms\n", name, ms);
  }
  return clen;
}

int main() {
  // 1. Weighted cycles n = 3, 6, 12, 20, 30, 35, 50, 100
  for (uint32_t n : {3u, 6u, 12u, 20u, 30u, 35u, 50u, 100u}) {
    std::vector<Hyp> hs;
    for (uint32_t i = 0; i < n; ++i) {
      uint8_t k = (i + 1 == n) ? 1u : 0u;
      hs.push_back({k, {{i, 3}, {(i + 1) % n, -2}, {(i + 2) % n, -1}}});
    }
    char buf[64];
    std::snprintf(buf, sizeof(buf), "lin_cycle_%u", n);
    run_case(buf, n, hs, true, (n >= 100u) ? 2u * 1024u * 1024u : 512u * 1024u);
    // All <= is SAT
    hs.back().kind = 0u;
    std::snprintf(buf, sizeof(buf), "lin_cycle_%u_sat", n);
    run_case(buf, n, hs, false);
  }

  // 2. Base-3 chains k = 10, 40, 85 (3-limb BigNum!)
  for (uint32_t k : {10u, 40u, 85u}) {
    uint32_t nv = 2u * k + 2u;
    std::vector<Hyp> hs;
    for (uint32_t i = 0; i < k; ++i) hs.push_back({0u, {{i, 1}, {i + 1, -3}}});
    for (uint32_t j = 0; j < k; ++j) hs.push_back({0u, {{k + 1 + j, 3}, {k + 2 + j, -1}}});
    hs.push_back({0u, {{k, 1}, {k + 1, -1}}});
    hs.push_back({1u, {{2u * k + 1u, 1}, {0u, -1}}});
    char buf[64];
    std::snprintf(buf, sizeof(buf), "lin_bigchain3_%u", k);
    run_case(buf, nv, hs, true, (k >= 80u) ? 2u * 1024u * 1024u : 512u * 1024u);
  }

  // 3. Doubling chains k = 70, 140, 200 (4-limb BigNum!)
  for (uint32_t k : {70u, 140u, 200u}) {
    uint32_t nv = 2u * k + 2u;
    std::vector<Hyp> hs;
    for (uint32_t i = 0; i < k; ++i) hs.push_back({0u, {{i, 1}, {i + 1, -2}}});
    for (uint32_t j = 0; j < k; ++j) hs.push_back({0u, {{k + 1 + j, 2}, {k + 2 + j, -1}}});
    hs.push_back({0u, {{k, 1}, {k + 1, -1}}});
    hs.push_back({1u, {{2u * k + 1u, 1}, {0u, -1}}});
    char buf[64];
    std::snprintf(buf, sizeof(buf), "doubling_%u", k);
    run_case(buf, nv, hs, true, (k >= 180u) ? 12u * 1024u * 1024u : 6u * 1024u * 1024u);
  }

  // 4. Equalities needing negative Farkas multiplier: x0 - 2*x1 = 0, x0 - 2*x1 < 0 -> eq gets -1
  {
    std::vector<Hyp> hs = {
      {2u, {{0, 1}, {1, -2}}},
      {1u, {{0, 1}, {1, -2}}},
    };
    run_case("eq_neg_weight", 2, hs, true);
  }

  // 5. Equalities needing positive Farkas multiplier: -x0 + 2*x1 = 0, x0 - 2*x1 < 0 -> eq gets +1
  {
    std::vector<Hyp> hs = {
      {2u, {{0, -1}, {1, 2}}},
      {1u, {{0, 1}, {1, -2}}},
    };
    run_case("eq_pos_weight", 2, hs, true);
  }

  // 6. Trivial 0 < 0 and duplicate variable terms canceling out
  {
    std::vector<Hyp> hs = { {1u, {{0, 5}, {0, -5}}} };
    run_case("trivial_zero_lt", 1, hs, true);
  }

  // 7. i128 overflow test (c = 2^61)
  {
    int64_t c = (1LL << 61);
    std::vector<Hyp> hs;
    for (int i = 0; i < 5; ++i) hs.push_back({0u, {{0, c}}});
    for (int i = 0; i < 4; ++i) hs.push_back({0u, {{0, -c}}});
    hs.push_back({1u, {{0, -c}}});
    run_case("i128_overflow_test", 1, hs, true);
  }

  // 8. Non-trivial SAT with strict inequality: x0 - x1 < 0, x1 - x2 <= 0, x2 - 2*x0 <= 0
  //    (x0 = -2, x1 = -1, x2 = -1 => -2 - (-1) = -1 < 0, -1 - (-1) = 0 <= 0, -1 - (-4) = 3! Wait:
  //    x2 <= 2*x0 => x0 = 1, x1 = 2, x2 = 2 => 1-2 = -1 < 0, 2-2 = 0 <= 0, 2-2 = 0 <= 0! SAT!)
  {
    std::vector<Hyp> hs = {
      {1u, {{0, 1}, {1, -1}}},
      {0u, {{1, 1}, {2, -1}}},
      {0u, {{2, 1}, {0, -2}}},
    };
    run_case("nontrivial_sat", 3, hs, false);
  }

  // 9. Mixed redundant + equality + strict UNSAT
  {
    std::vector<Hyp> hs = {
      {0u, {{0, 1}, {3, -5}}},          // redundant
      {2u, {{0, 2}, {1, 3}, {2, -1}}},  // 2x0 + 3x1 - x2 = 0
      {0u, {{1, -1}, {2, 2}}},          // -x1 + 2x2 <= 0
      {0u, {{0, -4}, {1, -5}}},         // -4x0 - 5x1 <= 0
      {1u, {{2, -1}}},                  // -x2 < 0  (Wait: 2*(eq) + (h3) = x1 - 2x2 <= 0; + (h2) => 0 <= 0; wait: add x2 <= 0? Check:
    };
    // Actually: 2*(2x0+3x1-x2=0) + (-4x0-5x1<=0) => x1 - 2x2 <= 0; + (-x1+2x2<=0) => 0 <= 0; make h2 strict!
    hs[2].kind = 1u;
    run_case("mixed_eq_redundant", 4, hs, true);
  }

  std::printf("ALL NATIVE SIMPLEX TESTS PASSED!\n");
  return 0;
}
"""


def run_native_test() -> None:
    clangxx = find_tool("clang++")
    TMP_DIR.mkdir(parents=True, exist_ok=True)
    src = TMP_DIR / "native_simplex_test.cpp"
    exe = TMP_DIR / "native_simplex_test"
    src.write_text(NATIVE_TEST_CPP, encoding="utf-8")
    cmd = [
        clangxx,
        "-std=c++20",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fsanitize=address,undefined",
        "-fno-omit-frame-pointer",
        "-g",
        f"-I{SCRIPT_DIR}",
        str(src),
        "-o",
        str(exe),
    ]
    subprocess.run(cmd, check=True)
    run_env = dict(os.environ)
    llvm_root = CROSSTOOL_LLVM_BIN.parent
    lib_dirs = [str(llvm_root / "lib"), str(llvm_root / "lib/x86_64-grtev4-linux-gnu")]
    old_ld = run_env.get("LD_LIBRARY_PATH", "")
    run_env["LD_LIBRARY_PATH"] = ":".join(lib_dirs + ([old_ld] if old_ld else []))
    subprocess.run(["timeout", "60", str(exe)], env=run_env, check=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--opt", default="-Oz", choices=("-O2", "-Os", "-Oz", "-O3"))
    ap.add_argument("--test-native", action="store_true", help="Run native ASan/UBSan test suite")
    ap.add_argument("--verify-deterministic", action="store_true")
    ap.add_argument("--no-emit-lean", action="store_true")
    args = ap.parse_args()

    if args.test_native:
        run_native_test()
        return 0

    TMP_DIR.mkdir(parents=True, exist_ok=True)
    out_wasm = TMP_DIR / "simplex_guest.wasm"
    bs = compile_wasm(out_wasm, args.opt)
    info = verify_wasm(bs)
    if args.verify_deterministic:
        bs2 = compile_wasm(TMP_DIR / "simplex_guest_det.wasm", args.opt)
        if bs2 != bs:
            raise RuntimeError("Non-deterministic wasm build detected!")
        info["deterministic"] = True

    print(
        f"[LinarithDirect] built {out_wasm} ({info['size_bytes']} B, "
        f"{info['num_funcs']} fns, max_params={info['max_raw_params']}, "
        f"locals_max={info['locals_max']}, callee_first={info['callee_first']}, "
        f"ops={info['unique_opcodes']}, sections={info['sections']}, "
        f"sha256={str(info['sha256'])[:16]}...)"
    )
    print(f"  locals_per_fn={info['locals_per_fn']}")
    print(f"  call_graph={info['adj']}")

    if not args.no_emit_lean:
        emit_guest_bytes_lean_std3(bs, info)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
