#!/usr/bin/env python3
"""Reproducible 0-WASI builder for `LeanQbe/T/Examples/Cec/IndInv/WasmPdr/Guest/pdr_solver.cpp`.

Compiles freestanding, callee-first acyclic C++20 IC3/PDR solver `pdr_solver.cpp` to
pure 5-section core `wasm32-unknown-unknown` (`[1, 3, 5, 7, 10]`: 0 WASI imports,
0 globals, 0 tables/elems, 0 data segments, 0 floats/SIMD, <= 4 params per fn,
callee-first acyclic call graph, exact `canonicalFnExports`, exact first-use types)
and emits `LeanQbe/T/Examples/Cec/IndInv/WasmPdr/WasmBytes.lean` with full
kernel-checked `WasmCoreBinaryProv` + `WasmBinaryGuestProv coreNormCfg` provenance
via `LeanQbe.T.Wasm.BinaryProv.binaryProv_of_sections5`.
"""

from __future__ import annotations

import hashlib
import pathlib
import shutil
import subprocess
import sys
import tempfile

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
PDR_DIR = SCRIPT_DIR.parent
SRC_CPP = SCRIPT_DIR / "pdr_solver.cpp"
OUT_LEAN = PDR_DIR / "WasmBytes.lean"

FALLBACK_LLVM_BIN = pathlib.Path(
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"
)

# Strictly callee-first exported C functions of pdr_solver.cpp
EXPORTS = (
    "pdr_parse_dec",
    "pdr_parse_varint",
    "pdr_parse_lit_line",
    "pdr_parse_hdr_latches",
    "pdr_parse_props_ands",
    "pdr_sort_u16",
    "pdr_cube_blocks_init",
    "pdr_sorted_subset",
    "pdr_sat_backtrack",
    "pdr_sat_propagate",
    "pdr_sat_add_clause_raw",
    "pdr_sat_add_clause",
    "pdr_sat_add_frame_clause",
    "pdr_sat_init_tseitin",
    "pdr_sat_init_base",
    "pdr_sat_ensure_room",
    "pdr_disable_last_sel",
    "pdr_sat_analyze_conflict",
    "pdr_sat_analyze_final",
    "pdr_sat_pick_var",
    "pdr_sat_solve",
    "pdr_tern_eval_check",
    "pdr_extract_predecessor",
    "pdr_solve_relative",
    "pdr_shrink_from_core",
    "pdr_generalize_cube",
    "pdr_is_cube_blocked",
    "pdr_add_blocked_cube",
    "pdr_ob_push",
    "pdr_ob_pop_min",
    "pdr_block_obligations",
    "pdr_propagate_frames",
    "pdr_emit_inv1",
    "pdr_run_pdr",
    "pdr_wasm_solve",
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
        clangxx = ld_dir / "clang++"
        if clangxx.is_file():
            return str(clangxx), wasm_ld
        clangxx_path = shutil.which("clang++")
        if clangxx_path:
            return clangxx_path, wasm_ld
    fb_clangxx = FALLBACK_LLVM_BIN / "clang++"
    fb_ld = FALLBACK_LLVM_BIN / "wasm-ld"
    if fb_clangxx.is_file() and fb_ld.is_file():
        return str(fb_clangxx), str(fb_ld)
    raise RuntimeError("Could not locate wasm32-capable clang++ and wasm-ld")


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


def parse_sections_framed(data: bytes) -> list[tuple[int, bytes, bytes]]:
    """Return list of (sec_id, len_uleb_bytes, payload_bytes)."""
    if data[:8] != b"\x00asm\x01\x00\x00\x00":
        raise RuntimeError("Invalid Wasm magic/version header")
    pos = 8
    secs: list[tuple[int, bytes, bytes]] = []
    while pos < len(data):
        sec_id = data[pos]
        pos += 1
        l_start = pos
        sec_len, pos = read_uleb(data, pos)
        len_bytes = data[l_start:pos]
        payload = data[pos : pos + sec_len]
        if len(payload) != sec_len:
            raise RuntimeError(f"Truncated section {sec_id}")
        pos += sec_len
        secs.append((sec_id, len_bytes, payload))
    return secs


def verify_wasm(data: bytes) -> dict[str, object]:
    secs = parse_sections_framed(data)
    sec_ids = [sid for sid, _, _ in secs]
    if sec_ids != [1, 3, 5, 7, 10]:
        raise RuntimeError(f"Expected pure 5-section core Wasm [1, 3, 5, 7, 10], got {sec_ids}")
    sec_map = {sid: (lb, pl) for sid, lb, pl in secs}

    # Sec 1: Type
    types: list[tuple[list[str], list[str]]] = []
    p1 = sec_map[1][1]
    pos = 0
    cnt, pos = read_uleb(p1, pos)
    for _ in range(cnt):
        if p1[pos] != 0x60:
            raise RuntimeError("Bad func type tag")
        pos += 1
        np, pos = read_uleb(p1, pos)
        ps: list[str] = []
        for _ in range(np):
            if p1[pos] == 0x7F:
                ps.append(".i32")
            elif p1[pos] == 0x7E:
                ps.append(".i64")
            else:
                raise RuntimeError(f"Unsupported param type {p1[pos]:#x}")
            pos += 1
        nr, pos = read_uleb(p1, pos)
        rs: list[str] = []
        for _ in range(nr):
            if p1[pos] == 0x7F:
                rs.append(".i32")
            elif p1[pos] == 0x7E:
                rs.append(".i64")
            else:
                raise RuntimeError(f"Unsupported result type {p1[pos]:#x}")
            pos += 1
        if np > 4 or nr > 2:
            raise RuntimeError(f"Arity exceeds core ABI: ({np}, {nr})")
        types.append((ps, rs))

    # Sec 3: Func
    p3 = sec_map[3][1]
    pos = 0
    nf, pos = read_uleb(p3, pos)
    type_idxs: list[int] = []
    for _ in range(nf):
        ti, pos = read_uleb(p3, pos)
        type_idxs.append(ti)
    seen_ti: list[int] = []
    for ti in type_idxs:
        if ti not in seen_ti:
            seen_ti.append(ti)
    if seen_ti != list(range(len(types))):
        raise RuntimeError(f"Types not in first-use order: {seen_ti}")

    # Sec 5: Memory
    p5 = sec_map[5][1]
    pos = 0
    nm, pos = read_uleb(p5, pos)
    if nm != 1:
        raise RuntimeError(f"Expected 1 memory, got {nm}")
    mflag = p5[pos]
    pos += 1
    mem_min, pos = read_uleb(p5, pos)
    mem_max = None
    if mflag == 1:
        mem_max, pos = read_uleb(p5, pos)

    # Sec 7: Export
    p7 = sec_map[7][1]
    pos = 0
    ecnt, pos = read_uleb(p7, pos)
    fn_exports: list[tuple[int, str]] = []
    has_mem_export = False
    for _ in range(ecnt):
        nlen, pos = read_uleb(p7, pos)
        nm_str = p7[pos : pos + nlen].decode("utf-8")
        pos += nlen
        kind = p7[pos]
        pos += 1
        idx, pos = read_uleb(p7, pos)
        if kind == 2 and nm_str == "memory" and idx == 0:
            has_mem_export = True
        elif kind == 0:
            fn_exports.append((idx, nm_str))
    if not has_mem_export:
        raise RuntimeError("Missing memory export")
    if [i for i, _ in fn_exports] != list(range(nf)):
        raise RuntimeError(f"Exports not canonical 0..{nf-1}: {fn_exports}")
    fn_names = [nm for _, nm in fn_exports]

    # Sec 10: Code
    p10 = sec_map[10][1]
    pos = 0
    c_start = pos
    num_funcs, pos = read_uleb(p10, pos)
    count_bytes = p10[c_start:pos]
    if num_funcs != nf:
        raise RuntimeError("Code count != Func count")

    seen_ops: set[str] = set()
    adj: list[list[int]] = []
    code_entries: list[tuple[bytes, bytes]] = []
    for fidx in range(num_funcs):
        l_start = pos
        body_sz, pos = read_uleb(p10, pos)
        len_bs = p10[l_start:pos]
        body_end = pos + body_sz
        body_bs = p10[pos:body_end]
        code_entries.append((len_bs, body_bs))

        n_loc_groups, cur = read_uleb(p10, pos)
        for _ in range(n_loc_groups):
            _, cur = read_uleb(p10, cur)
            if p10[cur] not in (0x7F, 0x7E):
                raise RuntimeError(f"Unsupported local type {p10[cur]:#x}")
            cur += 1
        callees: set[int] = set()
        depth = 1
        while depth > 0:
            op = p10[cur]
            cur += 1
            if op not in SUPPORTED_SINGLE_OPCODES:
                raise RuntimeError(f"Unsupported opcode {op:#04x} in fn {fidx}")
            if op == 0xFC:
                sub, cur = read_uleb(p10, cur)
                if sub not in SUPPORTED_0XFC_SUBOPCODES:
                    raise RuntimeError(f"Unsupported 0xFC sub-opcode {sub:#x}")
                seen_ops.add(f"0xfc:{sub:#x}")
                cur += 2 if sub == 0x0A else 1
                continue
            seen_ops.add(f"{op:#04x}")
            if op in (0x02, 0x03, 0x04):
                b = p10[cur]
                if b in (0x40, 0x7F, 0x7E):
                    cur += 1
                else:
                    _, cur = read_sleb(p10, cur)
                depth += 1
            elif op == 0x0B:
                depth -= 1
            elif op in (0x0C, 0x0D, 0x20, 0x21, 0x22, 0x23, 0x24):
                _, cur = read_uleb(p10, cur)
            elif op == 0x0E:
                tcnt, cur = read_uleb(p10, cur)
                for _ in range(tcnt + 1):
                    _, cur = read_uleb(p10, cur)
            elif op == 0x10:
                cidx, cur = read_uleb(p10, cur)
                callees.add(cidx)
            elif op in (0x3F, 0x40):
                cur += 1
            elif op in (0x41, 0x42):
                cur = skip_sleb(p10, cur)
            elif op in (
                0x28, 0x29, 0x2C, 0x2D, 0x2E, 0x2F,
                0x30, 0x31, 0x32, 0x33, 0x34, 0x35,
                0x36, 0x37, 0x3A, 0x3B, 0x3C, 0x3D, 0x3E,
            ):
                _, cur = read_uleb(p10, cur)
                _, cur = read_uleb(p10, cur)
        if cur != body_end:
            raise RuntimeError(f"Func {fidx} end mismatch: {cur} != {body_end}")
        pos = body_end
        if any(c >= fidx for c in callees):
            raise RuntimeError(
                f"Fn {fidx} ({fn_names[fidx]}) calls >= self: {sorted(callees)}"
            )
        adj.append(sorted(callees))

    return {
        "size_bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "sections": sec_ids,
        "sec_map": sec_map,
        "types": types,
        "type_idxs": type_idxs,
        "mem_min": mem_min,
        "mem_max": mem_max,
        "fn_names": fn_names,
        "count_bytes": count_bytes,
        "code_entries": code_entries,
        "num_funcs": nf,
        "unique_opcodes": len(seen_ops),
        "adj": adj,
    }


def pack_u64_words(bs: bytes) -> list[int]:
    words: list[int] = []
    for off in range(0, len(bs), 8):
        chunk = bs[off : off + 8]
        w = 0
        for i, b in enumerate(chunk):
            w |= b << (8 * i)
        words.append(w)
    return words


def format_list_wrapped(prefix: str, items: list[str], indent: str = "  ", max_col: int = 98) -> list[str]:
    if not items:
        return [prefix + "[]"]
    out: list[str] = []
    cur = prefix + "[" + items[0]
    for it in items[1:]:
        cand = cur + ", " + it
        if len(cand) <= max_col - 1:
            cur = cand
        else:
            out.append(cur + ",")
            cur = indent + it
    out.append(cur + "]")
    return out


def format_u8_list(prefix: str, bs: bytes) -> list[str]:
    return format_list_wrapped(prefix, [f"0x{b:02x}" for b in bs])


def format_words_def(name: str, bs: bytes) -> list[str]:
    words = pack_u64_words(bs)
    return format_list_wrapped(f"@[expose] def {name} : List Nat := ", [f"0x{w:x}" for w in words])


def emit_wasm_bytes_lean(wasm_bytes: bytes, meta: dict[str, object]) -> None:
    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    sha = str(meta["sha256"])
    nf = int(meta["num_funcs"])
    nops = int(meta["unique_opcodes"])
    sec_map = meta["sec_map"]
    types = meta["types"]
    type_idxs = meta["type_idxs"]
    mem_min = int(meta["mem_min"])
    mem_max = meta["mem_max"]
    fn_names = meta["fn_names"]
    count_bytes = meta["count_bytes"]
    code_entries = meta["code_entries"]

    lines: list[str] = [
        "/-",
        "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
        "Released under Apache 2.0 license as described in the file LICENSE.",
        "-/",
        "module",
        "",
        "public import LeanQbe.T.Wasm.BinaryProv",
        "import LeanQbe.T.FlatLemmas",
        "",
        "/-!",
        "# Embedded Freestanding Acyclic C++20 IC3/PDR Wasm32 Guest (`WasmPdr.WasmBytes`)",
        "",
        "Auto-generated by `LeanQbe/T/Examples/Cec/IndInv/WasmPdr/Guest/build_wasm.py` from",
        "`pdr_solver.cpp` (pure 5-section core Wasm `[1, 3, 5, 7, 10]`, `0` libc/WASI imports,",
        "`0` globals, `0` tables/elems, `0` data, `0` floats/SIMD, callee-first acyclic,",
        f"`{len(wasm_bytes)}` B `.wasm`, `{nf}` functions, `{nops}` opcodes,",
        f"sha256 `{sha[:16]}...`).",
        "",
        "Proves `WasmCoreBinaryProv`, `WasmBinaryGuestProv coreNormCfg`, `checkAcyclic = true`,",
        "and `ModuleOk (WasmSandboxEnvAny pdrWasmWm) pdrWasmMod` directly in the Lean 4 kernel",
        "(`<= std3`, `0` solver WP LOC, `0` `sorry`, `0` `unsafe`).",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace LeanQbe.T.Examples.Cec.IndInv.WasmPdr",
        "",
        "open LeanQbe.T",
        "open LeanQbe.T.Wasm",
        "",
        "public section",
        "",
        "/-! ## 1. Embedded 5-Section Core `.wasm` Payloads -/",
        "",
        *format_u8_list("@[expose] def pdrSec1Len : List UInt8 := ", sec_map[1][0]),
        *format_u8_list("@[expose] def pdrSec1Payload : List UInt8 := ", sec_map[1][1]),
        "",
        *format_u8_list("@[expose] def pdrSec3Len : List UInt8 := ", sec_map[3][0]),
        *format_u8_list("@[expose] def pdrSec3Payload : List UInt8 := ", sec_map[3][1]),
        "",
        *format_u8_list("@[expose] def pdrSec5Len : List UInt8 := ", sec_map[5][0]),
        *format_u8_list("@[expose] def pdrSec5Payload : List UInt8 := ", sec_map[5][1]),
        "",
        *format_u8_list("@[expose] def pdrSec7Len : List UInt8 := ", sec_map[7][0]),
        *format_words_def("pdrSec7Words", sec_map[7][1]),
        f"@[expose] def pdrSec7Payload : List UInt8 := unpackWords {len(sec_map[7][1])} pdrSec7Words",
        "",
        *format_u8_list("@[expose] def pdrSec10Len : List UInt8 := ", sec_map[10][0]),
        *format_u8_list("@[expose] def pdrCodeCountBytes : List UInt8 := ", count_bytes),
        "",
        "/-! ## 2. Per-Function `CodeEntry`s, Decoded `WFunc`s & Kernel Decode Proofs -/",
        "",
    ]

    for i, (len_bs, body_bs) in enumerate(code_entries):
        blen = len(body_bs)
        nm = fn_names[i]
        ti = type_idxs[i]
        len_hex = ", ".join(f"0x{b:02x}" for b in len_bs)
        lines.extend(format_words_def(f"pdrW_{i}", body_bs))
        lines.append(
            f"@[expose] def pdrE_{i} : CodeEntry := ⟨{blen}, [{len_hex}], unpackWords {blen} pdrW_{i}⟩"
        )
        lines.append(f"@[expose] def pdrWf_{i} : WFunc :=")
        lines.append(
            f"  let p := (decodeFuncBodyL {blen} pdrE_{i}.bodyBytes).toOption.getD ([], [])"
        )
        lines.append(f'  {{ name := "{nm}", typeIdx := {ti}, locals := p.1, body := p.2 }}')
        lines.append(f"private theorem pdrE_{i}_ok : CodeEntry.Ok pdrE_{i} pdrWf_{i} :=")
        lines.append(
            f"  ⟨by t_kernel_rfl, unpackWords_length {blen} pdrW_{i} (of_decide_eq_true (by t_kernel_rfl)),"
        )
        lines.append("   by decide, by t_kernel_rfl⟩")
        lines.append("")

    # Assemble entries, funcs, types, memory, module, bytes
    lines.extend([
        "/-! ## 3. Assembled `WModule`, Raw `.wasm` `ByteArray`, & Kernel Provenance -/",
        "",
        *format_list_wrapped(
            "@[expose] def pdrCodeEntries : List CodeEntry := ",
            [f"pdrE_{i}" for i in range(nf)],
        ),
        "",
        *format_list_wrapped(
            "@[expose] def pdrWasmFuncs : List WFunc := ",
            [f"pdrWf_{i}" for i in range(nf)],
        ),
        "",
    ])

    ty_strs = [
        f"⟨[{', '.join(ps)}], [{', '.join(rs)}]⟩" for ps, rs in types
    ]
    lines.extend(format_list_wrapped("@[expose] def pdrWasmTypes : List WFuncTy := ", ty_strs))
    mem_max_s = "none" if mem_max is None else f"some {mem_max}"
    lines.extend([
        "",
        f"@[expose] def pdrWasmMem : Option WMemSpec := some ⟨{mem_min}, {mem_max_s}⟩",
        "",
        "/-- Decoded core `WModule` for the freestanding C++20 IC3/PDR solver (`35` acyclic fns). -/",
        "@[expose] def pdrWasmWm : WModule where",
        "  types := pdrWasmTypes",
        "  funcs := pdrWasmFuncs",
        "  memory := pdrWasmMem",
        "  globals := []",
        "  dataSegs := []",
        "",
        "/-- Lowered QBE `Module` for the Wasm-SFI IC3/PDR solver (`35` acyclic fns). -/",
        "@[expose] def pdrWasmMod : Module := lowerModule pdrWasmWm",
        "",
        "@[expose] def pdrSec10Payload : List UInt8 :=",
        "  pdrCodeCountBytes ++ pdrCodeEntries.flatMap CodeEntry.rawBytes",
        "",
        f"/-- Canonical 5-section core `.wasm` binary for the C++20 IC3/PDR solver ({len(wasm_bytes)} B). -/",
        "@[expose] def pdrWasmBytes : ByteArray :=",
        "  ⟨(wasmHeaderBytes",
        "    ++ frameSection 1 pdrSec1Len pdrSec1Payload",
        "    ++ frameSection 3 pdrSec3Len pdrSec3Payload",
        "    ++ frameSection 5 pdrSec5Len pdrSec5Payload",
        "    ++ frameSection 7 pdrSec7Len pdrSec7Payload",
        "    ++ frameSection 10 pdrSec10Len pdrSec10Payload).toArray⟩",
        "",
    ])

    # Length & CodeShardOk & Clean lemmas
    p7_len = len(sec_map[7][1])
    p10_len = len(sec_map[10][1])
    lines.extend([
        f"private theorem pdrSec7Payload_len : pdrSec7Payload.length = {p7_len} :=",
        f"  unpackWords_length {p7_len} pdrSec7Words (of_decide_eq_true (by t_kernel_rfl))",
        "",
        f"private theorem pdrSec10Payload_len : pdrSec10Payload.length = {p10_len} := by",
        "  simp only [pdrSec10Payload, pdrCodeCountBytes, pdrCodeEntries, List.flatMap_cons,",
        "    List.flatMap_nil, List.append_nil, List.length_append, CodeEntry.rawBytes,",
        *[f"    pdrE_{i}_ok.2.1," for i in range(nf)],
        "    List.length_cons, List.length_nil]",
        "  decide",
        "",
        f"/-- Exact byte size of `pdrWasmBytes` (`{len(wasm_bytes)}` bytes). -/",
        f"theorem pdrWasmBytes_size : pdrWasmBytes.size = {len(wasm_bytes)} := by",
        "  have hsz : pdrWasmBytes.size =",
        "      (wasmHeaderBytes",
        "        ++ frameSection 1 pdrSec1Len pdrSec1Payload",
        "        ++ frameSection 3 pdrSec3Len pdrSec3Payload",
        "        ++ frameSection 5 pdrSec5Len pdrSec5Payload",
        "        ++ frameSection 7 pdrSec7Len pdrSec7Payload",
        "        ++ frameSection 10 pdrSec10Len pdrSec10Payload).length := by",
        "    simp only [pdrWasmBytes, ByteArray.size, List.size_toArray]",
        "  rw [hsz]",
        "  simp only [List.length_append, frameSection, List.length_cons,",
        "    pdrSec7Payload_len, pdrSec10Payload_len]",
        "  decide",
        "",
        "private theorem pdrCodeShardOk : CodeShardOk pdrCodeEntries pdrWasmFuncs :=",
    ])
    shard_expr = ".nil"
    for i in range(nf - 1, -1, -1):
        shard_expr = f"(.cons pdrE_{i}_ok {shard_expr})"
    # Split cleanly
    lines.append("  " + " ".join(f".cons pdrE_{i}_ok (" for i in range(nf)) + ".nil" + ")" * nf)
    lines.pop()  # replace with wrapped multiline version
    lines.append("  by")
    for i in range(nf):
        lines.append(f"  exact .cons pdrE_{i}_ok (")
    lines[-1] = lines[-1] + "by"
    # Cleaner: simple `refine` chain!
    while lines[-1] != "private theorem pdrCodeShardOk : CodeShardOk pdrCodeEntries pdrWasmFuncs :=":
        lines.pop()
    lines[-1] = "private theorem pdrCodeShardOk : CodeShardOk pdrCodeEntries pdrWasmFuncs := by"
    for i in range(nf):
        lines.append(f"  refine .cons pdrE_{i}_ok ?_")
    lines.append("  exact .nil")
    lines.append("")

    # Per-function coreSeqNormClean & validateModule
    lines.extend([
        "private theorem pdrWasm_clean :",
        "    pdrWasmFuncs.all (fun f => coreSeqNormClean pdrWasmFuncs.length f.body) = true := by",
        "  t_kernel_rfl",
        "",
        "/-- Kernel-checked Wasm core validator certificate (`validateModule pdrWasmWm = true`). -/",
        "theorem pdrWasmWm_valid : validateModule pdrWasmWm = true := by",
        "  t_kernel_rfl",
        "",
        "/-- Combined core & normalizing binary provenance witnesses for `pdrWasmBytes` ->",
        "`pdrWasmWm` (`<= std3`, `0` solver WP LOC). -/",
        "theorem pdrWasm_binaryProv_pair :",
        "    WasmCoreBinaryProv pdrWasmBytes pdrWasmWm ∧",
        "      WasmBinaryGuestProv coreNormCfg pdrWasmBytes pdrWasmWm := by",
        "  exact binaryProv_of_sections5",
        "    (types := pdrWasmTypes) (funcs := pdrWasmFuncs) (memory := pdrWasmMem)",
        "    (l1 := pdrSec1Len) (p1 := pdrSec1Payload)",
        "    (l3 := pdrSec3Len) (p3 := pdrSec3Payload)",
        "    (l5 := pdrSec5Len) (p5 := pdrSec5Payload)",
        "    (l7 := pdrSec7Len) (p7 := pdrSec7Payload)",
        "    (l10 := pdrSec10Len) (countBytes := pdrCodeCountBytes)",
        "    (entries := pdrCodeEntries)",
        "    (by t_kernel_rfl) (by decide)",
        "    (by t_kernel_rfl) (by decide)",
        "    (by t_kernel_rfl) (by decide)",
        "    (by rw [pdrSec7Payload_len]; t_kernel_rfl) (by rw [pdrSec7Payload_len]; decide)",
        "    (by t_kernel_rfl) (by decide)",
        "    (by change decodeU32L pdrSec10Len = .ok (UInt32.ofNat pdrSec10Payload.length, [])",
        "        rw [pdrSec10Payload_len]; t_kernel_rfl)",
        "    (by change pdrSec10Payload.length < 2 ^ 32; rw [pdrSec10Payload_len]; decide)",
        "    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)",
        "    pdrCodeShardOk",
        "    (by t_kernel_rfl) (by t_kernel_rfl) (by t_kernel_rfl)",
        "    pdrWasm_clean pdrWasmWm_valid",
        "",
        "/-- Kernel-checked core `.wasm` binary provenance witness for `pdrWasmWm`. -/",
        "theorem pdrWasmCoreBinaryProv : WasmCoreBinaryProv pdrWasmBytes pdrWasmWm :=",
        "  pdrWasm_binaryProv_pair.1",
        "",
        "/-- Kernel-checked normalizing `.wasm` binary provenance witness for `pdrWasmWm`. -/",
        "theorem pdrWasmBinaryProv : WasmBinaryGuestProv coreNormCfg pdrWasmBytes pdrWasmWm :=",
        "  pdrWasm_binaryProv_pair.2",
        "",
        "/-- Kernel-checked `decodeNormalizeAndLowerWasm` equality from raw `.wasm` bytes. -/",
        "theorem pdrWasm_decodeNormalizeAndLower :",
        "    decodeNormalizeAndLowerWasm coreNormCfg pdrWasmBytes = .ok (pdrWasmWm, pdrWasmMod) :=",
        "  pdrWasmBinaryProv.decodeNormalizeAndLower_ok",
        "",
        "/-- Kernel-checked callee-first acyclicity (`pdrWasmMod.checkAcyclic = true`). -/",
        "theorem pdrWasmMod_acyclic : pdrWasmMod.checkAcyclic = true :=",
        "  lowerModule_checkAcyclic pdrWasmWm_valid (by t_kernel_rfl)",
        "",
        "/-- Universal `ModuleOk` for `pdrWasmMod` (`35` lowered Wasm-SFI IC3/PDR functions,",
        "`0` solver WP LOC, `<= std3`). -/",
        "theorem pdrWasmMod_moduleOk : ModuleOk (WasmSandboxEnvAny pdrWasmWm) pdrWasmMod :=",
        "  pdrWasmBinaryProv.moduleOk rfl pdrWasmMod_acyclic",
        "",
        "end",
        "",
        "end LeanQbe.T.Examples.Cec.IndInv.WasmPdr",
        "",
    ])

    for idx, ln in enumerate(lines, 1):
        if len(ln) > 100:
            raise RuntimeError(f"Line {idx} exceeds 100 columns ({len(ln)}): {ln}")
    OUT_LEAN.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(lines)} lines)")


def compile_wasm(out_wasm: pathlib.Path | None = None) -> tuple[bytes, dict[str, object]]:
    clangxx, wasm_ld = find_wasm_toolchain()
    with tempfile.TemporaryDirectory(prefix="pdr_wasm_") as td:
        td_path = pathlib.Path(td)
        obj = td_path / "pdr_solver.o"
        wasm = td_path / "pdr_solver.wasm"
        subprocess.run(
            [
                clangxx,
                "--target=wasm32-unknown-unknown",
                "-std=c++20",
                "-Os",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-fno-exceptions",
                "-fno-rtti",
                "-fno-builtin",
                "-nostdinc++",
                "-mno-simd128",
                "-mbulk-memory",
                "-c",
                str(SRC_CPP),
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
            "--initial-memory=1048576",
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
        f"pdr_solver.wasm: {meta['size_bytes']} B, sha256={meta['sha256']}\n"
        f"  sections={meta['sections']}, funcs={meta['num_funcs']}, "
        f"ops={meta['unique_opcodes']}, types={len(meta['types'])}"
    )
    emit_wasm_bytes_lean(data, meta)


if __name__ == "__main__":
    main()
