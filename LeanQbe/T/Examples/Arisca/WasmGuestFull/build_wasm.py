#!/usr/bin/env python3
"""On-demand reproducible 0-WASI builder for `arisca_certgen_cpp.wasm`.

Compiles the readable C++20 sources under `WasmGuestFull/{src,wasm_shim}` into
`$ARISCA_WASM_DIR/arisca_certgen_cpp.wasm` (default
`$XDG_CACHE_HOME/leanqbe/arisca_wasm_full` or `$HOME/.cache/leanqbe/arisca_wasm_full`),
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

def default_wasm_dir() -> Path:
    env_dir = os.environ.get("ARISCA_WASM_DIR", "").strip()
    if env_dir:
        return Path(env_dir)
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    base = Path(xdg) if xdg and Path(xdg).is_absolute() else Path.home() / ".cache"
    return base / "leanqbe" / "arisca_wasm_full"


DEFAULT_WASM_DIR = default_wasm_dir()
WASM_NAME = "arisca_certgen_cpp.wasm"

SOLVER_SRCS = ("circuit", "poly", "art_emit", "reduce", "solve_driver")

DEFAULT_OPT_FLAGS = [
    "-O2",
    "-mllvm",
    "-unroll-allow-partial=0",
    "-mllvm",
    "-unroll-runtime=0",
    "-Xclang",
    "-fmerge-functions",
    "-mllvm",
    "-enable-merge-functions",
]

BASE_WASM_CLANG_FLAGS = [
    "clang++",
    "--target=wasm32-unknown-unknown",
    "-std=c++20",
    "-fno-exceptions",
    "-fno-rtti",
    "-mno-simd128",
    "-mbulk-memory",
    "-DARISCA_FREESTANDING=1",
    "-Wno-unqualified-std-cast-call",
    "-nostdinc++",
    f"-I{INC_DIR}",
    f"-I{SRC_DIR}",
]

NATIVE_RUNNER_CPP = r"""
#include "io.hpp"
#include "reduce.hpp"

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

namespace {

uint32_t rd_u32_le(const uint8_t* p) {
  return static_cast<uint32_t>(p[0]) | (static_cast<uint32_t>(p[1]) << 8U) |
         (static_cast<uint32_t>(p[2]) << 16U) | (static_cast<uint32_t>(p[3]) << 24U);
}

uint64_t rd_u64_le(const uint8_t* p) {
  return static_cast<uint64_t>(rd_u32_le(p)) |
         (static_cast<uint64_t>(rd_u32_le(p + 4U)) << 32U);
}

bool read_all_bytes(const char* path, std::vector<uint8_t>& out) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  if (!f) return false;
  const auto sz = f.tellg();
  if (sz < 0) return false;
  out.resize(static_cast<size_t>(sz));
  f.seekg(0, std::ios::beg);
  if (sz > 0 && !f.read(reinterpret_cast<char*>(out.data()), sz)) return false;
  return true;
}

bool parse_aig_stream(const std::vector<uint8_t>& bytes, arisca::RawAig& aig) {
  const size_t n = bytes.size();
  size_t pos = 0;
  auto next_line = [&](std::string& line) -> bool {
    if (pos >= n) return false;
    const size_t start = pos;
    while (pos < n && bytes[pos] != '\n') ++pos;
    if (pos >= n) return false;
    line.assign(reinterpret_cast<const char*>(bytes.data() + start), pos - start);
    ++pos;
    return true;
  };
  std::string hdr;
  if (!next_line(hdr)) return false;
  uint32_t m = 0, i = 0, l = 0, o = 0, a = 0;
  if (std::sscanf(hdr.c_str(), "aig %u %u %u %u %u", &m, &i, &l, &o, &a) != 5) return false;
  if (l != 0 || m != i + a) return false;
  aig.n_in = i;
  aig.outs.clear();
  aig.outs.reserve(o);
  for (uint32_t k = 0; k < o; ++k) {
    std::string line;
    if (!next_line(line)) return false;
    aig.outs.push_back(static_cast<uint32_t>(std::strtoul(line.c_str(), nullptr, 10)));
  }
  auto read_delta = [&](uint32_t& out_d) -> bool {
    uint32_t x = 0;
    uint32_t shift = 0;
    while (true) {
      if (pos >= n) return false;
      const uint8_t b = bytes[pos++];
      x |= static_cast<uint32_t>(b & 0x7FU) << shift;
      if ((b & 0x80U) == 0U) {
        out_d = x;
        return true;
      }
      shift += 7U;
      if (shift >= 35U) return false;
    }
  };
  aig.ands.clear();
  aig.ands.reserve(a);
  for (uint32_t k = 0; k < a; ++k) {
    const uint32_t lhs = 2U * (i + 1U + k);
    uint32_t d0 = 0, d1 = 0;
    if (!read_delta(d0) || !read_delta(d1)) return false;
    if (d0 > lhs) return false;
    const uint32_t rhs0 = lhs - d0;
    if (d1 > rhs0) return false;
    const uint32_t rhs1 = rhs0 - d1;
    aig.ands.push_back(arisca::AndGate{rhs0, rhs1});
  }
  return true;
}

bool parse_amit_or_raw(const std::vector<uint8_t>& bytes, bool is_amit, arisca::RawAig& aig) {
  if (bytes.size() < 16U) return false;
  const uint32_t magic = rd_u32_le(bytes.data());
  if (is_amit && magic != 0x54494d41U) return false;
  if (!is_amit && magic != arisca::RAW_AIG_MAGIC) return false;
  const uint32_t n_in = rd_u32_le(bytes.data() + 4U);
  const uint32_t n_and = rd_u32_le(bytes.data() + 8U);
  const uint32_t w3 = rd_u32_le(bytes.data() + 12U);
  const uint32_t n_out = is_amit ? (2U * w3) : w3;
  const uint64_t expected = 16ULL + static_cast<uint64_t>(n_and) * 8ULL + static_cast<uint64_t>(n_out) * 4ULL;
  if (bytes.size() < expected) return false;
  aig.n_in = n_in;
  aig.ands.clear();
  aig.ands.reserve(n_and);
  size_t off = 16U;
  for (uint32_t k = 0; k < n_and; ++k) {
    const uint64_t e = rd_u64_le(bytes.data() + off + k * 8U);
    aig.ands.push_back(arisca::AndGate{static_cast<uint32_t>(e & 0xFFFFFFFFULL),
                                       static_cast<uint32_t>(e >> 32U)});
  }
  off += static_cast<size_t>(n_and) * 8U;
  aig.outs.clear();
  aig.outs.reserve(n_out);
  for (uint32_t j = 0; j < n_out; ++j) {
    aig.outs.push_back(rd_u32_le(bytes.data() + off + j * 4U));
  }
  return true;
}

}  // namespace

int main(int argc, char** argv) {
  const char* in_path = nullptr;
  const char* art_out = nullptr;
  const char* mode = "amit";
  uint32_t spec_u32 = 2U;
  for (int i = 1; i < argc; ++i) {
    if (std::strcmp(argv[i], "--amit") == 0 && i + 1 < argc) {
      mode = "amit";
      spec_u32 = 2U;
      in_path = argv[++i];
    } else if (std::strcmp(argv[i], "--aig") == 0 && i + 1 < argc) {
      mode = "aig";
      in_path = argv[++i];
    } else if (std::strcmp(argv[i], "--raw") == 0 && i + 1 < argc) {
      mode = "raw";
      in_path = argv[++i];
    } else if (std::strcmp(argv[i], "--spec") == 0 && i + 1 < argc) {
      spec_u32 = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
    } else if (std::strcmp(argv[i], "--art-out") == 0 && i + 1 < argc) {
      art_out = argv[++i];
    } else {
      std::fprintf(stderr, "Usage: %s (--amit|--aig|--raw) <file> [--spec 0|1|2] [--art-out <file>]\n", argv[0]);
      return 3;
    }
  }
  if (!in_path) {
    std::fprintf(stderr, "Missing input file\n");
    return 3;
  }
  std::vector<uint8_t> bytes;
  if (!read_all_bytes(in_path, bytes)) {
    std::fprintf(stderr, "Failed to read %s\n", in_path);
    return 4;
  }
  arisca::RawAig aig;
  bool parsed = false;
  if (std::strcmp(mode, "amit") == 0) parsed = parse_amit_or_raw(bytes, true, aig);
  else if (std::strcmp(mode, "raw") == 0) parsed = parse_amit_or_raw(bytes, false, aig);
  else parsed = parse_aig_stream(bytes, aig);
  if (!parsed) {
    std::fprintf(stderr, "Failed to parse %s as %s\n", in_path, mode);
    return 5;
  }
  arisca::SolveConfig cfg;
  if (spec_u32 == 0U) cfg.spec = arisca::SpecKind::UnsignedMul;
  else if (spec_u32 == 1U) cfg.spec = arisca::SpecKind::SignedMul;
  else cfg.spec = arisca::SpecKind::Miter;
  cfg.max_terms = 1'000'000U;
  cfg.max_steps = 2'000'000U;
  cfg.threads = 1U;

  const auto t0 = std::chrono::steady_clock::now();
  const arisca::SolveOutcome out = arisca::solve_aig(aig, cfg);
  const auto t1 = std::chrono::steady_clock::now();
  const double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

  if (art_out && out.status == arisca::SolveStatus::Ok && !out.art_bytes.empty()) {
    std::ofstream wf(art_out, std::ios::binary);
    if (!wf || !wf.write(reinterpret_cast<const char*>(out.art_bytes.data()),
                         static_cast<std::streamsize>(out.art_bytes.size()))) {
      std::fprintf(stderr, "Failed to write %s\n", art_out);
      return 6;
    }
  }
  std::printf("status=%s cert_bytes=%zu max_terms=%zu steps=%zu solve_ms=%.3f\n",
              arisca::solve_status_as_str(out.status),
              out.art_bytes.size(),
              out.max_terms,
              out.steps,
              ms);
  return arisca::solve_status_exit_code(out.status);
}
"""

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


def parse_block_sig(
    data: bytes, pos: int, types: list[tuple[int, int]]
) -> tuple[tuple[int, int], int]:
    b = data[pos]
    if b == 0x40:
        return (0, 0), pos + 1
    if b in (0x7F, 0x7E):
        return (0, 1), pos + 1
    if b in (0x7D, 0x7C, 0x7B):
        raise RuntimeError(f"Unsupported float/SIMD block type {b:#x}")
    idx, pos = read_sleb(data, pos)
    if idx < 0 or idx >= len(types):
        raise RuntimeError(f"Invalid block type index {idx}")
    return types[idx], pos


def scan_expr(
    data: bytes,
    pos: int,
    seen_ops: set[str],
    types: list[tuple[int, int]],
    callees: set[int],
) -> tuple[int, int]:
    # Each stack frame: [op_code, (np, nr), written_locals_set, branch_count]
    stk: list[list[object]] = [[0, (0, 0), set(), 0]]
    fn_phi_args = 0
    while stk:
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
            sig, pos = parse_block_sig(data, pos, types)
            stk.append([op, sig, set(), 0])
        elif op == 0x05:
            pass
        elif op == 0x0B:
            fr = stk.pop()
            fr_op = int(fr[0])  # type: ignore[arg-type]
            if fr_op != 0:
                written: set[int] = fr[2]  # type: ignore[assignment]
                np_b, nr_b = fr[1]  # type: ignore[misc]
                brc = int(fr[3])  # type: ignore[arg-type]
                w = len(written)
                parent_written: set[int] = stk[-1][2]  # type: ignore[assignment]
                parent_written |= written
                if fr_op == 0x03:  # loop: join fallthrough + loop-header entry/backedges
                    fn_phi_args += (1 + w + nr_b) + (1 + brc) * (1 + w + np_b)
                elif fr_op == 0x04:  # if: both then/else fall through to join
                    fn_phi_args += (2 + brc) * (1 + w + nr_b)
                else:  # block: fallthrough + explicit branches
                    fn_phi_args += (1 + brc) * (1 + w + nr_b)
        elif op in (0x0C, 0x0D):
            d, pos = read_uleb(data, pos)
            idx = len(stk) - 1 - d
            if idx > 0:
                stk[idx][3] = int(stk[idx][3]) + 1  # type: ignore[arg-type]
        elif op == 0x0E:
            cnt, pos = read_uleb(data, pos)
            for _ in range(cnt + 1):
                d, pos = read_uleb(data, pos)
                idx = len(stk) - 1 - d
                if idx > 0:
                    stk[idx][3] = int(stk[idx][3]) + 1  # type: ignore[arg-type]
        elif op == 0x10:
            callee, pos = read_uleb(data, pos)
            callees.add(callee)
        elif op in (0x21, 0x22):
            lidx, pos = read_uleb(data, pos)
            cur_written: set[int] = stk[-1][2]  # type: ignore[assignment]
            cur_written.add(lidx)
        elif op in (0x20, 0x23, 0x24):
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
    return pos, fn_phi_args


def count_cyclic_sccs(adj: list[list[int]]) -> list[list[int]]:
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
                elif on_stack[w]:
                    if indices[w] < lowlink[v]:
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


def percentile_int(sorted_vals: list[int], pct: float) -> int:
    if not sorted_vals:
        return 0
    idx = min(len(sorted_vals) - 1, int(round((len(sorted_vals) - 1) * pct)))
    return sorted_vals[idx]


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
            types.append((np, nr))
    num_types = len(types)

    func_type_idxs: list[int] = []
    if 3 in sec_map:
        p = sec_map[3]
        pos = 0
        nf_sec, pos = read_uleb(p, pos)
        for _ in range(nf_sec):
            ti, pos = read_uleb(p, pos)
            func_type_idxs.append(ti)

    exports: list[str] = []
    export_names: dict[int, str] = {}
    if 7 in sec_map:
        p = sec_map[7]
        pos = 0
        cnt, pos = read_uleb(p, pos)
        for _ in range(cnt):
            nlen, pos = read_uleb(p, pos)
            name = p[pos : pos + nlen].decode("utf-8")
            pos += nlen
            kind = p[pos]
            pos += 1
            idx_val, pos = read_uleb(p, pos)
            exports.append(name)
            if kind == 0:
                export_names[idx_val] = name
    for req in ("memory", "arisca_wasm_solve_aig", "arisca_wasm_heap_base"):
        if req not in exports:
            raise RuntimeError(f"Missing required export {req!r}; got {exports}")

    num_funcs = 0
    seen_ops: set[str] = set()
    locals_per_fn: list[int] = []
    params_per_fn: list[int] = []
    phi_per_fn: list[int] = []
    adj: list[list[int]] = []
    over_13_details: list[dict[str, object]] = []
    if 10 in sec_map:
        p = sec_map[10]
        pos = 0
        num_funcs, pos = read_uleb(p, pos)
        for fidx in range(num_funcs):
            np_fn = types[func_type_idxs[fidx]][0] if fidx < len(func_type_idxs) else 0
            params_per_fn.append(np_fn)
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
            end_cur, fn_phi = scan_expr(p, cur, seen_ops, types, callees)
            if end_cur != body_end:
                raise RuntimeError(
                    f"Func {fidx} code length mismatch: end={end_cur} != {body_end}"
                )
            locals_per_fn.append(n_locs)
            phi_per_fn.append(fn_phi)
            adj.append(sorted(callees))
            if n_locs > 13:
                over_13_details.append(
                    {
                        "func": fidx,
                        "name": export_names.get(fidx, f"fn_{fidx}"),
                        "params": np_fn,
                        "locals": n_locs,
                        "phi_args": fn_phi,
                    }
                )
            pos = body_end

    cyclic_sccs = count_cyclic_sccs(adj)
    if cyclic_sccs:
        raise RuntimeError(f"Cyclic Wasm call-graph SCCs detected: {cyclic_sccs[:5]}")

    sorted_locs = sorted(locals_per_fn)
    over_13_details.sort(key=lambda d: (-int(d["locals"]), -int(d["phi_args"]), int(d["func"])))  # type: ignore[arg-type]
    funcs_over_4_params = sum(1 for np_fn in params_per_fn if np_fn > 4)
    total_phi_args = sum(phi_per_fn)
    worst_fn_phi = max(phi_per_fn) if phi_per_fn else 0

    sha256 = hashlib.sha256(data).hexdigest()
    return {
        "size_bytes": len(data),
        "sha256": sha256,
        "sections": sec_ids,
        "num_types": num_types,
        "num_funcs": num_funcs,
        "max_raw_params": max_params,
        "funcs_over_4_params": funcs_over_4_params,
        "locals_p50": percentile_int(sorted_locs, 0.50),
        "locals_p90": percentile_int(sorted_locs, 0.90),
        "locals_max": sorted_locs[-1] if sorted_locs else 0,
        "funcs_over_13_locals": len(over_13_details),
        "top20_over_13_locals": over_13_details[:20],
        "total_phi_args": total_phi_args,
        "worst_fn_phi": worst_fn_phi,
        "cyclic_sccs": len(cyclic_sccs),
        "exports": exports,
        "unique_opcodes": len(seen_ops),
        "supported_opcode_table": len(SUPPORTED_SINGLE_OPCODES) - 1 + len(SUPPORTED_0XFC_SUBOPCODES),
        "wasi_imports": 0,
        "tables": 0,
        "elems": 0,
        "floats_simd": 0,
    }


def make_wasm_clang_flags(opt: str | None, extra_flags: list[str] | None) -> list[str]:
    flags = list(BASE_WASM_CLANG_FLAGS)
    if opt is None:
        flags.extend(DEFAULT_OPT_FLAGS)
    else:
        flags.append(f"-{opt}")
    if extra_flags:
        flags.extend(extra_flags)
    return flags


def compile_wasm(
    out_wasm: Path,
    opt: str | None = None,
    extra_flags: list[str] | None = None,
) -> bytes:
    parent_new = not out_wasm.parent.exists()
    out_wasm.parent.mkdir(parents=True, exist_ok=True)
    if parent_new or out_wasm.parent == default_wasm_dir():
        if out_wasm.parent.parent.name == "leanqbe":
            os.chmod(out_wasm.parent.parent, 0o700)
        os.chmod(out_wasm.parent, 0o700)
    clang_flags = make_wasm_clang_flags(opt, extra_flags)
    with tempfile.TemporaryDirectory(prefix="arisca_t1b_build_", dir=str(out_wasm.parent)) as td:
        td_path = Path(td)
        objs: list[Path] = []
        for name in SOLVER_SRCS:
            obj = td_path / f"{name}.o"
            cmd = clang_flags + [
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
            clang_flags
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


def compile_native(
    out_bin: Path,
    opt: str | None = None,
    extra_flags: list[str] | None = None,
    asan: bool = False,
) -> dict[str, object]:
    out_bin.parent.mkdir(parents=True, exist_ok=True)
    opt_flag = f"-{opt}" if opt is not None else "-O3"
    base_flags = [
        "clang++",
        "-std=c++20",
        opt_flag,
        "-DARISCA_FREESTANDING=1",
        f"-I{SRC_DIR}",
    ]
    if asan:
        base_flags.extend(["-fsanitize=address,undefined", "-fno-omit-frame-pointer", "-g"])
    if extra_flags:
        base_flags.extend(extra_flags)

    with tempfile.TemporaryDirectory(prefix="arisca_native_build_", dir=str(out_bin.parent)) as td:
        td_path = Path(td)
        objs: list[Path] = []
        for name in SOLVER_SRCS:
            obj = td_path / f"{name}.o"
            cmd = base_flags + [
                "-Werror=unsafe-buffer-usage",
                "-c",
                str(SRC_DIR / f"{name}.cpp"),
                "-o",
                str(obj),
            ]
            subprocess.run(cmd, check=True)
            objs.append(obj)

        runner_cpp = td_path / "native_runner.cpp"
        runner_cpp.write_text(NATIVE_RUNNER_CPP, encoding="utf-8")
        runner_obj = td_path / "native_runner.o"
        subprocess.run(
            base_flags + ["-c", str(runner_cpp), "-o", str(runner_obj)],
            check=True,
        )
        objs.append(runner_obj)

        tmp_bin = td_path / out_bin.name
        link_cmd = ["clang++"]
        if asan:
            link_cmd.append("-fsanitize=address,undefined")
        link_cmd.extend([str(o) for o in objs] + ["-o", str(tmp_bin)])
        subprocess.run(link_cmd, check=True)

        staged = out_bin.with_suffix(".tmp")
        staged.write_bytes(tmp_bin.read_bytes())
        staged.chmod(0o755)
        os.replace(staged, out_bin)

    return {
        "mode": "native",
        "native_path": str(out_bin),
        "opt": opt_flag,
        "asan": asan,
        "size_bytes": out_bin.stat().st_size,
    }


SHIM_TEST_CPP = r"""
#include <algorithm>
#include <array>
#include <optional>
#include <span>
#include <utility>
#include <vector>

extern "C" int printf(const char* fmt, ...);
extern "C" void abort(void);

#define ARISCA_TEST_CHECK(cond)                                                  \
  do {                                                                           \
    if (!(cond)) {                                                               \
      printf("FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);                     \
      abort();                                                                   \
    }                                                                            \
  } while (0)

namespace {

struct Tracked {
  static inline int live = 0;
  int v{0};
  int* heap_tok{nullptr};
  Tracked() : v(0), heap_tok(new int(0)) { ++live; }
  explicit Tracked(int x) : v(x), heap_tok(new int(x)) { ++live; }
  Tracked(const Tracked& o) : v(o.v), heap_tok(new int(o.v)) { ++live; }
  Tracked(Tracked&& o) noexcept : v(o.v), heap_tok(o.heap_tok) {
    o.v = -999;
    o.heap_tok = nullptr;
    ++live;
  }
  Tracked& operator=(const Tracked& o) {
    if (this != &o) {
      v = o.v;
      if (heap_tok) *heap_tok = o.v;
      else heap_tok = new int(o.v);
    }
    return *this;
  }
  Tracked& operator=(Tracked&& o) noexcept {
    if (this != &o) {
      delete heap_tok;
      v = o.v;
      heap_tok = o.heap_tok;
      o.v = -999;
      o.heap_tok = nullptr;
    }
    return *this;
  }
  ~Tracked() {
    delete heap_tok;
    --live;
  }
  bool operator==(const Tracked& o) const { return v == o.v; }
};

struct alignas(32) Aligned32 {
  uint64_t w[4];
};

}  // namespace

int main() {
  // 1. Empty vector invariants
  {
    std::vector<size_t> v;
    ARISCA_TEST_CHECK(v.empty());
    ARISCA_TEST_CHECK(v.size() == 0);
    ARISCA_TEST_CHECK(v.capacity() == 0);
    ARISCA_TEST_CHECK(v.data() == nullptr);
    ARISCA_TEST_CHECK(v.begin() == v.end());
    v.clear();
    v.resize(0);
    v.reserve(0);
    const size_t* empty_p = nullptr;
    ARISCA_TEST_CHECK(v.insert(v.end(), empty_p, empty_p) == nullptr);
    ARISCA_TEST_CHECK(v.erase(v.begin(), v.end()) == nullptr);
    ARISCA_TEST_CHECK(v.empty());
  }

  // 2. push_back (including self-alias across reallocation), back, pop_back, reserve, resize
  {
    std::vector<size_t> v;
    for (size_t i = 0; i < 64; ++i) {
      v.push_back(i * 3 + 1);
      ARISCA_TEST_CHECK(!v.empty());
      ARISCA_TEST_CHECK(v.back() == i * 3 + 1);
      ARISCA_TEST_CHECK(v.size() == i + 1);
    }
    const size_t old_cap = v.capacity();
    v.resize(old_cap);
    v.push_back(v[0]);
    ARISCA_TEST_CHECK(v.back() == 1);
    v.pop_back();
    ARISCA_TEST_CHECK(v.size() == old_cap);
    v.reserve(old_cap + 50);
    ARISCA_TEST_CHECK(v.capacity() >= old_cap + 50);
    ARISCA_TEST_CHECK(v[0] == 1 && v[63] == 63 * 3 + 1);
    v.resize(10);
    ARISCA_TEST_CHECK(v.size() == 10);
    v.resize(20, 777);
    ARISCA_TEST_CHECK(v.size() == 20 && v[10] == 777 && v[19] == 777);
    v.clear();
    ARISCA_TEST_CHECK(v.empty() && v.size() == 0 && v.capacity() >= old_cap + 50);
  }

  // 3. Non-trivial Tracked: emplace_back, insert, erase, copy/move, self-assign
  {
    {
      std::vector<Tracked> a;
      for (int i = 0; i < 10; ++i) a.emplace_back(i);
      ARISCA_TEST_CHECK(Tracked::live == 10);
      std::array<Tracked, 3> ins{Tracked(100), Tracked(101), Tracked(102)};
      a.insert(a.begin(), ins.begin(), ins.begin());
      a.insert(a.begin(), ins.begin(), ins.end());
      a.insert(a.begin() + 5, ins.begin(), ins.end());
      a.insert(a.end(), ins.begin(), ins.end());
      ARISCA_TEST_CHECK(a.size() == 19);
      ARISCA_TEST_CHECK(a[0].v == 100 && a[1].v == 101 && a[2].v == 102 && a[3].v == 0);
      ARISCA_TEST_CHECK(a[5].v == 100 && a[8].v == 2);
      ARISCA_TEST_CHECK(a[16].v == 100 && a[18].v == 102);

      a.erase(a.begin() + 5, a.begin() + 8);
      ARISCA_TEST_CHECK(a.size() == 16 && a[5].v == 2);
      a.pop_back();
      ARISCA_TEST_CHECK(a.size() == 15);

      std::vector<Tracked> b(a);
      ARISCA_TEST_CHECK(b.size() == a.size() && b[0].v == 100);
      b = b;
      ARISCA_TEST_CHECK(b.size() == a.size());

      std::vector<Tracked> c(std::move(b));
      ARISCA_TEST_CHECK(b.empty() && b.size() == 0 && b.data() == nullptr);
      ARISCA_TEST_CHECK(c.size() == 15 && c[0].v == 100);

      std::vector<Tracked> d;
      d.push_back(Tracked(42));
      d = std::move(c);
      ARISCA_TEST_CHECK(c.empty());
      ARISCA_TEST_CHECK(d.size() == 15 && d[0].v == 100);
      d.clear();
      ARISCA_TEST_CHECK(d.empty());
    }
    ARISCA_TEST_CHECK(Tracked::live == 0);
  }

  // 4. Trivial insert/assign/erase_if/span
  {
    std::vector<uint32_t> x{10, 20, 30, 40};
    std::array<uint32_t, 3> add{5, 6, 7};
    x.insert(x.begin() + 2, add.begin(), add.end());
    ARISCA_TEST_CHECK(x.size() == 7);
    ARISCA_TEST_CHECK(x[0] == 10 && x[2] == 5 && x[4] == 7 && x[5] == 30 && x[6] == 40);
    std::erase_if(x, [](uint32_t v) { return v < 10; });
    ARISCA_TEST_CHECK(x.size() == 4 && x[2] == 30);
    x.assign(5, 99);
    ARISCA_TEST_CHECK(x.size() == 5 && x[4] == 99);
    x.assign(add.begin(), add.end());
    ARISCA_TEST_CHECK(x.size() == 3 && x[0] == 5 && x[2] == 7);
    std::span<const uint32_t> sp(x);
    ARISCA_TEST_CHECK(sp.size() == 3 && sp[1] == 6);
  }

  // 5. Overaligned type
  {
    std::vector<Aligned32> al(5);
    al.push_back(Aligned32{{1, 2, 3, 4}});
    ARISCA_TEST_CHECK((reinterpret_cast<uintptr_t>(al.data()) & 31ULL) == 0ULL);
    ARISCA_TEST_CHECK(al.back().w[3] == 4);
  }

  printf("STL_ASAN_PASS live=%d\n", Tracked::live);
  return 0;
}
"""


def run_shim_asan_test(
    out_dir: Path,
    opt: str | None = None,
    extra_flags: list[str] | None = None,
) -> dict[str, object]:
    out_dir.mkdir(parents=True, exist_ok=True)
    opt_flag = f"-{opt}" if opt is not None else "-O2"
    flags = [
        "clang++",
        "-std=c++20",
        opt_flag,
        "-fsanitize=address,undefined",
        "-fno-omit-frame-pointer",
        "-g",
        "-nostdinc++",
        "-Wno-unqualified-std-cast-call",
        f"-I{INC_DIR}",
    ]
    if extra_flags:
        flags.extend(extra_flags)
    with tempfile.TemporaryDirectory(prefix="arisca_shim_asan_", dir=str(out_dir)) as td:
        td_path = Path(td)
        src = td_path / "shim_test.cpp"
        exe = td_path / "shim_test"
        src.write_text(SHIM_TEST_CPP, encoding="utf-8")
        subprocess.run(flags + [str(src), "-o", str(exe)], check=True)
        res = subprocess.run(["timeout", "30", str(exe)], check=True, capture_output=True, text=True)
        out = res.stdout.strip()
        if "STL_ASAN_PASS live=0" not in out:
            raise RuntimeError(f"Unexpected shim ASan test output: {out}")
    return {"mode": "shim-test", "opt": opt_flag, "asan": True, "result": out}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    default_dir = os.environ.get("ARISCA_WASM_DIR", str(DEFAULT_WASM_DIR))
    ap.add_argument("--out-dir", default=default_dir, help="Output directory (never inside repo)")
    ap.add_argument(
        "--mode",
        choices=("wasm", "native", "shim-test"),
        default=None,
        help="Build/test mode (default: shim-test if --asan, else wasm)",
    )
    ap.add_argument(
        "--opt",
        choices=("O3", "O2", "Os", "Oz"),
        default=None,
        help=(
            "Optimization level (wasm default: -O2 + full-unroll-only + "
            "merge-functions; native default: O3)"
        ),
    )
    ap.add_argument(
        "--extra-flag",
        action="append",
        default=[],
        help="Extra clang++ flag (repeatable)",
    )
    ap.add_argument(
        "--asan",
        action="store_true",
        help="Enable ASan/UBSan (runs freestanding STL shim test; also enables ASan in --mode native)",
    )
    ap.add_argument("--verify-deterministic", action="store_true", help="Compile twice and assert byte-identical SHA-256")
    ap.add_argument("--print-path", action="store_true", help="Print only the output artifact path")
    ap.add_argument("--json", action="store_true", help="Print JSON verification summary")
    args = ap.parse_args()

    mode = args.mode if args.mode is not None else ("shim-test" if args.asan else "wasm")
    out_dir = Path(args.out_dir).resolve()
    if mode == "shim-test":
        info = run_shim_asan_test(out_dir, opt=args.opt, extra_flags=args.extra_flag)
        if args.json:
            print(json.dumps(info, indent=2))
        else:
            print(f"[WasmGuestFull] shim ASan/UBSan test OK ({info['result']}, opt={info['opt']})")
        return 0
    if mode == "native":
        bin_name = "arisca_native_asan" if args.asan else "arisca_native"
        out_bin = out_dir / bin_name
        info = compile_native(out_bin, opt=args.opt, extra_flags=args.extra_flag, asan=args.asan)
        if args.asan:
            info["shim_asan_test"] = run_shim_asan_test(out_dir, opt=args.opt, extra_flags=args.extra_flag)
        if args.print_path:
            print(out_bin)
        elif args.json:
            print(json.dumps(info, indent=2))
        else:
            print(
                f"[WasmGuestFull] built native {out_bin} ({info['size_bytes']} B, "
                f"opt={info['opt']}, asan={info['asan']})"
            )
            if args.asan:
                print(f"[WasmGuestFull] shim ASan/UBSan test OK ({info['shim_asan_test']['result']})")  # type: ignore[index]
        return 0

    out_wasm = out_dir / WASM_NAME
    data = compile_wasm(out_wasm, opt=args.opt, extra_flags=args.extra_flag)
    info = verify_wasm(data)
    info["wasm_path"] = str(out_wasm)
    info["opt_flags"] = DEFAULT_OPT_FLAGS if args.opt is None else [f"-{args.opt}"]
    if args.extra_flag:
        info["extra_flags"] = args.extra_flag

    if args.verify_deterministic:
        with tempfile.TemporaryDirectory(prefix="arisca_t1b_det_", dir=str(out_dir)) as td:
            data2 = compile_wasm(Path(td) / WASM_NAME, opt=args.opt, extra_flags=args.extra_flag)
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
            f"{info['num_funcs']} fns, max_params={info['max_raw_params']} "
            f"(>4: {info['funcs_over_4_params']}), "
            f"locals p50/p90/max={info['locals_p50']}/{info['locals_p90']}/{info['locals_max']} "
            f"(>13: {info['funcs_over_13_locals']}), "
            f"phi={info['total_phi_args']} (worst={info['worst_fn_phi']}), "
            f"cyclic_sccs={info['cyclic_sccs']}, "
            f"ops={info['unique_opcodes']}/{info['supported_opcode_table']}, "
            f"sha256={info['sha256'][:16]}...)"
        )
        top_over13 = info["top20_over_13_locals"]
        if top_over13:
            detail = ", ".join(
                f"{d['name']}(p={d['params']},l={d['locals']},phi={d['phi_args']})"  # type: ignore[index]
                for d in top_over13  # type: ignore[union-attr]
            )
            print(f"[WasmGuestFull] >13-local top-{len(top_over13)}: {detail}")  # type: ignore[arg-type]
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
