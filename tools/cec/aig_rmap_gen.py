#!/usr/bin/env python3
"""Parse binary (.aig) / ASCII (.aag) AIGER files and emit deterministic RMAP1 maps.

RMAP1 wire format (little-endian uint32 words):
  - header (16 B): [magic=0x31504D52 ("RMP1"), version=1, L1, n_pi_const]
  - latch map (4 * L1 B): u32 entry per impl latch l in [0, L1):
      * 2 * gold_latch + inv   (inv in {0, 1}, requires 2 * gold_latch + inv < 2 * L0)
      * 0xFFFFFFFF             (FD_RMAP_FREE)
      * 0xFFFFFFFE             (FD_RMAP_CONST0)
      * 0xFFFFFFFD             (FD_RMAP_CONST1)
  - PI const constraints (8 * n_pi_const B, strictly increasing pi_idx):
      * (u32 pi_idx, u32 const_val in {0, 1})
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import pathlib
import struct
import sys

MAGIC_RMAP1 = 0x31504D52
RMAP_VERSION = 1
FD_RMAP_FREE = 0xFFFFFFFF
FD_RMAP_CONST0 = 0xFFFFFFFE
FD_RMAP_CONST1 = 0xFFFFFFFD
MAX_LATCH_CODE = FD_RMAP_CONST1 - 1


@dataclass(frozen=True)
class AigerMeta:
    """Header counts and symbol tables extracted from an .aig or .aag file."""

    fmt: str
    M: int
    I: int
    L: int
    O: int
    A: int
    pi_names: dict[int, str]
    latch_names: dict[int, str]
    po_names: dict[int, str]


def _parse_header_line(line: bytes) -> tuple[str, int, int, int, int, int, int, int, int, int]:
    try:
        text = line.decode("ascii")
    except UnicodeDecodeError as exc:
        raise ValueError("AIGER header is not valid ASCII") from exc
    parts = text.strip().split()
    if not (6 <= len(parts) <= 10) or parts[0] not in ("aag", "aig"):
        raise ValueError(f"expected 'aig|aag M I L O A [B C J F]', got {text!r}")
    try:
        nums = [int(tok, 10) for tok in parts[1:]]
    except ValueError as exc:
        raise ValueError(f"non-integer AIGER header counts: {text!r}") from exc
    M, I, L, O, A = nums[:5]
    B, C, J, F = (nums[5:] + [0, 0, 0, 0])[:4]
    if min(M, I, L, O, A, B, C, J, F) < 0 or M != I + L + A:
        raise ValueError(f"invalid AIGER header counts: {(M, I, L, O, A, B, C, J, F)}")
    if C != 0:
        raise ValueError(f"AIGER invariant constraints (C={C}) are not supported")
    return parts[0], M, I, L, O, A, B, C, J, F


def _parse_sym_lines(
    raw: bytes, I: int, L: int, O: int
) -> tuple[dict[int, str], dict[int, str], dict[int, str]]:
    pi_names: dict[int, str] = {}
    latch_names: dict[int, str] = {}
    po_names: dict[int, str] = {}
    if not raw:
        return pi_names, latch_names, po_names
    for raw_line in raw.splitlines():
        if raw_line == b"c":
            break
        if not raw_line:
            continue
        try:
            line = raw_line.decode("ascii")
        except UnicodeDecodeError as exc:
            raise ValueError("non-ASCII line in AIGER symbol table") from exc
        if len(line) < 3 or line[0] not in ("i", "l", "o") or " " not in line:
            raise ValueError(f"malformed AIGER symbol table line: {line!r}")
        head, name = line.split(" ", 1)
        kind, idx_str = head[0], head[1:]
        if not idx_str.isdigit():
            raise ValueError(f"invalid symbol index in line: {line!r}")
        idx = int(idx_str, 10)
        if not name:
            raise ValueError(f"empty symbol name in line: {line!r}")
        if kind == "i":
            if idx >= I:
                raise ValueError(f"PI symbol index {idx} >= I={I}")
            if idx in pi_names:
                raise ValueError(f"duplicate PI symbol index {idx}")
            pi_names[idx] = name
        elif kind == "l":
            if idx >= L:
                raise ValueError(f"latch symbol index {idx} >= L={L}")
            if idx in latch_names:
                raise ValueError(f"duplicate latch symbol index {idx}")
            latch_names[idx] = name
        else:
            if idx >= O:
                raise ValueError(f"PO symbol index {idx} >= O={O}")
            if idx in po_names:
                raise ValueError(f"duplicate PO symbol index {idx}")
            po_names[idx] = name
    return pi_names, latch_names, po_names


def _skip_uleb128(data: bytes, pos: int) -> int:
    n = len(data)
    shift = 0
    while pos < n:
        b = data[pos]
        pos += 1
        if (b & 0x80) == 0:
            return pos
        shift += 7
        if shift > 63:
            raise ValueError("ULEB128 overflow in binary AIGER gate table")
    raise ValueError("truncated binary AIGER gate table")


def _read_line(data: bytes, pos: int) -> tuple[bytes, int]:
    nl = data.find(b"\n", pos)
    if nl < 0:
        raise ValueError("unexpected EOF reading AIGER text line")
    return data[pos:nl], nl + 1


def parse_aiger_meta(data: bytes) -> AigerMeta:
    """Parse AIGER 1.0/1.9 header counts and symbol table from binary .aig or ASCII .aag bytes."""
    hdr_line, pos = _read_line(data, 0)
    fmt, M, I, L, O, A, B, C, J, F = _parse_header_line(hdr_line)
    if fmt == "aig":
        for _ in range(L + O + B + C):
            _, pos = _read_line(data, pos)
        j_sizes: list[int] = []
        for _ in range(J):
            ln, pos = _read_line(data, pos)
            try:
                sz = int(ln.decode("ascii").strip(), 10)
            except (UnicodeDecodeError, ValueError) as exc:
                raise ValueError("invalid AIGER 1.9 justice size") from exc
            if sz < 0:
                raise ValueError(f"negative AIGER 1.9 justice size {sz}")
            j_sizes.append(sz)
        for _ in range(sum(j_sizes) + F):
            _, pos = _read_line(data, pos)
        for _ in range(2 * A):
            pos = _skip_uleb128(data, pos)
        pi_names, latch_names, po_names = _parse_sym_lines(data[pos:], I, L, O)
    else:
        for _ in range(I + L + O + B + C):
            _, pos = _read_line(data, pos)
        j_sizes = []
        for _ in range(J):
            ln, pos = _read_line(data, pos)
            try:
                sz = int(ln.decode("ascii").strip().split()[0], 10)
            except (IndexError, UnicodeDecodeError, ValueError) as exc:
                raise ValueError("invalid AIGER 1.9 justice size") from exc
            if sz < 0:
                raise ValueError(f"negative AIGER 1.9 justice size {sz}")
            j_sizes.append(sz)
        for _ in range(sum(j_sizes) + F + A):
            _, pos = _read_line(data, pos)
        pi_names, latch_names, po_names = _parse_sym_lines(data[pos:], I, L, O)
    return AigerMeta(
        fmt=fmt,
        M=M,
        I=I,
        L=L,
        O=O,
        A=A,
        pi_names=pi_names,
        latch_names=latch_names,
        po_names=po_names,
    )


def _invert_unique(table: dict[int, str], kind: str) -> dict[str, int]:
    inv: dict[str, int] = {}
    for idx, name in table.items():
        if name in inv:
            raise ValueError(f"duplicate {kind} symbol name {name!r}")
        inv[name] = idx
    return inv


def _resolve_pi_spec(spec: str, gold: AigerMeta, impl: AigerMeta) -> tuple[int, int]:
    if "=" not in spec:
        raise ValueError(f"expected '<pi_idx_or_name>=<0|1>', got {spec!r}")
    lhs, rhs = spec.split("=", 1)
    if rhs not in ("0", "1"):
        raise ValueError(f"PI constant value must be 0 or 1, got {rhs!r}")
    val = int(rhs, 10)
    g_by_name = _invert_unique(gold.pi_names, "gold PI")
    i_by_name = _invert_unique(impl.pi_names, "impl PI")
    if lhs in g_by_name or lhs in i_by_name:
        if lhs in g_by_name and lhs in i_by_name and g_by_name[lhs] != i_by_name[lhs]:
            raise ValueError(
                f"PI symbol {lhs!r} has mismatched indices {g_by_name[lhs]} vs {i_by_name[lhs]}"
            )
        idx = g_by_name[lhs] if lhs in g_by_name else i_by_name[lhs]
    elif lhs.isdigit():
        idx = int(lhs, 10)
    else:
        raise ValueError(f"unknown PI specifier {lhs!r}")
    if idx >= gold.I or idx >= impl.I:
        raise ValueError(f"PI index {idx} out of range (gold.I={gold.I}, impl.I={impl.I})")
    return idx, val


def _resolve_latch_spec(spec: str, impl: AigerMeta, require_val: bool) -> tuple[int, int]:
    if require_val:
        if "=" not in spec:
            raise ValueError(f"expected '<latch_idx_or_name>=<0|1>', got {spec!r}")
        lhs, rhs = spec.split("=", 1)
        if rhs not in ("0", "1"):
            raise ValueError(f"latch constant value must be 0 or 1, got {rhs!r}")
        code = FD_RMAP_CONST0 if rhs == "0" else FD_RMAP_CONST1
    else:
        lhs = spec
        code = FD_RMAP_FREE
    i_by_name = _invert_unique(impl.latch_names, "impl latch")
    if lhs in i_by_name:
        idx = i_by_name[lhs]
    elif lhs.isdigit():
        idx = int(lhs, 10)
    else:
        raise ValueError(f"unknown impl latch specifier {lhs!r}")
    if idx >= impl.L:
        raise ValueError(f"impl latch index {idx} >= L1={impl.L}")
    return idx, code


def build_rmap(
    gold: AigerMeta,
    impl: AigerMeta,
    match_mode: str = "auto",
    allow_free_impl: bool = False,
    pi_consts: list[str] | None = None,
    const_latches: list[str] | None = None,
    free_latches: list[str] | None = None,
) -> bytes:
    """Construct a validated RMAP1 binary payload mapping impl onto gold."""
    if gold.O != impl.O:
        raise ValueError(f"PO count mismatch: gold.O={gold.O}, impl.O={impl.O}")
    if gold.L > (MAX_LATCH_CODE // 2):
        raise ValueError(f"gold.L={gold.L} exceeds RMAP1 latch code range")

    use_names = match_mode == "name" or (
        match_mode == "auto" and bool(gold.latch_names) and bool(impl.latch_names)
    )
    if match_mode not in ("auto", "name", "order"):
        raise ValueError(f"invalid match_mode: {match_mode!r}")

    overrides: dict[int, int] = {}
    for spec in const_latches or []:
        idx, code = _resolve_latch_spec(spec, impl, require_val=True)
        if idx in overrides and overrides[idx] != code:
            raise ValueError(f"conflicting override for impl latch {idx}")
        overrides[idx] = code
    for spec in free_latches or []:
        idx, code = _resolve_latch_spec(spec, impl, require_val=False)
        if idx in overrides and overrides[idx] != code:
            raise ValueError(f"conflicting override for impl latch {idx}")
        overrides[idx] = code

    latch_entries: list[int] = []
    if use_names:
        g_latches = _invert_unique(gold.latch_names, "gold latch")
        _invert_unique(impl.latch_names, "impl latch")
        for l_idx in range(impl.L):
            if l_idx in overrides:
                latch_entries.append(overrides[l_idx])
                continue
            name = impl.latch_names.get(l_idx)
            if name is None:
                if allow_free_impl:
                    latch_entries.append(FD_RMAP_FREE)
                    continue
                raise ValueError(f"missing impl latch symbol for l{l_idx} in name mode")
            if name in g_latches:
                latch_entries.append(2 * g_latches[name])
            elif allow_free_impl:
                latch_entries.append(FD_RMAP_FREE)
            else:
                raise ValueError(f"unmatched impl latch symbol {name!r} (use --allow-free-impl)")
    else:
        for l_idx in range(impl.L):
            if l_idx in overrides:
                latch_entries.append(overrides[l_idx])
            elif l_idx < gold.L:
                latch_entries.append(2 * l_idx)
            elif allow_free_impl:
                latch_entries.append(FD_RMAP_FREE)
            else:
                raise ValueError(
                    f"impl latch {l_idx} >= gold.L={gold.L} in order mode "
                    "(use --allow-free-impl)"
                )

    pi_map: dict[int, int] = {}
    for spec in pi_consts or []:
        idx, val = _resolve_pi_spec(spec, gold, impl)
        if idx in pi_map and pi_map[idx] != val:
            raise ValueError(f"conflicting --const values for PI {idx}")
        pi_map[idx] = val
    sorted_pis = sorted(pi_map.items())

    parts = [struct.pack("<4I", MAGIC_RMAP1, RMAP_VERSION, impl.L, len(sorted_pis))]
    if latch_entries:
        parts.append(struct.pack(f"<{len(latch_entries)}I", *latch_entries))
    for idx, val in sorted_pis:
        parts.append(struct.pack("<2I", idx, val))
    return b"".join(parts)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate RMAP1 binary map for two AIGER files.")
    parser.add_argument("--aig0", required=True, help="Gold AIGER file (.aig or .aag)")
    parser.add_argument("--aig1", required=True, help="Impl AIGER file (.aig or .aag)")
    parser.add_argument("-o", "--output", required=True, help="Output RMAP1 binary path")
    parser.add_argument(
        "--match-mode",
        choices=("auto", "name", "order"),
        default="auto",
        help="Latch matching strategy (default: auto)",
    )
    parser.add_argument(
        "--allow-free-impl",
        action="store_true",
        help="Map unmatched impl latches to FD_RMAP_FREE",
    )
    parser.add_argument(
        "--const",
        action="append",
        default=[],
        metavar="PI=0|1",
        help="Constrain shared PI (by index or symbol name) to 0 or 1",
    )
    parser.add_argument(
        "--const-latch",
        action="append",
        default=[],
        metavar="LATCH=0|1",
        help="Override impl latch (by index or symbol name) as FD_RMAP_CONST0/1",
    )
    parser.add_argument(
        "--free-latch",
        action="append",
        default=[],
        metavar="LATCH",
        help="Override impl latch (by index or symbol name) as FD_RMAP_FREE",
    )
    args = parser.parse_args(argv)

    try:
        gold = parse_aiger_meta(pathlib.Path(args.aig0).read_bytes())
        impl = parse_aiger_meta(pathlib.Path(args.aig1).read_bytes())
        payload = build_rmap(
            gold=gold,
            impl=impl,
            match_mode=args.match_mode,
            allow_free_impl=args.allow_free_impl,
            pi_consts=args.const,
            const_latches=args.const_latch,
            free_latches=args.free_latch,
        )
    except (OSError, ValueError) as exc:
        print(f"aig_rmap_gen: error: {exc}", file=sys.stderr)
        return 1

    out_path = pathlib.Path(args.output)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
