#!/usr/bin/env python3
"""Shared stdlib-only FNV-1a-64 and trace-diff helpers for lockstep harnesses."""
from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from collections.abc import Set as AbstractSet
from typing import Any

FNV64_OFFSET_BASIS = 0xCBF29CE484222325
FNV64_PRIME = 0x00000100000001B3
MASK64 = 0xFFFFFFFFFFFFFFFF


def fnv1a_64_bytes(data: bytes, h: int = FNV64_OFFSET_BASIS) -> int:
    """Compute 64-bit FNV-1a over raw bytes."""
    cur = h & MASK64
    for b in data:
        cur = ((cur ^ b) * FNV64_PRIME) & MASK64
    return cur


def fnv1a_64_u64(val: int, h: int = FNV64_OFFSET_BASIS) -> int:
    """Compute 64-bit FNV-1a over one little-endian uint64_t."""
    v = val & MASK64
    cur = h & MASK64
    for _ in range(8):
        cur = ((cur ^ (v & 0xFF)) * FNV64_PRIME) & MASK64
        v >>= 8
    return cur


def c_fnv1a_64_helpers(prefix: str, *, include_bytes_str: bool = True) -> str:
    """Render C99 `static inline` FNV-1a-64 helpers prefixed by `prefix`."""
    parts = [
        f"""static inline uint64_t {prefix}_fnv_init(void) {{
  return 14695981039346656037ULL;
}}""",
    ]
    if include_bytes_str:
        parts.append(
            f"""static inline uint64_t {prefix}_fnv_bytes(uint64_t h, const void *ptr, size_t len) {{
  const uint8_t *p = (const uint8_t *)ptr;
  for (size_t i = 0; i < len; i++) {{
    h ^= (uint64_t)p[i];
    h *= 1099511628211ULL;
  }}
  return h;
}}"""
        )
    parts.append(
        f"""static inline uint64_t {prefix}_fnv_u64(uint64_t h, uint64_t v) {{
  for (int b = 0; b < 8; b++) {{
    h ^= (v & 0xFFULL);
    h *= 1099511628211ULL;
    v >>= 8;
  }}
  return h;
}}"""
    )
    if include_bytes_str:
        parts.append(
            f"""static inline uint64_t {prefix}_fnv_str(uint64_t h, const char *s) {{
  return {prefix}_fnv_bytes(h, s, strlen(s));
}}"""
        )
    return "\n\n".join(parts) + "\n"


def parse_kv_trace_line(
    line: str,
    *,
    prefix: str,
    int_fields: AbstractSet[str],
    lower_fields: AbstractSet[str] = frozenset(),
    allowed_fields: AbstractSet[str] | None = None,
    required_fields: Sequence[str] = (),
) -> dict[str, Any] | None:
    """Parse one tab-separated `<prefix>k=v...` trace line into a typed dictionary."""
    s = line.strip()
    if not s.startswith(prefix):
        return None
    rec: dict[str, Any] = {}
    for tok in s.split("\t")[1:]:
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if allowed_fields is not None and k not in allowed_fields:
            continue
        if k in int_fields:
            rec[k] = int(v, 10)
        elif k in lower_fields:
            rec[k] = v.lower()
        else:
            rec[k] = v
    for req in required_fields:
        if req not in rec:
            return None
    return rec


def diff_record_fields(
    ref_rec: Mapping[str, Any],
    cand_rec: Mapping[str, Any],
    fields: Iterable[str],
    ref_label: str = "ref",
    cand_label: str = "cand",
) -> list[dict[str, Any]]:
    """Return ordered field-level mismatches between two parsed trace records."""
    diffs: list[dict[str, Any]] = []
    for fld in fields:
        rv = ref_rec.get(fld)
        cv = cand_rec.get(fld)
        if rv != cv:
            diffs.append({"field": fld, ref_label: rv, cand_label: cv})
    return diffs
