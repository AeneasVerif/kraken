"""Seeded boundary and random test vector generators for Kraken ISA validation."""

from __future__ import annotations

import random
from typing import Callable, Dict, List, Sequence, Tuple

DIRTY_UPPER_32 = [0xDEAD_BEEF_0000_0000, 0xFFFF_FFFF_0000_0000, 0x1234_5678_0000_0000]
DIRTY_UPPER_16 = [0xDEAD_BEEF_CAFE_0000, 0xFFFF_FFFF_FFFF_0000, 0x1234_5678_9ABC_0000]
DIRTY_UPPER_8 = [0xDEAD_BEEF_CAFE_BA00, 0xFFFF_FFFF_FFFF_FF00, 0x1234_5678_9ABC_DE00]

SHIFT_COUNTS: List[int] = [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 255]


def mask_for_width(width: int) -> int:
    return (1 << width) - 1


def to_signed(val: int, width: int) -> int:
    m = mask_for_width(width)
    v = val & m
    sign = 1 << (width - 1)
    return v - (1 << width) if (v & sign) else v


def trunc_div(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def raw_boundaries(width: int) -> List[int]:
    """Architectural boundary values for an operand of bit-width `width`."""
    m = mask_for_width(width)
    s = 1 << (width - 1)
    vals = [
        0,
        1,
        2,
        width - 1,
        width,
        width + 1,
        0x7F,
        0x80,
        0xFF,
        s - 2,
        s - 1,
        s,
        s + 1,
        m - 1,
        m,
        0x5555_5555_5555_5555,
        0xAAAA_AAAA_AAAA_AAAA,
    ]
    if width >= 16:
        vals.extend([0x7FFF, 0x8000, 0xFFFF])
    if width >= 32:
        vals.extend([31, 32, 33, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF])
    if width >= 64:
        vals.extend([63, 64, 65, 255, 0x1_0000_0000])
    out: List[int] = []
    seen = set()
    for v in vals:
        x = v & m
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def apply_dirty_upper(vals: Sequence[int], width: int) -> List[int]:
    """Attach non-zero upper-bit patterns to values narrower than 64 bits."""
    if width >= 64:
        return [v & mask_for_width(64) for v in vals]
    m = mask_for_width(width)
    uppers = {8: DIRTY_UPPER_8, 16: DIRTY_UPPER_16, 32: DIRTY_UPPER_32}[width]
    out: List[int] = []
    for idx, v in enumerate(vals):
        lo = v & m
        if idx % 2 == 0:
            out.append(lo | uppers[(idx // 2) % len(uppers)])
        else:
            out.append(lo)
    return out


def boundary_values(width: int, include_dirty_upper: bool = True) -> List[int]:
    vals = raw_boundaries(width)
    if include_dirty_upper and width < 64:
        return apply_dirty_upper(vals, width)
    return vals


def bitcnt_values(width: int, include_dirty_upper: bool = True) -> List[int]:
    """Boundary inputs for lzcnt/tzcnt/popcnt/clz/ctz/cls."""
    m = mask_for_width(width)
    vals = [
        0,
        1,
        2,
        3,
        1 << (width // 2),
        1 << (width // 2 - 1),
        1 << (width - 2),
        1 << (width - 1),
        (1 << (width - 1)) | 1,
        m,
        m ^ 1,
        0x5555_5555_5555_5555 & m,
        0xAAAA_AAAA_AAAA_AAAA & m,
        0x00FF_00FF_00FF_00FF & m or (0x0F & m),
        0x8000_0000_0000_0001 & m or (0x81 & m),
    ]
    dedup: List[int] = []
    seen = set()
    for v in vals:
        if v not in seen:
            seen.add(v)
            dedup.append(v)
    if include_dirty_upper and width < 64:
        return apply_dirty_upper(dedup, width)
    return dedup


def gen_values(
    width: int,
    count: int,
    rng: random.Random,
    *,
    kind: str = "default",
    include_dirty_upper: bool = True,
) -> List[int]:
    """Generate `count` deterministic 64-bit values targeting `width`-bit operands."""
    if count <= 0:
        return []
    if kind == "bitcnt":
        pool = bitcnt_values(width, include_dirty_upper=include_dirty_upper)
    elif kind == "shift_count":
        pool = [c for c in SHIFT_COUNTS]
        if include_dirty_upper and width < 64:
            pool = apply_dirty_upper(pool, 8)
    else:
        pool = boundary_values(width, include_dirty_upper=include_dirty_upper)

    if count <= len(pool):
        # Always retain key extremes (0, 1, sign/all-ones) plus a seeded sample of the rest.
        head = pool[: min(4, count)]
        tail_idx = rng.sample(range(len(head), len(pool)), k=min(count - len(head), len(pool) - len(head)))
        res = list(head) + [pool[i] for i in sorted(tail_idx)]
        return res[:count]

    res = list(pool)
    while len(res) < count:
        v = rng.getrandbits(64)
        if width < 64 and not include_dirty_upper:
            v &= mask_for_width(width)
        res.append(v)
    return res[:count]


def safe_x64_div_triples(
    width: int,
    signed: bool,
    count: int,
    rng: random.Random,
) -> List[Tuple[int, int, int]]:
    """Generate (hi, lo, divisor) 64-bit register inputs guaranteed NEVER to trigger #DE on x64.

    For width == 8, caller packs ax = ((hi & 0xff) << 8) | (lo & 0xff).
    For width in (16, 32, 64), hi is loaded into rdx, lo into rax, divisor into src.
    """
    m = mask_for_width(width)
    uppers = {8: DIRTY_UPPER_8, 16: DIRTY_UPPER_16, 32: DIRTY_UPPER_32, 64: [0]}[width]
    triples: List[Tuple[int, int, int]] = []

    if not signed:
        seed_divisors = [1, 2, 3, 7, 16, (1 << (width - 1)) - 1, 1 << (width - 1), m]
        # Deterministic edge cases first
        edges = [
            (0, 0, 1),
            (0, m, 1),
            (0, m, m),
            (1, 0, 2),
            (1, m, 3),
            (m - 1, m, m),
        ]
        for hi, lo, dv in edges:
            hi_w, lo_w, dv_w = hi & m, lo & m, dv & m
            if dv_w != 0 and hi_w < dv_w:
                triples.append((hi_w, lo_w, dv_w))
        while len(triples) < count:
            dv_w = (rng.choice(seed_divisors) if rng.random() < 0.6 else rng.getrandbits(width)) & m
            if dv_w == 0:
                dv_w = 1
            hi_w = 0 if rng.random() < 0.4 else rng.randrange(dv_w)
            lo_w = rng.choice(raw_boundaries(width)) if rng.random() < 0.5 else rng.getrandbits(width)
            lo_w &= m
            triples.append((hi_w, lo_w, dv_w))
    else:
        smin = -(1 << (width - 1))
        smax = (1 << (width - 1)) - 1
        edge_qd = [
            (0, 1, 0),
            (0, -1, 0),
            (smin, 1, 0),
            (smin, 2, 1),
            (smax, 1, 0),
            (smax, -1, 0),
            (smin + 1, -1, 0),
            (12345 & smax, -7, 3),
            (-12345 if width > 8 else -100, 7, -3),
            (smax, smax, smax - 1),
            (smin, smax, -(smax - 1)),
        ]
        q_choices = [0, 1, -1, 2, -2, smin, smin + 1, smax - 1, smax]
        d_choices = [1, -1, 2, -2, 3, -3, 7, -7, smin, smax]

        def _pack_signed(q: int, d: int, rem_hint: int) -> Tuple[int, int, int]:
            prod = q * d
            abs_d = abs(d)
            r_mag = abs(rem_hint) % abs_d if abs_d > 1 else 0
            if prod > 0:
                r = r_mag
            elif prod < 0:
                r = -r_mag
            else:
                r = r_mag if rng.random() < 0.5 else -r_mag
            n = prod + r
            assert trunc_div(n, d) == q
            assert smin <= q <= smax
            n_u = n & ((1 << (2 * width)) - 1)
            lo_w = n_u & m
            hi_w = (n_u >> width) & m
            return (hi_w, lo_w, d & m)

        for q, d, rh in edge_qd:
            triples.append(_pack_signed(q, d, rh))
        while len(triples) < count:
            q = rng.choice(q_choices) if rng.random() < 0.5 else rng.randint(smin, smax)
            d = rng.choice(d_choices) if rng.random() < 0.5 else rng.randint(smin, smax)
            if d == 0:
                d = 1
            rh = rng.getrandbits(width)
            triples.append(_pack_signed(q, d, rh))

    # Add dirty upper halves for narrow widths on alternating entries
    out: List[Tuple[int, int, int]] = []
    for i, (hi_w, lo_w, dv_w) in enumerate(triples[:count]):
        if width < 64 and i % 2 == 1:
            u = uppers[i % len(uppers)]
            if width == 8:
                out.append((hi_w, lo_w | (u & ~0xFFFF), dv_w | u))
            else:
                out.append((hi_w | u, lo_w | u, dv_w | u))
        else:
            out.append((hi_w, lo_w, dv_w))
    return out


# All 12 reachable x86-64 (cf, zf, sf, of) combinations (+ PF=0/1 diversity).
# Each entry: (name, (cf, pf, zf, sf, of), builder(r1, r2) -> list[str])
def _cmp_prelude(a: int, b: int) -> Callable[[str, str], List[str]]:
    def _build(r1: str, r2: str) -> List[str]:
        m1 = f"movq ${a}, %{r1}" if -0x80000000 <= a <= 0x7fffffff else f"movabsq ${a}, %{r1}"
        m2 = f"movq ${b}, %{r2}" if -0x80000000 <= b <= 0x7fffffff else f"movabsq ${b}, %{r2}"
        return [m1, m2, f"cmpq %{r2}, %{r1}"]
    return _build


def _cmp_plus_adx(a: int, b: int, use_adcx: bool, use_adox: bool) -> Callable[[str, str], List[str]]:
    def _build(r1: str, r2: str) -> List[str]:
        lines = _cmp_prelude(a, b)(r1, r2)
        lines.append(f"movq $-1, %{r1}")
        lines.append(f"movq $1, %{r2}")
        if use_adcx:
            lines.append(f"adcx %{r2}, %{r1}")
        if use_adox:
            lines.append(f"movq $-1, %{r1}")
            lines.append(f"adox %{r2}, %{r1}")
        return lines
    return _build


# Ordered so the first 4 hit every flag bit (cf, zf, sf, of, pf) in both 0 and 1 states.
X64_FLAG_STATES: List[Tuple[str, Tuple[int, int, int, int, int], Callable[[str, str], List[str]]]] = [
    ("c0_z0_s0_o0_p0", (0, 0, 0, 0, 0), _cmp_prelude(2, 1)),
    ("c1_z1_s0_o0_p1", (1, 1, 1, 0, 0), _cmp_plus_adx(0, 0, True, False)),
    ("c0_z0_s1_o1_p0", (0, 0, 0, 1, 1), _cmp_plus_adx(-1, 1, False, True)),
    ("c1_z0_s1_o0_p1", (1, 1, 0, 1, 0), _cmp_prelude(1, 2)),
    ("c0_z0_s0_o0_p1", (0, 1, 0, 0, 0), _cmp_prelude(3, 0)),
    ("c0_z0_s0_o1_p1", (0, 1, 0, 0, 1), _cmp_prelude(-9223372036854775808, 1)),
    ("c0_z0_s1_o0_p0", (0, 0, 0, 1, 0), _cmp_prelude(-1, 1)),
    ("c1_z0_s0_o0_p0", (1, 0, 0, 0, 0), _cmp_prelude(0, -1)),
    ("c1_z0_s0_o1_p0", (1, 0, 0, 0, 1), _cmp_plus_adx(0, -1, False, True)),
    ("c1_z0_s1_o1_p0", (1, 0, 0, 1, 1), _cmp_prelude(1, -9223372036854775808)),
    ("c0_z1_s0_o0_p1", (0, 1, 1, 0, 0), _cmp_prelude(0, 0)),
    ("c0_z1_s0_o1_p1", (0, 1, 1, 0, 1), _cmp_plus_adx(0, 0, False, True)),
    ("c1_z1_s0_o1_p1", (1, 1, 1, 0, 1), _cmp_plus_adx(0, 0, True, True)),
]


def x64_flag_prelude(state_idx: int, r1: str = "r14", r2: str = "r15") -> List[str]:
    """Emit straight-line instructions setting x64 CF/PF/ZF/SF/OF to state `state_idx`."""
    _, _, builder = X64_FLAG_STATES[state_idx % len(X64_FLAG_STATES)]
    return builder(r1, r2)


ARM64_FLAG_STATES: List[int] = [0, 15, 5, 10, 1, 2, 4, 8, 3, 6, 7, 9, 11, 12, 13, 14]


def arm64_flag_prelude(nzcv_idx: int, tmp: str = "x27") -> List[str]:
    """Emit AArch64 instructions setting NZCV to one of all 16 combinations."""
    nzcv = ARM64_FLAG_STATES[nzcv_idx % len(ARM64_FLAG_STATES)]
    return [f"subs xzr, {tmp}, {tmp}", f"ccmp {tmp}, {tmp}, #{nzcv}, ne"]
