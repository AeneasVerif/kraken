#!/usr/bin/env python3
"""Authoritative Fiat-Crypto field specifications, edge vectors, and bigint parity oracle.

Covers all 5 target curve families across Wave 1 / Wave 1.5:
  - curve25519_fe51 : 5x51 unsaturated Solinas mod (2^255 - 19)
  - curve25519_fe64 : 4x64 saturated Solinas mod (2^255 - 19)
  - p256_mont       : 4x64 Montgomery (R = 2^256) mod (2^256 - 2^224 + 2^192 + 2^96 - 1)
  - poly1305_fe44   : 3x(44,43,43) unsaturated Solinas mod (2^130 - 5)
  - secp256k1_fe52  : 5x(52,52,52,52,48) Dettman mod (2^256 - 2^32 - 977)
"""

from __future__ import annotations

import argparse
import ctypes
import dataclasses
import json
import sys
from typing import Callable

sys.dont_write_bytecode = True

MASK64 = (1 << 64) - 1


@dataclasses.dataclass(frozen=True)
class FamilySpec:
    name: str
    n_limbs: int
    weights: tuple[int, ...]
    limb_bits: tuple[int, ...]
    prime: int
    tight_max: tuple[int, ...]
    loose_max: tuple[int, ...]
    strict_mod_lt_p: bool
    mont_r: int | None
    ops: tuple[str, ...]


P25519 = (1 << 255) - 19
P256 = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
PPOLY1305 = (1 << 130) - 5
PSECP256K1 = (1 << 256) - (1 << 32) - 977

FAMILIES: dict[str, FamilySpec] = {
    "curve25519_fe51": FamilySpec(
        name="curve25519_fe51",
        n_limbs=5,
        weights=(0, 51, 102, 153, 204),
        limb_bits=(51, 51, 51, 51, 51),
        prime=P25519,
        tight_max=(0x8000000000000,) * 5,
        loose_max=(0x18000000000000,) * 5,
        strict_mod_lt_p=False,
        mont_r=None,
        ops=("mul", "sqr", "carry", "add", "sub", "opp"),
    ),
    "curve25519_fe64": FamilySpec(
        name="curve25519_fe64",
        n_limbs=4,
        weights=(0, 64, 128, 192),
        limb_bits=(64, 64, 64, 64),
        prime=P25519,
        tight_max=(MASK64,) * 4,
        loose_max=(MASK64,) * 4,
        strict_mod_lt_p=False,
        mont_r=None,
        ops=("mul", "sqr", "add", "sub"),
    ),
    "p256_mont": FamilySpec(
        name="p256_mont",
        n_limbs=4,
        weights=(0, 64, 128, 192),
        limb_bits=(64, 64, 64, 64),
        prime=P256,
        tight_max=(MASK64,) * 4,
        loose_max=(MASK64,) * 4,
        strict_mod_lt_p=True,
        mont_r=1 << 256,
        ops=("mul", "sqr", "add", "sub", "opp"),
    ),
    "poly1305_fe44": FamilySpec(
        name="poly1305_fe44",
        n_limbs=3,
        weights=(0, 44, 87),
        limb_bits=(44, 43, 43),
        prime=PPOLY1305,
        tight_max=(0x100000000000, 0x80000000000, 0x80000000000),
        loose_max=(0x300000000000, 0x180000000000, 0x180000000000),
        strict_mod_lt_p=False,
        mont_r=None,
        ops=("mul", "sqr", "carry", "add", "sub", "opp"),
    ),
    "secp256k1_fe52": FamilySpec(
        name="secp256k1_fe52",
        n_limbs=5,
        weights=(0, 52, 104, 156, 208),
        limb_bits=(52, 52, 52, 52, 48),
        prime=PSECP256K1,
        tight_max=(0x1FFFFFFFFFFFFE,) * 4 + (0x1FFFFFFFFFFFE,),
        loose_max=(0x1FFFFFFFFFFFFE,) * 4 + (0x1FFFFFFFFFFFE,),
        strict_mod_lt_p=False,
        mont_r=None,
        ops=("mul", "sqr"),
    ),
}


def eval_limbs(fam: str, limbs: list[int] | tuple[int, ...]) -> int:
    spec = FAMILIES[fam]
    if len(limbs) != spec.n_limbs:
        raise ValueError(f"{fam}: expected {spec.n_limbs} limbs, got {len(limbs)}")
    return sum(int(x) << w for x, w in zip(limbs, spec.weights))


def encode_canon(fam: str, value: int) -> list[int]:
    spec = FAMILIES[fam]
    v = int(value) % spec.prime
    out: list[int] = []
    for w, bw in zip(spec.weights, spec.limb_bits):
        out.append((v >> w) & ((1 << bw) - 1))
    return out


def ref_op_int(fam: str, op: str, a_limbs: list[int], b_limbs: list[int] | None = None) -> int:
    spec = FAMILIES[fam]
    a = eval_limbs(fam, a_limbs) % spec.prime
    b = (eval_limbs(fam, b_limbs) % spec.prime) if b_limbs is not None else 0
    if op == "mul":
        res = (a * b) % spec.prime
        if spec.mont_r is not None:
            res = (res * pow(spec.mont_r, -1, spec.prime)) % spec.prime
        return res
    if op == "sqr":
        res = (a * a) % spec.prime
        if spec.mont_r is not None:
            res = (res * pow(spec.mont_r, -1, spec.prime)) % spec.prime
        return res
    if op == "carry":
        return a
    if op == "add":
        return (a + b) % spec.prime
    if op == "sub":
        return (a - b) % spec.prime
    if op == "opp":
        return (-a) % spec.prime
    raise ValueError(f"Unsupported op {op!r}")


def input_bounds(fam: str, op: str) -> tuple[int, ...]:
    spec = FAMILIES[fam]
    if op in ("add", "sub", "opp"):
        return spec.tight_max
    return spec.loose_max


def is_valid_input(fam: str, op: str, limbs: list[int]) -> bool:
    spec = FAMILIES[fam]
    if len(limbs) != spec.n_limbs:
        return False
    bounds = input_bounds(fam, op)
    for x, hi in zip(limbs, bounds):
        if x < 0 or x > hi:
            return False
    if spec.strict_mod_lt_p and eval_limbs(fam, limbs) >= spec.prime:
        return False
    return True


def edge_vectors(fam: str, op: str, include_all_single_bits: bool = True) -> list[tuple[str, list[int]]]:
    spec = FAMILIES[fam]
    bounds = input_bounds(fam, op)
    vecs: list[tuple[str, list[int]]] = []
    seen: set[tuple[int, ...]] = set()

    def add(name: str, limbs: list[int]) -> None:
        if is_valid_input(fam, op, limbs):
            key = tuple(limbs)
            if key not in seen:
                seen.add(key)
                vecs.append((name, limbs))

    add("zero", [0] * spec.n_limbs)
    add("one", [1] + [0] * (spec.n_limbs - 1))
    add("p_minus_1", encode_canon(fam, spec.prime - 1))
    add("p_minus_2", encode_canon(fam, spec.prime - 2))

    if spec.mont_r is not None:
        add("R_mod_p", encode_canon(fam, spec.mont_r % spec.prime))
        add("R2_mod_p", encode_canon(fam, (spec.mont_r * spec.mont_r) % spec.prime))

    all_ones_limb = [(1 << bw) - 1 for bw in spec.limb_bits]
    add("all_ones_limbs", all_ones_limb)
    add("max_in_bounds", list(bounds))

    if spec.strict_mod_lt_p:
        # Max carry-stress patterns strictly < P256
        add("p_carry_3fff", [MASK64, MASK64, MASK64, 0xFFFFFFFF00000000])
        add("p_low192_ones", [MASK64, MASK64, MASK64, 0])
        add("p_minus_2_64", [MASK64, 0x00000000FFFFFFFE, 0, 0xFFFFFFFF00000001])

    add("alt_even", [all_ones_limb[i] if i % 2 == 0 else 0 for i in range(spec.n_limbs)])
    add("alt_odd", [all_ones_limb[i] if i % 2 == 1 else 0 for i in range(spec.n_limbs)])

    if include_all_single_bits:
        for l, bw in enumerate(spec.limb_bits):
            for bit in range(bw + 1):
                if bit >= 64:
                    continue
                v = [0] * spec.n_limbs
                v[l] = 1 << bit
                add(f"bit_{l}_{bit}", v)
    else:
        for l, bw in enumerate(spec.limb_bits):
            for bit in (0, bw // 2, bw - 1):
                v = [0] * spec.n_limbs
                v[l] = 1 << bit
                add(f"bit_{l}_{bit}", v)

    return vecs


class Xoshiro256SS:
    """SplitMix64 + xoshiro256** matching fiat_bench.c bit-for-bit."""

    def __init__(self, seed: int) -> None:
        st = seed & MASK64
        self.s: list[int] = []
        for _ in range(4):
            st = (st + 0x9E3779B97F4A7C15) & MASK64
            z = st
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
            z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
            self.s.append((z ^ (z >> 31)) & MASK64)

    def next_u64(self) -> int:
        s = self.s
        x = (s[1] * 5) & MASK64
        rot = ((x << 7) | (x >> 57)) & MASK64
        res = (rot * 9) & MASK64
        t = (s[1] << 17) & MASK64
        s[2] ^= s[0]
        s[3] ^= s[1]
        s[1] ^= s[2]
        s[0] ^= s[3]
        s[2] ^= t
        s[3] = ((s[3] << 45) | (s[3] >> 19)) & MASK64
        return res


def random_valid_limbs(fam: str, op: str, rng: Xoshiro256SS, adversarial: bool = False) -> list[int]:
    spec = FAMILIES[fam]
    bounds = input_bounds(fam, op)
    while True:
        out: list[int] = []
        for i, lim in enumerate(bounds):
            if adversarial:
                cands = [
                    0,
                    1,
                    lim,
                    lim - 1 if lim > 0 else 0,
                    (1 << spec.limb_bits[i]) - 1,
                    1 << (spec.limb_bits[i] - 1),
                    (1 << (spec.limb_bits[i] // 2)) - 1,
                    rng.next_u64() if lim == MASK64 else (rng.next_u64() % (lim + 1)),
                ]
                out.append(cands[rng.next_u64() & 7])
            else:
                r = rng.next_u64()
                out.append(r if lim == MASK64 else (r % (lim + 1)))
        if not spec.strict_mod_lt_p or eval_limbs(fam, out) < spec.prime:
            return out


def verify_shared_object(
    so_path: str,
    family: str,
    op: str,
    symbol: str,
    prng_count: int = 4096,
    seed: int = 0x564543544F5253,
) -> tuple[bool, int]:
    spec = FAMILIES[family]
    arity = 1 if op in ("sqr", "opp", "carry") else 2
    lib = ctypes.CDLL(so_path)
    fn = getattr(lib, symbol)
    arr_t = ctypes.c_uint64 * spec.n_limbs
    if arity == 2:
        fn.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64)]
    else:
        fn.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64)]
    fn.restype = None

    edges = edge_vectors(family, op, include_all_single_bits=True)
    checked = 0
    out_buf = arr_t()

    # Core edge pairs (limit full cross to non-single-bit + sample single-bit so Python runs <0.2s)
    core_edges = [v for name, v in edges if not name.startswith("bit_")]
    sb_edges = [v for name, v in edges if name.startswith("bit_")]
    for a in core_edges:
        partners = core_edges if arity == 2 else [core_edges[0]]
        for b in partners:
            ab = arr_t(*a)
            bb = arr_t(*b)
            if arity == 2:
                fn(out_buf, ab, bb)
            else:
                fn(out_buf, ab)
            got = eval_limbs(family, list(out_buf)) % spec.prime
            exp = ref_op_int(family, op, a, b if arity == 2 else None)
            if got != exp:
                print(f"FAIL [{symbol}] edge a={a} b={b} got={hex(got)} exp={hex(exp)}", file=sys.stderr)
                return False, checked
            checked += 1

    for a in sb_edges:
        partners = [core_edges[1], core_edges[2 % len(core_edges)]] if arity == 2 else [core_edges[0]]
        for b in partners:
            ab = arr_t(*a)
            bb = arr_t(*b)
            if arity == 2:
                fn(out_buf, ab, bb)
            else:
                fn(out_buf, ab)
            got = eval_limbs(family, list(out_buf)) % spec.prime
            exp = ref_op_int(family, op, a, b if arity == 2 else None)
            if got != exp:
                print(f"FAIL [{symbol}] single-bit a={a} got={hex(got)} exp={hex(exp)}", file=sys.stderr)
                return False, checked
            checked += 1

    rng = Xoshiro256SS(seed)
    for idx in range(prng_count):
        adv = (idx & 7) == 7
        a = random_valid_limbs(family, op, rng, adv)
        b = random_valid_limbs(family, op, rng, adv) if arity == 2 else None
        ab = arr_t(*a)
        if arity == 2:
            assert b is not None
            bb = arr_t(*b)
            fn(out_buf, ab, bb)
        else:
            fn(out_buf, ab)
        got = eval_limbs(family, list(out_buf)) % spec.prime
        exp = ref_op_int(family, op, a, b)
        if got != exp:
            print(f"FAIL [{symbol}] PRNG #{idx} a={a} b={b} got={hex(got)} exp={hex(exp)}", file=sys.stderr)
            return False, checked
        checked += 1

    return True, checked


def main() -> int:
    ap = argparse.ArgumentParser(description="Fiat-Crypto vector spec & bigint parity verifier")
    ap.add_argument("--family", choices=sorted(FAMILIES.keys()), required=True)
    ap.add_argument("--op", choices=("mul", "sqr", "add", "sub", "opp", "carry"), default="mul")
    ap.add_argument("--dump-edges", action="store_true", help="Print edge vectors as JSON")
    ap.add_argument("--verify-so", help="Shared library .so to verify against Python bigint oracle")
    ap.add_argument("--symbol", help="Exported symbol in --verify-so")
    ap.add_argument("--count", type=int, default=4096, help="PRNG vector count for --verify-so")
    args = ap.parse_args()

    if args.dump_edges:
        edges = [{"name": n, "limbs": [hex(x) for x in v]} for n, v in edge_vectors(args.family, args.op)]
        print(json.dumps({"family": args.family, "op": args.op, "edges": edges}, indent=2))
        return 0

    if args.verify_so:
        if not args.symbol:
            ap.error("--symbol is required with --verify-so")
        ok, n = verify_shared_object(args.verify_so, args.family, args.op, args.symbol, args.count)
        print(f"{'PASS' if ok else 'FAIL'} {args.symbol} ({args.family}:{args.op}) checked={n}")
        return 0 if ok else 1

    ap.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
