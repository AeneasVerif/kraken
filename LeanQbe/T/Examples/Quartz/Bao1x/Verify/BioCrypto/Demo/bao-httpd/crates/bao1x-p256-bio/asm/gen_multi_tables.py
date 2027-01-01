#!/usr/bin/env python3
"""Generate signed 2x4 comb tables and SafeGCD/Montgomery constants for 3-core & 4-core P-256 ECDSA.

Writes kern_multi_ecdsa/p256_multi_tables.inc and verifies exact mathematical reconstruction
across all ecdsa_sign, mul_base_edge, and synthetic Q01==Q23 / Q01==Q2 doubling-collision vectors.
"""
from __future__ import annotations

import json
import os
import sys
from typing import List, Tuple

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
if OUT_DIR not in sys.path:
    sys.path.insert(0, OUT_DIR)

import p256_ref as ref

G = (ref.P256_GX, ref.P256_GY)

# Zero-from_mont / zero-inv2_600 SafeGCD initial e0 constants (600 steps):
#   mod P (Jac):  e0_p    = 2^{-216} mod P => d_out = Z_m^{-1} * 2^{600} * 2^{-216} = Z^{-1} * 2^{128} mod P
#   mod P (XYZZ): e0_p_zz = 2^{-344} mod P => d_out = ZZ_m^{-1} * 2^{600} * 2^{-344} = ZZ^{-1} mod P (normal!)
#                 fe_mul(X_m, ZZ^{-1}) = X * ZZ^{-1} mod P (normal domain in 1 single fe_mul!)
#   mod N:        e0_n    = 2^{-344} mod N => d_out = k^{-1} * 2^{600} * 2^{-344} = k^{-1} * 2^{256} mod N (Mont!)
E0_SAFEGCD_P = pow(2, -216, ref.P256_P)
E0_SAFEGCD_P_ZZ = pow(2, -344, ref.P256_P)
E0_SAFEGCD_N = pow(2, -344, ref.P256_N)


def build_signed_comb_table_mont(base_shift: int, tooth_stride: int, w: int = 4) -> List[Tuple[int, int]]:
    """Build 2^(w-1) affine points in Montgomery domain for a signed comb.
    Entry idx in 0..(2^(w-1)-1) corresponds to:
      scalar = 2^base_shift * (2^((w-1)*tooth_stride)
               + sum_{a=0}^{w-2} (2*((idx >> a) & 1) - 1) * 2^(a*tooth_stride))
    """
    pts: List[Tuple[int, int]] = []
    for idx in range(1 << (w - 1)):
        sc = 1 << ((w - 1) * tooth_stride)
        for a in range(w - 1):
            sign = 1 if ((idx >> a) & 1) else -1
            sc += sign * (1 << (a * tooth_stride))
        sc = (sc << base_shift) % ref.P256_N
        pt = ref.affine_mul(sc, G)
        assert pt is not None
        pts.append((ref.to_mont_p(pt[0]), ref.to_mont_p(pt[1])))
    return pts


def fmt_words(label: str, vals: List[int]) -> str:
    lines = ["    .balign 4", f"{label}:"]
    for i in range(0, len(vals), 4):
        chunk = ", ".join(f"0x{w:08x}" for w in vals[i:i + 4])
        lines.append(f"    .word {chunk}")
    return "\n".join(lines)


def fmt_signed_comb_pair(label_lo: str, label_hi: str, base: int, d: int, w: int = 4) -> str:
    pts_lo = build_signed_comb_table_mont(base, 2 * d, w)
    pts_hi = build_signed_comb_table_mont(base + d, 2 * d, w)
    out = []
    for label, pts, off in [(label_lo, pts_lo, base), (label_hi, pts_hi, base + d)]:
        out.append("    .balign 4")
        out.append(f"{label}:")
        for idx, (xm, ym) in enumerate(pts):
            xl = ", ".join(f"0x{v:08x}" for v in ref.to_limbs(xm))
            yl = ", ".join(f"0x{v:08x}" for v in ref.to_limbs(ym))
            out.append(f"    /* idx={idx} (base={off}, stride={2*d}) */")
            out.append(f"    .word {xl}")
            out.append(f"    .word {yl}")
    return "\n".join(out)


def sim_signed_comb_slice(b_slice: int, tbl_lo: List[Tuple[int, int]], tbl_hi: List[Tuple[int, int]], d: int) -> Tuple[int, int, int]:
    """Exact bit-accurate model of one core's 2x4 signed comb in Montgomery Jacobian coords."""

    def lookup(tbl: List[Tuple[int, int]], bit_off: int) -> Tuple[int, int]:
        u = 0
        for a in range(4):
            u |= ((b_slice >> (bit_off + a * 2 * d)) & 1) << a
        b3 = (u >> 3) & 1
        neg_mask = 0 if b3 else 0xFFFFFFFF
        idx = (u ^ neg_mask) & 7
        xm, ym = tbl[idx]
        if neg_mask:
            ym = ref.fe_opp(ym)
        return (xm, ym)

    # j = d - 1: init with hi(d-1), then madd lo(d-1)
    x_hi, y_hi = lookup(tbl_hi, (d - 1) + d)
    acc = (x_hi, y_hi, ref.R_MOD_P)
    pt_lo = lookup(tbl_lo, d - 1)
    acc, ok = ref.jac_point_add_affine_nz_nz_neq_mont(acc, pt_lo)
    assert ok == 1, f"Exception in init madd at d={d}"

    for j in range(d - 2, -1, -1):
        acc = ref.jac_point_double_mont(acc)
        pt_hi = lookup(tbl_hi, j + d)
        acc, ok = ref.jac_point_add_affine_nz_nz_neq_mont(acc, pt_hi)
        assert ok == 1, f"Exception in hi madd at d={d}, j={j}"
        pt_lo = lookup(tbl_lo, j)
        acc, ok = ref.jac_point_add_affine_nz_nz_neq_mont(acc, pt_lo)
        assert ok == 1, f"Exception in lo madd at d={d}, j={j}"
    return acc


def verify_comb_models() -> None:
    with open(os.path.join(SCRATCH, "p256_vectors.json")) as f:
        vecs = json.load(f)

    # Prebuild tables once
    t3 = [
        (build_signed_comb_table_mont(0, 22, 4), build_signed_comb_table_mont(11, 22, 4), 11),
        (build_signed_comb_table_mont(88, 22, 4), build_signed_comb_table_mont(99, 22, 4), 11),
        (build_signed_comb_table_mont(176, 20, 4), build_signed_comb_table_mont(186, 20, 4), 10),
    ]
    t4 = [
        (build_signed_comb_table_mont(64 * c, 16, 4), build_signed_comb_table_mont(64 * c + 8, 16, 4), 8)
        for c in range(4)
    ]

    # Construct synthetic final-add doubling collision scalars:
    # 4-core: Q01 == Q23 (128-bit split)
    s23 = ref.P256_N >> 128
    assert s23 & 1 == 1
    s01 = (s23 << 128) - ref.P256_N
    k_coll_4c = (s23 << 128) + s01
    assert 1 <= k_coll_4c < ref.P256_N and (k_coll_4c & 1) == 1

    # 3-core: Q01 == Q2 (176-bit split)
    s2 = ref.P256_N >> 176
    assert s2 & 1 == 1
    s01_3c = (s2 << 176) - ref.P256_N
    k_coll_3c = (s2 << 176) + s01_3c
    assert 1 <= k_coll_3c < ref.P256_N and (k_coll_3c & 1) == 1

    test_ks = (
        [int(v["k"], 16) for v in vecs["ecdsa_sign"]]
        + [int(v["k"], 16) for v in vecs["mul_base_edge"]]
        + [k_coll_4c, k_coll_3c, ref.P256_N - k_coll_4c, ref.P256_N - k_coll_3c]
    )

    hit_4c_dbl = 0
    hit_3c_dbl = 0
    for k in test_ks:
        exp_pt = ref.affine_mul(k, G)
        assert exp_pt is not None
        exp_x = exp_pt[0]

        kp = k if (k & 1) else (ref.P256_N - k)
        assert (kp & 1) == 1 and 1 <= kp < (1 << 256)
        b = (kp >> 1) | (1 << 255)

        # --- Verify 3-Core (88 + 88 + 80) ---
        q0 = sim_signed_comb_slice(b & ((1 << 88) - 1), *t3[0])
        q1 = sim_signed_comb_slice((b >> 88) & ((1 << 88) - 1), *t3[1])
        q2 = sim_signed_comb_slice((b >> 176) & ((1 << 80) - 1), *t3[2])
        q01, ok = ref.jac_point_add_nz_nz_neq_mont(q0, q1)
        assert ok == 1 and q01[2] != 0
        r_add, _ = ref.jac_point_add_nz_nz_neq_mont(q01, q2)
        r_dbl = ref.jac_point_double_mont(q2)
        if r_add[2] == 0:
            hit_3c_dbl += 1
            R3 = r_dbl
        else:
            R3 = r_add
        d_hw_p = (pow(R3[2], -1, ref.P256_P) * pow(2, 600, ref.P256_P) * E0_SAFEGCD_P) % ref.P256_P
        x_got = ref.mont_mul_p(R3[0], ref.mont_sqr_p(d_hw_p))
        assert x_got == exp_x, f"3-core mismatch for k={hex(k)}"

        # --- Verify 4-Core (64 + 64 + 64 + 64) ---
        p0 = sim_signed_comb_slice(b & ((1 << 64) - 1), *t4[0])
        p1 = sim_signed_comb_slice((b >> 64) & ((1 << 64) - 1), *t4[1])
        p2 = sim_signed_comb_slice((b >> 128) & ((1 << 64) - 1), *t4[2])
        p3 = sim_signed_comb_slice((b >> 192) & ((1 << 64) - 1), *t4[3])
        p01, ok1 = ref.jac_point_add_nz_nz_neq_mont(p0, p1)
        p23, ok2 = ref.jac_point_add_nz_nz_neq_mont(p2, p3)
        assert ok1 == 1 and p01[2] != 0
        assert ok2 == 1 and p23[2] != 0
        r_add4, _ = ref.jac_point_add_nz_nz_neq_mont(p01, p23)
        r_dbl4 = ref.jac_point_double_mont(p23)
        if r_add4[2] == 0:
            hit_4c_dbl += 1
            R4 = r_dbl4
        else:
            R4 = r_add4
        d_hw_p4 = (pow(R4[2], -1, ref.P256_P) * pow(2, 600, ref.P256_P) * E0_SAFEGCD_P) % ref.P256_P
        x_got4 = ref.mont_mul_p(R4[0], ref.mont_sqr_p(d_hw_p4))
        assert x_got4 == exp_x, f"4-core mismatch for k={hex(k)}"
        # Also verify XYZZ ZZ^{-1} direct 1-mul formula with E0_SAFEGCD_P_ZZ = 2^{-344} mod P
        zz_m4 = ref.mont_sqr_p(R4[2])
        d_hw_zz4 = (pow(zz_m4, -1, ref.P256_P) * pow(2, 600, ref.P256_P) * E0_SAFEGCD_P_ZZ) % ref.P256_P
        assert ref.mont_mul_p(R4[0], d_hw_zz4) == exp_x, f"4-core XYZZ ZZ^-1 mismatch for k={hex(k)}"

    assert hit_3c_dbl == 2 and hit_4c_dbl == 2, f"Expected 2 collision hits each, got 3c={hit_3c_dbl}, 4c={hit_4c_dbl}"
    print(f"[PASS] Verified {len(test_ks)} vectors (incl. 3-core & 4-core doubling collisions: hit_3c={hit_3c_dbl}, hit_4c={hit_4c_dbl})!")
    print(f"       k_coll_3c = {hex(k_coll_3c)}")
    print(f"       k_coll_4c = {hex(k_coll_4c)}")


def main() -> None:
    verify_comb_models()
    out = [
        "/* Autogenerated by gen_multi_tables.py — 3-Core & 4-Core Signed 2x4 Comb Tables & Constants */",
        "    .section .rodata",
        "",
        "#ifdef NEED_E0_SAFEGCD_P",
        fmt_words("const_e0_sg_p", ref.to_limbs(E0_SAFEGCD_P)),
        "#endif",
        "",
        "#ifdef NEED_E0_SAFEGCD_P_ZZ",
        fmt_words("const_e0_sg_p_zz", ref.to_limbs(E0_SAFEGCD_P_ZZ)),
        "#endif",
        "",
        "#ifdef NEED_E0_SAFEGCD_N",
        fmt_words("const_e0_sg_n", ref.to_limbs(E0_SAFEGCD_N)),
        "#endif",
        "",
        "#ifdef NEED_CONST_R2_N",
        fmt_words("const_R2_n", ref.to_limbs(ref.R2_MOD_N)),
        "#endif",
        "",
        "#ifdef NEED_CONST_N",
        fmt_words("const_N", ref.to_limbs(ref.P256_N)),
        "#endif",
        "",
        "#ifdef NEED_CONST_KN4",
        fmt_words("const_KN4", ref.to_limbs((1 << 256) - ref.P256_N)[:4]),
        "#endif",
        "",
        "/* === 3-Core Signed 2x4 Combs (88 + 88 + 80 = 256 bits, 1,024 B/core) === */",
        "#ifdef NEED_TBL_3C_C0",
        fmt_signed_comb_pair("tbl_lo", "tbl_hi", 0, 11, 4),
        "#endif",
        "#ifdef NEED_TBL_3C_C1",
        fmt_signed_comb_pair("tbl_lo", "tbl_hi", 88, 11, 4),
        "#endif",
        "#ifdef NEED_TBL_3C_C2",
        fmt_signed_comb_pair("tbl_lo", "tbl_hi", 176, 10, 4),
        "#endif",
        "",
        "/* === 4-Core Signed 2x4 Combs (64 + 64 + 64 + 64 = 256 bits, 1,024 B/core) === */",
        "#ifdef NEED_TBL_4C_C0",
        fmt_signed_comb_pair("tbl_lo", "tbl_hi", 0, 8, 4),
        "#endif",
        "#ifdef NEED_TBL_4C_C1",
        fmt_signed_comb_pair("tbl_lo", "tbl_hi", 64, 8, 4),
        "#endif",
        "#ifdef NEED_TBL_4C_C2",
        fmt_signed_comb_pair("tbl_lo", "tbl_hi", 128, 8, 4),
        "#endif",
        "#ifdef NEED_TBL_4C_C3",
        fmt_signed_comb_pair("tbl_lo", "tbl_hi", 192, 8, 4),
        "#endif",
        "",
    ]
    out_p = os.path.join(OUT_DIR, "p256_multi_tables.inc")
    with open(out_p, "w") as f:
        f.write("\n".join(out))
    print(f"Generated {out_p} ({os.path.getsize(out_p)} bytes)")


if __name__ == "__main__":
    main()
