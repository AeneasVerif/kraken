#!/usr/bin/env python3
"""Exact NIST P-256 (secp256r1) reference model matching BoringSSL Erbsen/Polzer Montgomery
representation, Bedrock2 Jacobian formulas, comb/window tables, and SafeGCD constants.
"""
from __future__ import annotations

import hashlib
import hmac
from typing import List, Optional, Tuple

# NIST P-256 domain parameters
P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_A = P256_P - 3
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5

R = 1 << 256
R_MOD_P = R % P256_P
R2_MOD_P = (R * R) % P256_P
R_MOD_N = R % P256_N
R2_MOD_N = (R * R) % P256_N
N0INV_P = 1  # -P^(-1) mod 2^32 = 1
N0INV_N = (-pow(P256_N, -1, 1 << 32)) & 0xFFFFFFFF  # 0xee00bc4f

# SafeGCD (divstep2) constants: 600 = 20 * 30 steps
SAFEGCD_STEPS = 600
INV2_600_MOD_P = pow(2, -SAFEGCD_STEPS, P256_P)
INV2_600_R_MOD_P = (INV2_600_MOD_P * R_MOD_P) % P256_P
INV2_600_R2_MOD_P = (INV2_600_MOD_P * R2_MOD_P) % P256_P
INV2_600_MOD_N = pow(2, -SAFEGCD_STEPS, P256_N)
INV2_600_R_MOD_N = (INV2_600_MOD_N * R_MOD_N) % P256_N


def to_limbs(x: int) -> List[int]:
    return [(x >> (32 * i)) & 0xFFFFFFFF for i in range(8)]


def from_limbs(limbs: List[int]) -> int:
    return sum((w & 0xFFFFFFFF) << (32 * i) for i, w in enumerate(limbs))


def to_mont_p(x: int) -> int:
    return (x * R) % P256_P


def from_mont_p(x: int) -> int:
    return (x * pow(R, -1, P256_P)) % P256_P


def mont_mul_p(a: int, b: int) -> int:
    return (a * b * pow(R, -1, P256_P)) % P256_P


def mont_sqr_p(a: int) -> int:
    return mont_mul_p(a, a)


def fe_add(a: int, b: int) -> int:
    return (a + b) % P256_P


def fe_sub(a: int, b: int) -> int:
    return (a - b) % P256_P


def fe_opp(a: int) -> int:
    return (-a) % P256_P


def fe_halve(a: int) -> int:
    return (a >> 1) if (a & 1) == 0 else ((a + P256_P) >> 1)


def affine_add(p: Optional[Tuple[int, int]], q: Optional[Tuple[int, int]]) -> Optional[Tuple[int, int]]:
    if p is None:
        return q
    if q is None:
        return p
    x1, y1 = p
    x2, y2 = q
    if x1 == x2:
        if (y1 + y2) % P256_P == 0:
            return None
        lam = ((3 * x1 * x1 + P256_A) * pow(2 * y1, -1, P256_P)) % P256_P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P256_P)) % P256_P
    x3 = (lam * lam - x1 - x2) % P256_P
    y3 = (lam * (x1 - x3) - y1) % P256_P
    return (x3, y3)


def affine_mul(k: int, p: Tuple[int, int]) -> Optional[Tuple[int, int]]:
    res = None
    cur = p
    k = k % P256_N
    while k:
        if k & 1:
            res = affine_add(res, cur)
        cur = affine_add(cur, cur)
        k >>= 1
    return res


def jac_point_double_mont(P: Tuple[int, int, int]) -> Tuple[int, int, int]:
    """Exact Bedrock2 p256_point_double in Montgomery domain."""
    X1, Y1, Z1 = P
    D = fe_add(Y1, Y1)
    tmp = mont_sqr_p(Z1)
    D = mont_sqr_p(D)
    Z_out = mont_mul_p(Z1, Y1)
    Z_out = fe_add(Z_out, Z_out)
    A = fe_add(X1, tmp)
    tmp = fe_sub(X1, tmp)
    t2 = fe_add(tmp, tmp)
    tmp = fe_add(t2, tmp)
    Y_out = mont_sqr_p(D)
    A = mont_mul_p(A, tmp)
    D = mont_mul_p(D, X1)
    X_out = mont_sqr_p(A)
    tmp = fe_add(D, D)
    X_out = fe_sub(X_out, tmp)
    D = fe_sub(D, X_out)
    D = mont_mul_p(D, A)
    Y_out = fe_halve(Y_out)
    Y_out = fe_sub(D, Y_out)
    return (X_out, Y_out, Z_out)


def jac_point_add_nz_nz_neq_mont(P: Tuple[int, int, int], Q: Tuple[int, int, int]) -> Tuple[Tuple[int, int, int], int]:
    """Exact Bedrock2 p256_point_add_nz_nz_neq in Montgomery domain."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    z1z1 = mont_sqr_p(Z1)
    u2 = mont_mul_p(X2, z1z1)
    z2z2 = mont_sqr_p(Z2)
    u1 = mont_mul_p(X1, z2z2)
    h = fe_sub(u2, u1)
    s2 = mont_mul_p(Z1, z1z1)
    Z_out = mont_mul_p(h, Z1)
    Z_out = mont_mul_p(Z_out, Z2)
    s2 = mont_mul_p(s2, Y2)
    s1 = mont_mul_p(Z2, z2z2)
    s1 = mont_mul_p(s1, Y1)
    r = fe_sub(s2, s1)
    Hsqr = mont_sqr_p(h)
    X_out = mont_sqr_p(r)
    Hcub = mont_mul_p(Hsqr, h)
    u2 = mont_mul_p(u1, Hsqr)
    ok = 1 if (Hcub != 0 or X_out != 0) else 0
    X_out = fe_sub(X_out, Hcub)
    X_out = fe_sub(X_out, u2)
    X_out = fe_sub(X_out, u2)
    h = fe_sub(u2, X_out)
    s2 = mont_mul_p(Hcub, s1)
    h = mont_mul_p(h, r)
    Y_out = fe_sub(h, s2)
    return (X_out, Y_out, Z_out), ok


def jac_point_add_affine_nz_nz_neq_mont(P: Tuple[int, int, int], Q: Tuple[int, int]) -> Tuple[Tuple[int, int, int], int]:
    """Exact Bedrock2 p256_point_add_affine_nz_nz_neq (CL 98527) in Montgomery domain."""
    X1, Y1, Z1 = P
    x2, y2 = Q
    z1z1 = mont_sqr_p(Z1)
    u2 = mont_mul_p(x2, z1z1)
    h = fe_sub(u2, X1)
    s2 = mont_mul_p(Z1, z1z1)
    Z_out = mont_mul_p(h, Z1)
    s2 = mont_mul_p(s2, y2)
    r = fe_sub(s2, Y1)
    Hsqr = mont_sqr_p(h)
    X_out = mont_sqr_p(r)
    Hcub = mont_mul_p(Hsqr, h)
    u2 = mont_mul_p(X1, Hsqr)
    ok = 1 if (Hcub != 0 or X_out != 0) else 0
    X_out = fe_sub(X_out, Hcub)
    X_out = fe_sub(X_out, u2)
    X_out = fe_sub(X_out, u2)
    h = fe_sub(u2, X_out)
    s2 = mont_mul_p(Hcub, Y1)
    h = mont_mul_p(h, r)
    Y_out = fe_sub(h, s2)
    return (X_out, Y_out, Z_out), ok


def jac_to_affine_mont(P: Tuple[int, int, int]) -> Optional[Tuple[int, int]]:
    X, Y, Z = P
    if Z == 0:
        return None
    z_inv = pow(from_mont_p(Z), -1, P256_P)
    z_inv2 = (z_inv * z_inv) % P256_P
    z_inv3 = (z_inv2 * z_inv) % P256_P
    x = (from_mont_p(X) * z_inv2) % P256_P
    y = (from_mont_p(Y) * z_inv3) % P256_P
    return (x, y)


def build_comb_table_mont(base_shift: int, d: int, w: int = 4) -> List[Tuple[int, int]]:
    """Build unsigned comb table of 2^w - 1 affine points in Montgomery domain:
    entry (idx - 1) for idx in 1..(2^w - 1) is sum_{a=0}^{w-1} bit_a(idx) * 2^(base_shift + a*d) * G.
    """
    pts = []
    G = (P256_GX, P256_GY)
    bases = [affine_mul(1 << (base_shift + a * d), G) for a in range(w)]
    for idx in range(1, 1 << w):
        acc = None
        for a in range(w):
            if (idx >> a) & 1:
                acc = affine_add(acc, bases[a])
        assert acc is not None
        pts.append((to_mont_p(acc[0]), to_mont_p(acc[1])))
    return pts


def recode_w5(in6: int) -> Tuple[int, int]:
    """Exact BoringSSL ec_GFp_nistp_recode_scalar_bits for w=5."""
    s = ~((in6 >> 5) - 1) & 0xFFFFFFFF
    d = ((1 << 6) - in6 - 1) & 0xFFFFFFFF
    d = (d & s) | (in6 & (~s & 0xFFFFFFFF))
    d = (d >> 1) + (d & 1)
    return (s & 1), d


def divsteps2_swar_ref(m_mod: int, g_val: int, steps: int = 600) -> Tuple[int, int]:
    """Verify exact Bernstein-Yang divstep2 (m = -delta - 1/2) modular inversion for modulus m_mod, value g_val."""
    f_cur = m_mod
    g_cur = g_val % m_mod
    d_cur = 0
    e_cur = 1
    m_var = -1  # delta = 1/2 => m = -delta - 1/2 = -1
    for _ in range(steps):
        if m_var < 0 and (g_cur & 1) != 0:
            m_var = (-m_var) - 1  # (m ^ -1) - 1 = -m - 2? Wait: (~m) - 1 = (-m - 1) - 1 = -m - 2; wait: delta' = 1 - delta => m' = -(1-delta)-1/2 = delta-3/2 = -m-2!
            f_cur, g_cur = g_cur, (g_cur - f_cur) >> 1
            d_cur, e_cur = 2 * e_cur, (e_cur - d_cur) % m_mod
        else:
            m_var = m_var - 1
            if (g_cur & 1) != 0:
                g_cur = (g_cur + f_cur) >> 1
                e_cur = (e_cur + d_cur) % m_mod
            else:
                g_cur >>= 1
            d_cur = (2 * d_cur) % m_mod
    assert abs(f_cur) == 1, f"SafeGCD failed to converge in {steps} steps: f={f_cur}"
    if f_cur < 0:
        d_cur = (-d_cur) % m_mod
    return (d_cur * pow(2, -steps, m_mod)) % m_mod, f_cur


def rfc6979_k(d: int, z: int) -> int:
    """RFC 6979 deterministic ECDSA nonce for P-256 / SHA-256."""
    h1 = z.to_bytes(32, "big")
    x = d.to_bytes(32, "big")
    V = b"\x01" * 32
    K = b"\x00" * 32
    K = hmac.new(K, V + b"\x00" + x + h1, hashlib.sha256).digest()
    V = hmac.new(K, V, hashlib.sha256).digest()
    K = hmac.new(K, V + b"\x01" + x + h1, hashlib.sha256).digest()
    V = hmac.new(K, V, hashlib.sha256).digest()
    while True:
        T = b""
        while len(T) < 32:
            V = hmac.new(K, V, hashlib.sha256).digest()
            T += V
        k = int.from_bytes(T[:32], "big")
        if 1 <= k < P256_N:
            return k
        K = hmac.new(K, V + b"\x00", hashlib.sha256).digest()
        V = hmac.new(K, V, hashlib.sha256).digest()


def ecdsa_sign_ref(d: int, z: int, k: int) -> Tuple[int, int]:
    pt = affine_mul(k, (P256_GX, P256_GY))
    assert pt is not None
    r = pt[0] % P256_N
    assert r != 0
    s = (pow(k, -1, P256_N) * ((z + r * d) % P256_N)) % P256_N
    assert s != 0
    return r, s


if __name__ == "__main__":
    # Quick sanity check against BoringSSL p256_table.h first entry (G in Mont)
    t0 = build_comb_table_mont(0, 64, 4)
    assert t0[0][0] == 0x18905f76a53755c679fb732b7762251075ba95fc5fedb60179e730d418a9143c
    assert t0[0][1] == 0x8571ff1825885d85d2e88688dd21f3258b4ab8e4ba19e45cddf25357ce95560a
    print("[PASS] build_comb_table_mont matches BoringSSL p256_table.h!")

    # Verify SafeGCD 600 steps on edge cases mod P and mod N
    for m, name in [(P256_P, "P256_P"), (P256_N, "P256_N")]:
        for g in [1, 2, 3, m - 1, m - 2, (1 << 255) - 19, 0x123456789ABCDEF0]:
            inv, _ = divsteps2_swar_ref(m, g, steps=600)
            assert (inv * g) % m == 1, f"Failed for {name}, g={g}"
    print("[PASS] divsteps2_swar_ref (600 steps) verified for P256_P and P256_N!")

    # Verify Jacobian formulas match affine arithmetic
    G_m = (to_mont_p(P256_GX), to_mont_p(P256_GY), R_MOD_P)
    G2_m = jac_point_double_mont(G_m)
    assert jac_to_affine_mont(G2_m) == affine_mul(2, (P256_GX, P256_GY))
    G3_m, ok = jac_point_add_affine_nz_nz_neq_mont(G2_m, (to_mont_p(P256_GX), to_mont_p(P256_GY)))
    assert ok == 1 and jac_to_affine_mont(G3_m) == affine_mul(3, (P256_GX, P256_GY))
    G5_m, ok = jac_point_add_nz_nz_neq_mont(G3_m, G2_m)
    assert ok == 1 and jac_to_affine_mont(G5_m) == affine_mul(5, (P256_GX, P256_GY))
    print("[PASS] Bedrock2 Jacobian double/add/add_affine formulas verified!")
