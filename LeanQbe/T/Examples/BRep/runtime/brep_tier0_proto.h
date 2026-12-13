#ifndef BREP_TIER0_PROTO_H
#define BREP_TIER0_PROTO_H

#include <stdint.h>
#include <stddef.h>

typedef uint8_t  u8;
typedef uint32_t u32;
typedef int32_t  i32;
typedef uint64_t u64;
typedef int64_t  i64;

/* LeanQbe Extended-C0 compatible intrinsics */
static inline u64 c0_clz64(u64 x) {
    return (x == 0ULL) ? 64ULL : (u64)__builtin_clzll(x);
}

typedef struct { u64 lo; u64 hi; } u128_pair;
static inline u128_pair c0_umul128(u64 a, u64 b) {
    __uint128_t p = (__uint128_t)a * (__uint128_t)b;
    u128_pair r;
    r.lo = (u64)p;
    r.hi = (u64)(p >> 64);
    return r;
}

/* 1. Pure-GPR Dual-Arch 60-bit Shared-Exponent Ball (16 B, 0 BiPool, Amd64+Arm64!)
 * Value: if rad_m == FB64_INDET -> indeterminate (encloses all R)
 *        else [(mid_m - rad_m) * 2^exp, (mid_m + rad_m) * 2^exp]
 * Invariants: |mid_m| < 2^60, rad_m < 2^30, exp in [-2^29, 2^29]. */
#define FB64_INDET   0xFFFFFFFFu
#define FB64_MAX_RAD 0x3FFFFFFFu
#define FB64_MAX_MID ((i64)((1ULL << 60) - 1ULL))
#define FB64_MAX_EXP ((i32)(1 << 29))

typedef struct {
    i64 mid_m;
    u32 rad_m;
    i32 exp;
} BrepFb64;
_Static_assert(sizeof(BrepFb64) == 16, "BrepFb64 must be 16 bytes");

/* 2. Certified 2D/3D Outer AABBs stored as monotonic u64 IEEE-754 order-keys */
typedef struct {
    u64 umin_k; u64 umax_k;
    u64 vmin_k; u64 vmax_k;
} BrepIvBox2;
_Static_assert(sizeof(BrepIvBox2) == 32, "BrepIvBox2 must be 32 bytes");

typedef struct {
    u64 xmin_k; u64 xmax_k;
    u64 ymin_k; u64 ymax_k;
    u64 zmin_k; u64 zmax_k;
} BrepIvBox3;
_Static_assert(sizeof(BrepIvBox3) == 48, "BrepIvBox3 must be 48 bytes");

/* 3. Flat 64B-node BVH */
#define BREP_BVH_LEAF 1u
typedef struct {
    BrepIvBox3 bbox;
    u32        left_or_first;
    u32        right_or_cnt;
    u32        flags;
    u32        pad;
} BrepBvhNode;
_Static_assert(sizeof(BrepBvhNode) == 64, "BrepBvhNode must be 64 bytes");

/* 4. 7-axis 14-DOP */
typedef struct {
    u64 lo_k[7];
    u64 hi_k[7];
} BrepDop14;
_Static_assert(sizeof(BrepDop14) == 112, "BrepDop14 must be 112 bytes");

/* 5. Centered-form implicit surface proxy (plane / quadric) */
#define BREP_PROXY_NONE    0ULL
#define BREP_PROXY_PLANE   1ULL
#define BREP_PROXY_QUADRIC 2ULL
typedef struct {
    u64      kind;
    u64      flags;
    BrepFb64 center[3];
    BrepFb64 coeff[10];
} BrepIvSurfProxy;
_Static_assert(sizeof(BrepIvSurfProxy) == 224, "BrepIvSurfProxy must be 224 bytes");

/* --- Monotonic IEEE-754 order-key bijection (pure GPR, Amd64+Arm64!) --- */
static inline u64 brep_f64_bits_to_key(u64 u) {
    if ((u & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) return 0x8000000000000000ULL;
    return ((u & 0x8000000000000000ULL) != 0ULL) ? (~u) : (u ^ 0x8000000000000000ULL);
}

static inline u64 brep_key_to_f64_bits(u64 k) {
    if (k == 0x8000000000000000ULL) return 0ULL;
    return ((k & 0x8000000000000000ULL) != 0ULL) ? (k ^ 0x8000000000000000ULL) : (~k);
}

static inline u64 brep_ivbox3_overlaps(const BrepIvBox3 *a, const BrepIvBox3 *b) {
    if (a->xmax_k < b->xmin_k || b->xmax_k < a->xmin_k) return 0ULL;
    if (a->ymax_k < b->ymin_k || b->ymax_k < a->ymin_k) return 0ULL;
    if (a->zmax_k < b->zmin_k || b->zmax_k < a->zmin_k) return 0ULL;
    return 1ULL;
}

static inline u64 brep_dop14_overlaps(const BrepDop14 *a, const BrepDop14 *b) {
    for (u64 i = 0; i < 7; i++) {
        if (a->hi_k[i] < b->lo_k[i] || b->hi_k[i] < a->lo_k[i]) return 0ULL;
    }
    return 1ULL;
}

/* --- Pure-GPR BrepFb64 Engine --- */
static inline BrepFb64 fb64_indet(void) {
    BrepFb64 b = {0, FB64_INDET, 0};
    return b;
}

static inline u64 fb64_abs_i64(i64 x) {
    return (x < 0) ? (0ULL - (u64)x) : (u64)x;
}

/* Normalize signed magnitude (neg, am) + error rad + exp into valid BrepFb64 */
static inline BrepFb64 fb64_pack(u64 neg, u64 am, u64 rad, i64 exp) {
    if (am == 0ULL && rad == 0ULL) {
        BrepFb64 z = {0, 0u, 0};
        return z;
    }
    /* Right-shift if am >= 2^60 or rad >= 2^30 */
    u64 s = 0ULL;
    if (am >= (1ULL << 60)) {
        u64 s1 = 4ULL - c0_clz64(am);
        if (s1 > s) s = s1;
    }
    if (rad > (u64)FB64_MAX_RAD) {
        u64 s2 = 34ULL - c0_clz64(rad);
        if (s2 > s) s = s2;
    }
    if (s > 0ULL) {
        if (s >= 64ULL) return fb64_indet();
        u64 mask = (1ULL << s) - 1ULL;
        u64 rem = am & mask;
        am = am >> s;
        /* ceil((rad + rem) / 2^s): avoid u64 overflow by splitting */
        u64 r_lo = (rad & mask) + rem;
        u64 r_hi = (rad >> s) + (r_lo >> s) + ((r_lo & mask) != 0ULL ? 1ULL : 0ULL);
        rad = r_hi;
        exp += (i64)s;
        /* One possible carry if rad just hit 2^30 */
        if (rad > (u64)FB64_MAX_RAD) {
            u64 rem2 = am & 1ULL;
            am >>= 1;
            rad = (rad + rem2 + 1ULL) >> 1;
            exp += 1;
        }
    } else if (am != 0ULL && am < (1ULL << 59) && rad < (1ULL << 29)) {
        /* Left-shift to keep ~59-bit mantissa precision without overflowing rad */
        u64 max_m = c0_clz64(am) - 4ULL; /* am < 2^60 after shift */
        u64 max_r = (rad == 0ULL) ? max_m : (c0_clz64(rad) - 34ULL);
        u64 ls = (max_m < max_r) ? max_m : max_r;
        if (ls > 0ULL && (exp - (i64)ls) >= -(i64)FB64_MAX_EXP) {
            am <<= ls;
            rad <<= ls;
            exp -= (i64)ls;
        }
    }
    if (exp > (i64)FB64_MAX_EXP || exp < -(i64)FB64_MAX_EXP ||
        am >= (1ULL << 60) || rad > (u64)FB64_MAX_RAD) {
        return fb64_indet();
    }
    BrepFb64 out;
    out.mid_m = neg ? -(i64)am : (i64)am;
    out.rad_m = (u32)rad;
    out.exp = (i32)exp;
    return out;
}

static inline BrepFb64 fb64_from_i64(i64 x) {
    u64 neg = (x < 0) ? 1ULL : 0ULL;
    return fb64_pack(neg, fb64_abs_i64(x), 0ULL, 0);
}

static inline BrepFb64 fb64_from_f64_bits(u64 bits) {
    u64 neg = bits >> 63;
    u64 bexp = (bits >> 52) & 0x7FFULL;
    u64 frac = bits & 0xFFFFFFFFFFFFFULL;
    if (bexp == 0x7FFULL) return fb64_indet();
    if (bexp == 0ULL) {
        if (frac == 0ULL) { BrepFb64 z = {0, 0u, 0}; return z; }
        return fb64_pack(neg, frac, 0ULL, -1074);
    }
    return fb64_pack(neg, (1ULL << 52) | frac, 0ULL, (i64)bexp - 1075);
}

static inline BrepFb64 fb64_neg(BrepFb64 a) {
    if (a.rad_m == FB64_INDET) return a;
    a.mid_m = -a.mid_m;
    return a;
}

/* Exact sign: +1 strictly positive, -1 strictly negative, 0 uncertain/contains zero */
static inline i32 fb64_sgn(BrepFb64 a) {
    if (a.rad_m == FB64_INDET) return 0;
    if (a.mid_m > (i64)a.rad_m) return 1;
    if (a.mid_m < -(i64)a.rad_m) return -1;
    return 0;
}

static inline BrepFb64 fb64_add(BrepFb64 a, BrepFb64 b) {
    if (a.rad_m == FB64_INDET || b.rad_m == FB64_INDET) return fb64_indet();
    if (a.exp < b.exp) { BrepFb64 t = a; a = b; b = t; }
    i64 diff = (i64)a.exp - (i64)b.exp;
    if (diff >= 61) {
        /* Entire ball b has magnitude < 2^61 * 2^{b.exp} <= 2^{a.exp} => error <= 1 ulp of a */
        u64 extra = (b.mid_m == 0 && b.rad_m == 0u) ? 0ULL : 1ULL;
        u64 neg = (a.mid_m < 0) ? 1ULL : 0ULL;
        return fb64_pack(neg, fb64_abs_i64(a.mid_m), (u64)a.rad_m + extra, (i64)a.exp);
    }
    u64 bm_abs = fb64_abs_i64(b.mid_m);
    u64 b_neg = (b.mid_m < 0) ? 1ULL : 0ULL;
    u64 bm_s = bm_abs >> (u64)diff;
    u64 br_s = (u64)b.rad_m;
    if (diff > 0) {
        u64 mask = (1ULL << (u64)diff) - 1ULL;
        u64 rem = bm_abs & mask;
        u64 r_lo = (br_s & mask) + rem;
        br_s = (br_s >> (u64)diff) + (r_lo >> (u64)diff) + ((r_lo & mask) != 0ULL ? 1ULL : 0ULL);
    }
    i64 bm_signed = b_neg ? -(i64)bm_s : (i64)bm_s;
    i64 sum = a.mid_m + bm_signed; /* |a.mid_m| < 2^60, |bm_signed| < 2^60 => no overflow! */
    u64 neg = (sum < 0) ? 1ULL : 0ULL;
    return fb64_pack(neg, fb64_abs_i64(sum), (u64)a.rad_m + br_s, (i64)a.exp);
}

static inline BrepFb64 fb64_sub(BrepFb64 a, BrepFb64 b) {
    return fb64_add(a, fb64_neg(b));
}

static inline BrepFb64 fb64_mul(BrepFb64 a, BrepFb64 b) {
    if (a.rad_m == FB64_INDET || b.rad_m == FB64_INDET) return fb64_indet();
    u64 ma = fb64_abs_i64(a.mid_m);
    u64 mb = fb64_abs_i64(b.mid_m);
    u64 ra = (u64)a.rad_m;
    u64 rb = (u64)b.rad_m;
    u64 neg = ((a.mid_m < 0) ^ (b.mid_m < 0)) ? 1ULL : 0ULL;
    u128_pair p = c0_umul128(ma, mb);
    /* Error bound: ma*rb + mb*ra + ra*rb (each < 2^90) */
    u128_pair e1 = c0_umul128(ma, rb);
    u128_pair e2 = c0_umul128(mb, ra);
    u64 e3 = ra * rb; /* < 2^60 */
    u64 elo = e1.lo + e2.lo;
    u64 ehi = e1.hi + e2.hi + (elo < e1.lo ? 1ULL : 0ULL);
    u64 elo2 = elo + e3;
    ehi += (elo2 < elo ? 1ULL : 0ULL);
    elo = elo2;
    /* Choose right-shift s so p >> s < 2^60 AND err >> s < 2^30 */
    u64 s = 0ULL;
    if (p.hi != 0ULL) {
        s = 68ULL - c0_clz64(p.hi);
    } else if (p.lo >= (1ULL << 60)) {
        s = 4ULL - c0_clz64(p.lo);
    }
    u64 se = 0ULL;
    if (ehi != 0ULL) {
        se = 98ULL - c0_clz64(ehi);
    } else if (elo > (u64)FB64_MAX_RAD) {
        se = 34ULL - c0_clz64(elo);
    }
    if (se > s) s = se;
    if (s >= 120ULL) return fb64_indet();
    u64 m_out, rem_nz = 0ULL;
    if (s == 0ULL) {
        m_out = p.lo;
    } else if (s < 64ULL) {
        m_out = (p.lo >> s) | (p.hi << (64ULL - s));
        rem_nz = ((p.lo & ((1ULL << s) - 1ULL)) != 0ULL) ? 1ULL : 0ULL;
    } else {
        u64 s2 = s - 64ULL;
        m_out = p.hi >> s2;
        rem_nz = (p.lo != 0ULL || (s2 > 0ULL && (p.hi & ((1ULL << s2) - 1ULL)) != 0ULL)) ? 1ULL : 0ULL;
    }
    u64 r_out;
    if (s == 0ULL) {
        r_out = elo;
    } else if (s < 64ULL) {
        u64 r_nz = ((elo & ((1ULL << s) - 1ULL)) != 0ULL) ? 1ULL : 0ULL;
        r_out = ((elo >> s) | (ehi << (64ULL - s))) + r_nz;
    } else {
        u64 s2 = s - 64ULL;
        u64 r_nz = (elo != 0ULL || (s2 > 0ULL && (ehi & ((1ULL << s2) - 1ULL)) != 0ULL)) ? 1ULL : 0ULL;
        r_out = (ehi >> s2) + r_nz;
    }
    return fb64_pack(neg, m_out, r_out + rem_nz, (i64)a.exp + (i64)b.exp + (i64)s);
}

/* Tight ball squaring: ALWAYS >= 0!
 * - If |m| <= r: x^2 in [0, (|m|+r)^2] -> mid = (|m|+r)^2 / 2, rad = (|m|+r)^2 / 2
 * - If |m| >  r: x^2 in [(|m|-r)^2, (|m|+r)^2] -> mid = m^2 + r^2, rad = 2*|m|*r */
static inline BrepFb64 fb64_sqr(BrepFb64 a) {
    if (a.rad_m == FB64_INDET) return fb64_indet();
    u64 ma = fb64_abs_i64(a.mid_m);
    u64 ra = (u64)a.rad_m;
    u128_pair m_val, r_val;
    i64 exp_adj = 0;
    if (ma <= ra) {
        u64 hi = ma + ra; /* < 2^31 */
        u128_pair sq = c0_umul128(hi, hi);
        /* Divide by 2 via exp_adj = -1 (exact in scaled integer domain!) */
        m_val = sq;
        r_val = sq;
        exp_adj = -1;
    } else {
        u128_pair m2 = c0_umul128(ma, ma);
        u64 r2 = ra * ra;
        u64 mlo = m2.lo + r2;
        m_val.lo = mlo;
        m_val.hi = m2.hi + (mlo < m2.lo ? 1ULL : 0ULL);
        u128_pair mr = c0_umul128(ma, ra);
        r_val.hi = (mr.hi << 1) | (mr.lo >> 63);
        r_val.lo = mr.lo << 1;
    }
    u64 s = 0ULL;
    if (m_val.hi != 0ULL) s = 68ULL - c0_clz64(m_val.hi);
    else if (m_val.lo >= (1ULL << 60)) s = 4ULL - c0_clz64(m_val.lo);
    u64 se = 0ULL;
    if (r_val.hi != 0ULL) se = 98ULL - c0_clz64(r_val.hi);
    else if (r_val.lo > (u64)FB64_MAX_RAD) se = 34ULL - c0_clz64(r_val.lo);
    if (se > s) s = se;
    if (s >= 120ULL) return fb64_indet();
    u64 m_out, rem_nz = 0ULL, r_out;
    if (s == 0ULL) {
        m_out = m_val.lo;
        r_out = r_val.lo;
    } else if (s < 64ULL) {
        m_out = (m_val.lo >> s) | (m_val.hi << (64ULL - s));
        rem_nz = ((m_val.lo & ((1ULL << s) - 1ULL)) != 0ULL) ? 1ULL : 0ULL;
        u64 r_nz = ((r_val.lo & ((1ULL << s) - 1ULL)) != 0ULL) ? 1ULL : 0ULL;
        r_out = ((r_val.lo >> s) | (r_val.hi << (64ULL - s))) + r_nz;
    } else {
        u64 s2 = s - 64ULL;
        m_out = m_val.hi >> s2;
        rem_nz = (m_val.lo != 0ULL || (s2 > 0ULL && (m_val.hi & ((1ULL << s2) - 1ULL)) != 0ULL)) ? 1ULL : 0ULL;
        u64 r_nz = (r_val.lo != 0ULL || (s2 > 0ULL && (r_val.hi & ((1ULL << s2) - 1ULL)) != 0ULL)) ? 1ULL : 0ULL;
        r_out = (r_val.hi >> s2) + r_nz;
    }
    return fb64_pack(0ULL, m_out, r_out + rem_nz, 2LL * (i64)a.exp + (i64)s + exp_adj);
}

/* Convert [lo_k, hi_k] order-key interval to BrepFb64 centered ball */
static inline BrepFb64 fb64_from_key_interval(u64 lo_k, u64 hi_k) {
    BrepFb64 lo = fb64_from_f64_bits(brep_key_to_f64_bits(lo_k));
    BrepFb64 hi = fb64_from_f64_bits(brep_key_to_f64_bits(hi_k));
    BrepFb64 sum = fb64_add(lo, hi);
    BrepFb64 diff = fb64_sub(hi, lo);
    if (sum.rad_m == FB64_INDET || diff.rad_m == FB64_INDET) return fb64_indet();
    /* mid = sum / 2, half-width = diff / 2 */
    sum.exp -= 1;
    diff.exp -= 1;
    /* Total radius = sum.rad + |diff.mid| + diff.rad, aligned at sum.exp */
    BrepFb64 halfw = fb64_pack(0ULL, fb64_abs_i64(diff.mid_m) + (u64)diff.rad_m, 0ULL, (i64)diff.exp);
    if (halfw.rad_m == FB64_INDET) return fb64_indet();
    /* Widen sum by +/- halfw */
    BrepFb64 hi_b = fb64_add(sum, halfw);
    BrepFb64 lo_b = fb64_sub(sum, halfw);
    if (hi_b.rad_m == FB64_INDET || lo_b.rad_m == FB64_INDET) return fb64_indet();
    /* Align sum & halfw directly */
    i64 e_max = (sum.exp > halfw.exp) ? (i64)sum.exp : (i64)halfw.exp;
    if (e_max - (i64)sum.exp >= 61) {
        return fb64_pack(0ULL, 0ULL, fb64_abs_i64(halfw.mid_m) + (u64)halfw.rad_m + 1ULL, (i64)halfw.exp);
    }
    u64 d_s = (u64)(e_max - (i64)sum.exp);
    u64 d_h = (u64)(e_max - (i64)halfw.exp);
    u64 sm = fb64_abs_i64(sum.mid_m);
    u64 sr = (u64)sum.rad_m;
    if (d_s > 0ULL) {
        u64 mask = (1ULL << d_s) - 1ULL;
        u64 rem = sm & mask;
        sm >>= d_s;
        sr = ((sr + rem + mask) >> d_s);
    }
    u64 hr = fb64_abs_i64(halfw.mid_m) + (u64)halfw.rad_m;
    if (d_h >= 61ULL) { hr = (hr != 0ULL) ? 1ULL : 0ULL; }
    else if (d_h > 0ULL) {
        u64 mask = (1ULL << d_h) - 1ULL;
        hr = (hr >> d_h) + ((hr & mask) != 0ULL ? 1ULL : 0ULL);
    }
    return fb64_pack((sum.mid_m < 0) ? 1ULL : 0ULL, sm, sr + hr, e_max);
}

/* Centered-form implicit evaluation: returns 1 iff 0 NOT in F(box)! */
static inline u64 brep_fb64_implicit_disjoint(const BrepIvSurfProxy *surf, const BrepIvBox3 *box) {
    if (surf->kind == BREP_PROXY_NONE) return 0ULL;
    BrepFb64 bx = fb64_sub(fb64_from_key_interval(box->xmin_k, box->xmax_k), surf->center[0]);
    BrepFb64 by = fb64_sub(fb64_from_key_interval(box->ymin_k, box->ymax_k), surf->center[1]);
    BrepFb64 bz = fb64_sub(fb64_from_key_interval(box->zmin_k, box->zmax_k), surf->center[2]);
    if (surf->kind == BREP_PROXY_PLANE) {
        BrepFb64 v = fb64_add(fb64_mul(surf->coeff[0], bx),
                     fb64_add(fb64_mul(surf->coeff[1], by),
                     fb64_add(fb64_mul(surf->coeff[2], bz), surf->coeff[3])));
        return (fb64_sgn(v) != 0) ? 1ULL : 0ULL;
    }
    if (surf->kind == BREP_PROXY_QUADRIC) {
        /* A*x^2 + B*y^2 + C*z^2 + D*x*y + E*x*z + F*y*z + G*x + H*y + I*z + J */
        BrepFb64 v = fb64_mul(surf->coeff[0], fb64_sqr(bx));
        v = fb64_add(v, fb64_mul(surf->coeff[1], fb64_sqr(by)));
        v = fb64_add(v, fb64_mul(surf->coeff[2], fb64_sqr(bz)));
        if (surf->coeff[3].mid_m != 0 || surf->coeff[3].rad_m != 0u)
            v = fb64_add(v, fb64_mul(surf->coeff[3], fb64_mul(bx, by)));
        if (surf->coeff[4].mid_m != 0 || surf->coeff[4].rad_m != 0u)
            v = fb64_add(v, fb64_mul(surf->coeff[4], fb64_mul(bx, bz)));
        if (surf->coeff[5].mid_m != 0 || surf->coeff[5].rad_m != 0u)
            v = fb64_add(v, fb64_mul(surf->coeff[5], fb64_mul(by, bz)));
        if (surf->coeff[6].mid_m != 0 || surf->coeff[6].rad_m != 0u)
            v = fb64_add(v, fb64_mul(surf->coeff[6], bx));
        if (surf->coeff[7].mid_m != 0 || surf->coeff[7].rad_m != 0u)
            v = fb64_add(v, fb64_mul(surf->coeff[7], by));
        if (surf->coeff[8].mid_m != 0 || surf->coeff[8].rad_m != 0u)
            v = fb64_add(v, fb64_mul(surf->coeff[8], bz));
        v = fb64_add(v, surf->coeff[9]);
        return (fb64_sgn(v) != 0) ? 1ULL : 0ULL;
    }
    return 0ULL;
}

/* Exact i64/i128 orient2d for inline 61-bit integer differences (certifies exact 0!) */
static inline i32 brep_orient2d_i128(i64 ax, i64 ay, i64 bx, i64 by, i64 cx, i64 cy) {
    /* Caller ensures |dx|, |dy| < 2^61 */
    i64 dx1 = bx - ax, dy1 = by - ay;
    i64 dx2 = cx - ax, dy2 = cy - ay;
    u64 n1 = ((dx1 < 0) ^ (dy2 < 0)) ? 1ULL : 0ULL;
    u64 n2 = ((dy1 < 0) ^ (dx2 < 0)) ? 1ULL : 0ULL;
    u128_pair p1 = c0_umul128(fb64_abs_i64(dx1), fb64_abs_i64(dy2));
    u128_pair p2 = c0_umul128(fb64_abs_i64(dy1), fb64_abs_i64(dx2));
    u64 z1 = (p1.hi == 0ULL && p1.lo == 0ULL) ? 1ULL : 0ULL;
    u64 z2 = (p2.hi == 0ULL && p2.lo == 0ULL) ? 1ULL : 0ULL;
    if (z1 && z2) return 0;
    if (z1) return n2 ? 1 : -1;
    if (z2) return n1 ? -1 : 1;
    if (n1 != n2) return n1 ? -1 : 1;
    /* Same sign: compare magnitudes p1 vs p2 */
    i32 mag_cmp = 0;
    if (p1.hi != p2.hi) mag_cmp = (p1.hi > p2.hi) ? 1 : -1;
    else if (p1.lo != p2.lo) mag_cmp = (p1.lo > p2.lo) ? 1 : -1;
    return n1 ? -mag_cmp : mag_cmp;
}

#endif
