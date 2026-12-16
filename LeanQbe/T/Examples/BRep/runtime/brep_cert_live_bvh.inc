/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Silicon `hBvhModels` Discharge (`brep_cert_live_bvh.inc`):
 *   - Exact finite IEEE-754 order-key, dyadic, `BrepFb64`, & `Q(theta)` `nfe_cmp`
 *     surface-patch AABB enclosure across ALL 6 `BrepSurfKind`s (Plane, Cylinder,
 *     Cone, Sphere, Torus, Hyperboloid) + Rational Bezier (`NativeBRepBezierCert`).
 *   - [P0-1] Exact `[0, 1]^2` UV domain check for every non-planar surface patch
 *     (both `is_nf` and `[lo, hi]` isolating brackets + `ALG` midpoints).
 *   - [P0-2] Explicit fail-closed NULL guards on all shell/face/loop/segment pointers.
 *   - [P2-3] Exact `nfe_cmp` verification for `nf->deg > 1` (no unverified 8-ULP trust).
 *   - [P2-5] `UINT32_MAX` overflow & `NULL` allocation guards; zero unused locals.
 *   - [P2-6] Explicit post-loop `br_cmp` inner-rounding soundness verification.
 */
#ifndef BREP_CERT_LIVE_BVH_INC
#define BREP_CERT_LIVE_BVH_INC

static inline bool lb_key_is_finite(u64 k) {
    if (k == 0x7FFFFFFFFFFFFFFFULL) return false;
    u64 bits = brep_key_to_f64_bits(k);
    return ((bits >> 52) & 0x7FFULL) < 0x7FFULL;
}

static inline bool lb_ivbox3_wf(const BrepIvBox3 *b) {
    return b &&
           lb_key_is_finite(b->xmin_k) && lb_key_is_finite(b->xmax_k) &&
           lb_key_is_finite(b->ymin_k) && lb_key_is_finite(b->ymax_k) &&
           lb_key_is_finite(b->zmin_k) && lb_key_is_finite(b->zmax_k) &&
           b->xmin_k <= b->xmax_k && b->ymin_k <= b->ymax_k && b->zmin_k <= b->zmax_k;
}

static inline bool lb_ivbox3_encloses_box(const BrepIvBox3 *outer, const BrepIvBox3 *inner) {
    return outer->xmin_k <= inner->xmin_k && inner->xmax_k <= outer->xmax_k &&
           outer->ymin_k <= inner->ymin_k && inner->ymax_k <= outer->ymax_k &&
           outer->zmin_k <= inner->zmin_k && inner->zmax_k <= outer->zmax_k;
}

/* Exact dyadic comparison: returns true iff (m1 * 2^e1) <= (m2 * 2^e2). Zero rounding! */
static bool lb_dyadic_le(i64 m1, i32 e1, i64 m2, i32 e2) {
    if (m1 == 0) return m2 >= 0;
    if (m2 == 0) return m1 <= 0;
    if (m1 < 0 && m2 > 0) return true;
    if (m1 > 0 && m2 < 0) return false;
    bool neg = (m1 < 0);
    u64 a1 = neg ? (0ULL - (u64)m1) : (u64)m1;
    u64 a2 = neg ? (0ULL - (u64)m2) : (u64)m2;
    int t1 = __builtin_ctzll(a1); a1 >>= t1; i64 ex1 = (i64)e1 + (i64)t1;
    int t2 = __builtin_ctzll(a2); a2 >>= t2; i64 ex2 = (i64)e2 + (i64)t2;
    i64 msb1 = (i64)(63 - __builtin_clzll(a1)) + ex1;
    i64 msb2 = (i64)(63 - __builtin_clzll(a2)) + ex2;
    int cmp = 0;
    if (msb1 != msb2) {
        cmp = (msb1 < msb2) ? -1 : 1;
    } else {
        u64 n1 = a1 << __builtin_clzll(a1);
        u64 n2 = a2 << __builtin_clzll(a2);
        cmp = (n1 < n2) ? -1 : ((n1 > n2) ? 1 : 0);
    }
    return neg ? (cmp >= 0) : (cmp <= 0);
}

static void lb_key_to_dyadic(u64 k, i64 *m_out, i32 *e_out) {
    u64 bits = brep_key_to_f64_bits(k);
    u64 neg = bits >> 63, bexp = (bits >> 52) & 0x7FFULL, frac = bits & 0xFFFFFFFFFFFFFULL;
    if (bexp == 0ULL) {
        if (frac == 0ULL) { *m_out = 0; *e_out = 0; return; }
        *m_out = neg ? -(i64)frac : (i64)frac; *e_out = -1074;
        return;
    }
    u64 mag = (1ULL << 52) | frac;
    *m_out = neg ? -(i64)mag : (i64)mag;
    *e_out = (i32)((i64)bexp - 1075LL);
}

static bool lb_br_to_key_bounds(const BrepBigRat *r, u64 *lo_k, u64 *hi_k) {
    double d = br_to_double(r);
    if (!isfinite(d)) return false;
    BrepBigRat dr; br_init(&dr);
    br_set_double_exact(&dr, d);
    i32 c = br_cmp(r, &dr);
    double lo = d, hi = d;
    if (c < 0) {
        int g = 0;
        while (c < 0 && isfinite(lo) && g++ < 16) {
            lo = nextafter(lo, -INFINITY);
            br_set_double_exact(&dr, lo);
            c = br_cmp(r, &dr);
        }
        if (c < 0 || !isfinite(lo)) { br_clear(&dr); return false; }
    } else if (c > 0) {
        int g = 0;
        while (c > 0 && isfinite(hi) && g++ < 16) {
            hi = nextafter(hi, INFINITY);
            br_set_double_exact(&dr, hi);
            c = br_cmp(r, &dr);
        }
        if (c > 0 || !isfinite(hi)) { br_clear(&dr); return false; }
    }
    br_clear(&dr);
    *lo_k = brep_f64_bits_to_key(f64_to_u64_bits(lo));
    *hi_k = brep_f64_bits_to_key(f64_to_u64_bits(hi));
    return lb_key_is_finite(*lo_k) && lb_key_is_finite(*hi_k);
}

/* [P2-3] Exact verification that BrepNfElem val lies inside [lo_k, hi_k]:
 *   - For deg == 1 (pure Q): sound br_cmp-proved key bounds -> live x86-64 BrepFb64 fast-path
 *     + exact br_cmp fallback on boundary straddle.
 *   - For deg > 1 (Q(theta)): direct exact algebraic nfe_cmp (zero unverified 8-ULP double trust!). */
static bool lb_nfe_in_key_range(BrepCertReport *rep, const BrepNumField *nf,
                                const BrepNfElem *val, u64 lo_k, u64 hi_k) {
    if (!lb_key_is_finite(lo_k) || !lb_key_is_finite(hi_k) || lo_k > hi_k) return false;
    if (nf->deg == 1u && val->deg == 1u) {
        u64 lk = 0ULL, hk = 0ULL;
        if (lb_br_to_key_bounds(&val->c[0], &lk, &hk)) {
            BrepFb64 fb;
#ifdef BREP_LINK_VERIFIED_X64
            BrepFb64 scr[4];
            leanqbe_brep_fb64_from_key_interval(&fb, lk, hk, scr);
            live_stat_inc(&g_live_bvh_fb64_x64_calls,
                          rep ? &rep->live_bridge.bvh_fb64_x64_calls : NULL);
            if (rep) rep->verified_x64_calls++;
#else
            (void)rep;
            fb = fb64_from_key_interval(lk, hk);
#endif
            if (fb.rad_m != FB64_INDET) {
                i64 blo_m = 0, bhi_m = 0; i32 blo_e = 0, bhi_e = 0;
                lb_key_to_dyadic(lo_k, &blo_m, &blo_e);
                lb_key_to_dyadic(hi_k, &bhi_m, &bhi_e);
                i64 v_lo = fb.mid_m - (i64)fb.rad_m;
                i64 v_hi = fb.mid_m + (i64)fb.rad_m;
                if (lb_dyadic_le(blo_m, blo_e, v_lo, fb.exp) &&
                    lb_dyadic_le(v_hi, fb.exp, bhi_m, bhi_e)) return true;
                if (!lb_dyadic_le(blo_m, blo_e, v_hi, fb.exp) ||
                    !lb_dyadic_le(v_lo, fb.exp, bhi_m, bhi_e)) return false;
            }
        }
    } else {
        (void)rep;
    }
    BrepBigRat rlo, rhi; br_init(&rlo); br_init(&rhi);
    br_set_double_exact(&rlo, key_to_f64(lo_k));
    br_set_double_exact(&rhi, key_to_f64(hi_k));
    BrepNfElem nlo, nhi; nfe_init(&nlo, nf->deg); nfe_init(&nhi, nf->deg);
    nfe_set_rat(&nlo, nf->deg, &rlo);
    nfe_set_rat(&nhi, nf->deg, &rhi);
    bool ok = (nfe_cmp(nf, &nlo, val) <= 0) && (nfe_cmp(nf, val, &nhi) <= 0);
    nfe_clear(&nlo); nfe_clear(&nhi);
    br_clear(&rlo); br_clear(&rhi);
    return ok;
}

static bool lb_vec3_nfe_in_box(BrepCertReport *rep, const BrepNumField *nf,
                               const BrepVec3Nf *pt, const BrepIvBox3 *box) {
    return lb_nfe_in_key_range(rep, nf, &pt->x, box->xmin_k, box->xmax_k) &&
           lb_nfe_in_key_range(rep, nf, &pt->y, box->ymin_k, box->ymax_k) &&
           lb_nfe_in_key_range(rep, nf, &pt->z, box->zmin_k, box->zmax_k);
}

/* [P0-1] Exact check that a BrepRealAlg coordinate lies inside [0, 1] (for curved surface domains!). */
static bool lb_ra_in_unit_interval(const BrepNumField *nf, const BrepRealAlg *ra,
                                   const BrepBigRat *r0, const BrepBigRat *r1,
                                   const BrepNfElem *n0, const BrepNfElem *n1) {
    if (ra->is_nf) {
        return (nfe_cmp(nf, n0, &ra->val) <= 0) && (nfe_cmp(nf, &ra->val, n1) <= 0);
    }
    return (br_cmp(r0, &ra->lo) <= 0) && (br_cmp(&ra->lo, &ra->hi) <= 0) &&
           (br_cmp(&ra->hi, r1) <= 0);
}

/* [P0-1 + R182-P1-1] Verify EVERY loop vertex AND EVERY continuous BREP_UV_SEG_ALG arc on a curved
 * surface lies strictly inside [0, 1]^2 (exact algebraic resultant + Sturm + IVT, 0 double!). */
static bool lb_check_curved_face_uv_domain(const BrepNumField *nf, const BrepFace *f,
                                           u32 face_idx, char *reason, size_t rsz) {
    if (f->n_loops == 0u || !f->loops) {
        snprintf(reason, rsz, "LiveBVH: curved face %u has empty/NULL loops", face_idx);
        return false;
    }
    u32 d = nf->deg;
    BrepBigRat r0, r1; br_init(&r0); br_init(&r1);
    br_set_i64(&r0, 0, 1); br_set_i64(&r1, 1, 1);
    BrepNfElem n0, n1, nm1; nfe_init(&n0, d); nfe_init(&n1, d); nfe_init(&nm1, d);
    nfe_set_i64(&n0, d, 0, 1); nfe_set_i64(&n1, d, 1, 1); nfe_set_i64(&nm1, d, -1, 1);
    bool ok = true;
    for (u32 l = 0; l < f->n_loops && ok; l++) {
        const BrepUvLoop *lp = &f->loops[l];
        if (lp->n_segs == 0u || !lp->segs) {
            snprintf(reason, rsz, "LiveBVH: curved face %u loop %u empty/NULL segs", face_idx, l);
            ok = false;
            break;
        }
        for (u32 i = 0; i < lp->n_segs && ok; i++) {
            const BrepUvSeg *e = &lp->segs[i];
            if (!lb_ra_in_unit_interval(nf, &e->u0, &r0, &r1, &n0, &n1) ||
                !lb_ra_in_unit_interval(nf, &e->v0, &r0, &r1, &n0, &n1) ||
                !lb_ra_in_unit_interval(nf, &e->u1, &r0, &r1, &n0, &n1) ||
                !lb_ra_in_unit_interval(nf, &e->v1, &r0, &r1, &n0, &n1)) {
                snprintf(reason, rsz,
                         "LiveBVH: curved face %u loop %u seg %u UV vertex outside [0,1]^2",
                         face_idx, l, i);
                ok = false;
                break;
            }
            if (e->kind == BREP_UV_SEG_ALG) {
                /* Certify ALL 4 unit-square inequalities over the ENTIRE algebraic arc:
                 *   -u <= 0,  u - 1 <= 0,  -v <= 0,  v - 1 <= 0 */
                if (!lb_alg_seg_certify_linear_ineq(nf, e, &nm1, &n0, &n0) ||
                    !lb_alg_seg_certify_linear_ineq(nf, e, &n1,  &n0, &nm1) ||
                    !lb_alg_seg_certify_linear_ineq(nf, e, &n0,  &nm1, &n0) ||
                    !lb_alg_seg_certify_linear_ineq(nf, e, &n0,  &n1,  &nm1)) {
                    snprintf(reason, rsz,
                             "LiveBVH: curved face %u loop %u seg %u ALG arc escapes [0,1]^2",
                             face_idx, l, i);
                    ok = false;
                    break;
                }
            }
        }
    }
    nfe_clear(&n0); nfe_clear(&n1); nfe_clear(&nm1); br_clear(&r0); br_clear(&r1);
    return ok;
}

/* [R182-P1-1] Exact algebraic certification that a planar face's BREP_UV_SEG_ALG trim stays
 * inside ALL 6 AABB half-spaces of f->bbox over its ENTIRE continuous real parameter range! */
static bool lb_check_planar_alg_seg_in_bbox(const BrepNumField *nf, const BrepSurf *s,
                                            const BrepUvSeg *e, const BrepIvBox3 *bbox) {
    u32 d = nf->deg;
    const BrepNfElem *o[3]  = { &s->origin.x, &s->origin.y, &s->origin.z };
    const BrepNfElem *e1[3] = { &s->e1.x,     &s->e1.y,     &s->e1.z };
    const BrepNfElem *e2[3] = { &s->e2.x,     &s->e2.y,     &s->e2.z };
    u64 lo_ks[3] = { bbox->xmin_k, bbox->ymin_k, bbox->zmin_k };
    u64 hi_ks[3] = { bbox->xmax_k, bbox->ymax_k, bbox->zmax_k };

    BrepBigRat rlo, rhi; br_init(&rlo); br_init(&rhi);
    BrepNfElem nlo, nhi, A, B, C;
    nfe_init(&nlo, d); nfe_init(&nhi, d);
    nfe_init(&A, d); nfe_init(&B, d); nfe_init(&C, d);
    bool ok = true;

    for (int ax = 0; ax < 3 && ok; ax++) {
        br_set_double_exact(&rlo, key_to_f64(lo_ks[ax]));
        br_set_double_exact(&rhi, key_to_f64(hi_ks[ax]));
        nfe_set_rat(&nlo, d, &rlo);
        nfe_set_rat(&nhi, d, &rhi);

        /* Upper bound: e1[ax]*u + e2[ax]*v + (o[ax] - hi) <= 0 */
        nfe_copy(&A, e1[ax]);
        nfe_copy(&B, e2[ax]);
        nfe_sub(&C, nf, o[ax], &nhi);
        if (!lb_alg_seg_certify_linear_ineq(nf, e, &A, &B, &C)) { ok = false; break; }

        /* Lower bound: (-e1[ax])*u + (-e2[ax])*v + (lo - o[ax]) <= 0 */
        nfe_neg(&A, e1[ax]);
        nfe_neg(&B, e2[ax]);
        nfe_sub(&C, nf, &nlo, o[ax]);
        if (!lb_alg_seg_certify_linear_ineq(nf, e, &A, &B, &C)) { ok = false; break; }
    }

    nfe_clear(&nlo); nfe_clear(&nhi); nfe_clear(&A); nfe_clear(&B); nfe_clear(&C);
    br_clear(&rlo); br_clear(&rhi);
    return ok;
}

/* Attempt exact cleared-denominator conversion of rational control net + inner-rounded BrepIvBox3
 * into NativeBRepBezierCert bounds (scale_den <= 2^20, w <= 2^20, |wx|,|wy|,|wz| <= 2^30).
 * [P2-6] Verifies post-loop inner-rounding invariants `il >= (rlo-ro)*S` and `ih <= (rhi-ro)*S`! */
static int lb_try_bezier_ctrl_net_box_exact(BrepCertReport *rep, const BrepNumField *nf,
                                            const BrepVec3Nf *pts, const BrepBigRat *weights,
                                            u32 n_pts, const BrepIvBox3 *box) {
    if (nf->deg != 1u || n_pts == 0u || n_pts > 32u) return 0;
    double bx0 = key_to_f64(box->xmin_k), bx1 = key_to_f64(box->xmax_k);
    double by0 = key_to_f64(box->ymin_k), by1 = key_to_f64(box->ymax_k);
    double bz0 = key_to_f64(box->zmin_k), bz1 = key_to_f64(box->zmax_k);
    if (!isfinite(bx0) || !isfinite(bx1) || !isfinite(by0) || !isfinite(by1) ||
        !isfinite(bz0) || !isfinite(bz1)) return -1;

    double o_dbl[3] = { floor(bx0), floor(by0), floor(bz0) };
    if (fabs(o_dbl[0]) > 1e14 || fabs(o_dbl[1]) > 1e14 || fabs(o_dbl[2]) > 1e14) return 0;
    i64 o_int[3] = { (i64)o_dbl[0], (i64)o_dbl[1], (i64)o_dbl[2] };

    u64 lcm = 1ULL;
    for (u32 i = 0; i < n_pts; i++) {
        const BrepBigRat *cs[3] = { &pts[i].x.c[0], &pts[i].y.c[0], &pts[i].z.c[0] };
        for (int a = 0; a < 3; a++) {
            u64 dk = 0ULL;
            if (!bi_fits_u64(&cs[a]->den, &dk) || dk == 0ULL) return 0;
            u64 g = u64_gcd(lcm, dk);
            __uint128_t nl = (__uint128_t)(lcm / g) * (__uint128_t)dk;
            if (nl > 1048576ULL) return 0;
            lcm = (u64)nl;
        }
        if (weights) {
            if (weights[i].num.sign <= 0 || weights[i].den.sign <= 0) return -1;
            u64 wn = 0ULL, wd = 0ULL;
            if (!bi_fits_u64(&weights[i].num, &wn) || !bi_fits_u64(&weights[i].den, &wd) || wd == 0ULL)
                return 0;
            u64 g = u64_gcd(lcm, wd);
            __uint128_t nl = (__uint128_t)(lcm / g) * (__uint128_t)wd;
            if (nl > 1048576ULL) return 0;
            lcm = (u64)nl;
        }
    }

    BrepX64RatCtrlPt xpts[32];
    for (u32 i = 0; i < n_pts; i++) {
        i64 wi = 1LL;
        if (weights) {
            u64 wn = 0ULL, wd = 0ULL;
            bi_fits_u64(&weights[i].num, &wn);
            bi_fits_u64(&weights[i].den, &wd);
            __uint128_t wscaled = (__uint128_t)wn * (__uint128_t)(lcm / wd);
            if (wscaled == 0 || wscaled > 1048576ULL) return 0;
            wi = (i64)wscaled;
        }
        u64 dpt = 1ULL;
        const BrepBigRat *cs[3] = { &pts[i].x.c[0], &pts[i].y.c[0], &pts[i].z.c[0] };
        for (int a = 0; a < 3; a++) {
            u64 dk = 0ULL;
            bi_fits_u64(&cs[a]->den, &dk);
            u64 g = u64_gcd(dpt, dk);
            __uint128_t nl = (__uint128_t)(dpt / g) * (__uint128_t)dk;
            if (nl > 1048576ULL) return 0;
            dpt = (u64)nl;
        }
        __uint128_t w_tot = (__uint128_t)wi * (__uint128_t)dpt;
        if (w_tot > 1048576ULL) { wi = 1LL; w_tot = (__uint128_t)dpt; }
        i64 coords[3];
        for (int a = 0; a < 3; a++) {
            u64 nk = 0ULL, dk = 0ULL;
            if (!bi_fits_u64(&cs[a]->num, &nk) || !bi_fits_u64(&cs[a]->den, &dk)) return 0;
            __int128 sn = (cs[a]->num.sign < 0) ? -(__int128)nk : (__int128)nk;
            __int128 diff = sn - (__int128)o_int[a] * (__int128)dk;
            __int128 val = diff * (__int128)(dpt / dk) * (__int128)wi;
            if (val < -1073741824LL || val > 1073741824LL) return 0;
            coords[a] = (i64)val;
        }
        xpts[i] = (BrepX64RatCtrlPt){ coords[0], coords[1], coords[2], (i64)w_tot };
    }

    i64 S = (i64)lcm;
    double b_lo[3] = { bx0, by0, bz0 }, b_hi[3] = { bx1, by1, bz1 };
    i64 ib_lo[3], ib_hi[3];
    for (int a = 0; a < 3; a++) {
        BrepBigRat rlo, rhi, ro, rS, t;
        br_init(&rlo); br_init(&rhi); br_init(&ro); br_init(&rS); br_init(&t);
        br_set_double_exact(&rlo, b_lo[a]);
        br_set_double_exact(&rhi, b_hi[a]);
        br_set_i64(&ro, o_int[a], 1);
        br_set_i64(&rS, S, 1);

        br_sub(&t, &rlo, &ro); br_mul(&t, &t, &rS);
        double dl = ceil(br_to_double(&t));
        if (!isfinite(dl) || fabs(dl) > 1073741824.0) {
            br_clear(&rlo); br_clear(&rhi); br_clear(&ro); br_clear(&rS); br_clear(&t);
            return 0;
        }
        i64 il = (i64)dl;
        BrepBigRat r_il; br_init(&r_il); br_set_i64(&r_il, il, 1);
        while (br_cmp(&r_il, &t) < 0 && il < 1073741824LL) { il++; br_set_i64(&r_il, il, 1); }
        while (il > -1073741824LL) {
            BrepBigRat r_prev; br_init(&r_prev); br_set_i64(&r_prev, il - 1LL, 1);
            bool can_dec = (br_cmp(&r_prev, &t) >= 0);
            br_clear(&r_prev);
            if (!can_dec) break;
            il--;
        }
        br_set_i64(&r_il, il, 1);
        /* [P2-6] Explicit post-loop inner-rounding verification: il >= (rlo - ro) * S! */
        bool il_ok = (br_cmp(&r_il, &t) >= 0);
        br_clear(&r_il);

        br_sub(&t, &rhi, &ro); br_mul(&t, &t, &rS);
        double dh = floor(br_to_double(&t));
        if (!il_ok || !isfinite(dh) || fabs(dh) > 1073741824.0) {
            br_clear(&rlo); br_clear(&rhi); br_clear(&ro); br_clear(&rS); br_clear(&t);
            return 0;
        }
        i64 ih = (i64)dh;
        BrepBigRat r_ih; br_init(&r_ih); br_set_i64(&r_ih, ih, 1);
        while (br_cmp(&r_ih, &t) > 0 && ih > -1073741824LL) { ih--; br_set_i64(&r_ih, ih, 1); }
        while (ih < 1073741824LL) {
            BrepBigRat r_next; br_init(&r_next); br_set_i64(&r_next, ih + 1LL, 1);
            bool can_inc = (br_cmp(&r_next, &t) <= 0);
            br_clear(&r_next);
            if (!can_inc) break;
            ih++;
        }
        br_set_i64(&r_ih, ih, 1);
        /* [P2-6] Explicit post-loop inner-rounding verification: ih <= (rhi - ro) * S! */
        bool ih_ok = (br_cmp(&r_ih, &t) <= 0);
        br_clear(&r_ih);
        br_clear(&rlo); br_clear(&rhi); br_clear(&ro); br_clear(&rS); br_clear(&t);

        if (!ih_ok || il < -1073741824LL || il > 1073741824LL ||
            ih < -1073741824LL || ih > 1073741824LL) return 0;
        ib_lo[a] = il; ib_hi[a] = ih;
    }

    BrepX64BezierBox3 bez_box = {
        ib_lo[0], ib_hi[0], ib_lo[1], ib_hi[1], ib_lo[2], ib_hi[2], S, 0LL
    };
    u64 brc = brep_live_bezier_check_ctrl_net_box_rep(rep, xpts, (u64)n_pts, &bez_box);
    return (brc == BREP_BEZIER_OK) ? 1 : -1;
}

static u32 lb_build_curved_ctrl_net(const BrepNumField *nf, const BrepSurf *s,
                                    BrepVec3Nf out_pts[9], BrepBigRat out_w[9]) {
    u32 d = nf->deg, n_pts = 0u;
    static const i64 cu[3] = { 1, 1, 0 }, su[3] = { 0, 1, 1 }, wu[3] = { 1, 1, 2 };
    BrepNfElem k_cu, k_su, k_rad, k_ax, t1, t2;
    BrepVec3Nf v1, v2, rvec;
    nfe_init(&k_cu, d); nfe_init(&k_su, d); nfe_init(&k_rad, d); nfe_init(&k_ax, d);
    nfe_init(&t1, d); nfe_init(&t2, d);
    v3_init(&v1, d); v3_init(&v2, d); v3_init(&rvec, d);

    if (s->kind == BREP_SURF_CYLINDER || s->kind == BREP_SURF_CONE ||
        s->kind == BREP_SURF_HYPERBOLOID) {
        const BrepNfElem *zv[2] = { &s->z0, &s->z1 };
        for (int i = 0; i < 3; i++) {
            nfe_set_i64(&k_cu, d, cu[i], 1); nfe_set_i64(&k_su, d, su[i], 1);
            for (int j = 0; j < 2; j++) {
                BrepVec3Nf *dst = &out_pts[n_pts];
                v3_init(dst, d); br_init(&out_w[n_pts]);
                br_set_i64(&out_w[n_pts], wu[i], 1);
                if (s->kind == BREP_SURF_CYLINDER) {
                    v3_scale(&v1, nf, &s->e1, &k_cu); v3_scale(&v2, nf, &s->e2, &k_su);
                    v3_add(&rvec, nf, &v1, &v2);
                    v3_scale(&v1, nf, &rvec, &s->r_major); v3_scale(&v2, nf, &s->axis, zv[j]);
                    v3_add(dst, nf, &s->origin, &v1); v3_add(dst, nf, dst, &v2);
                } else if (s->kind == BREP_SURF_CONE) {
                    nfe_mul(&k_rad, nf, &s->r_major, zv[j]);
                    v3_scale(&v1, nf, &s->e1, &k_cu); v3_scale(&v2, nf, &s->e2, &k_su);
                    v3_add(&rvec, nf, &v1, &v2);
                    v3_scale(&v1, nf, &rvec, &k_rad); v3_scale(&v2, nf, &s->axis, zv[j]);
                    v3_add(dst, nf, &s->origin, &v1); v3_add(dst, nf, dst, &v2);
                } else {
                    BrepNfElem sz, c1, c2;
                    nfe_init(&sz, d); nfe_init(&c1, d); nfe_init(&c2, d);
                    nfe_mul(&sz, nf, &s->r_minor, zv[j]);
                    nfe_mul(&t1, nf, &s->r_major, &k_cu); nfe_mul(&t2, nf, &sz, &k_su);
                    nfe_sub(&c1, nf, &t1, &t2);
                    nfe_mul(&t1, nf, &s->r_major, &k_su); nfe_mul(&t2, nf, &sz, &k_cu);
                    nfe_add(&c2, nf, &t1, &t2);
                    v3_scale(&v1, nf, &s->e1, &c1); v3_scale(&v2, nf, &s->e2, &c2);
                    v3_add(dst, nf, &s->origin, &v1); v3_add(dst, nf, dst, &v2);
                    v3_scale(&v1, nf, &s->axis, zv[j]); v3_add(dst, nf, dst, &v1);
                    nfe_clear(&sz); nfe_clear(&c1); nfe_clear(&c2);
                }
                n_pts++;
            }
        }
    } else if (s->kind == BREP_SURF_SPHERE || s->kind == BREP_SURF_TORUS) {
        static const i64 cv[3] = { 1, 1, 0 }, sv[3] = { 0, 1, 1 }, wv[3] = { 1, 1, 2 };
        for (int i = 0; i < 3; i++) {
            nfe_set_i64(&k_cu, d, cu[i], 1); nfe_set_i64(&k_su, d, su[i], 1);
            v3_scale(&v1, nf, &s->e1, &k_cu); v3_scale(&v2, nf, &s->e2, &k_su);
            v3_add(&rvec, nf, &v1, &v2);
            for (int j = 0; j < 3; j++) {
                BrepVec3Nf *dst = &out_pts[n_pts];
                v3_init(dst, d); br_init(&out_w[n_pts]);
                br_set_i64(&out_w[n_pts], wu[i] * wv[j], 1);
                if (s->kind == BREP_SURF_SPHERE) {
                    i64 rv = (s->hemi == 1) ? cv[j] : sv[j];
                    i64 av = (s->hemi == 1) ? sv[j] : -cv[j];
                    nfe_set_i64(&t1, d, rv, 1); nfe_mul(&k_rad, nf, &s->r_major, &t1);
                    nfe_set_i64(&t2, d, av, 1); nfe_mul(&k_ax, nf, &s->r_major, &t2);
                } else {
                    int qv = s->minor_quad & 3;
                    i64 rho = 0, zeta = 0;
                    if (qv == 0)      { rho =  cv[j]; zeta =  sv[j]; }
                    else if (qv == 1) { rho = -sv[j]; zeta =  cv[j]; }
                    else if (qv == 2) { rho = -cv[j]; zeta = -sv[j]; }
                    else              { rho =  sv[j]; zeta = -cv[j]; }
                    nfe_set_i64(&t1, d, rho, 1); nfe_mul(&t2, nf, &s->r_minor, &t1);
                    nfe_add(&k_rad, nf, &s->r_major, &t2);
                    nfe_set_i64(&t1, d, zeta, 1); nfe_mul(&k_ax, nf, &s->r_minor, &t1);
                }
                v3_scale(&v1, nf, &rvec, &k_rad); v3_scale(&v2, nf, &s->axis, &k_ax);
                v3_add(dst, nf, &s->origin, &v1); v3_add(dst, nf, dst, &v2);
                n_pts++;
            }
        }
    }
    nfe_clear(&k_cu); nfe_clear(&k_su); nfe_clear(&k_rad); nfe_clear(&k_ax);
    nfe_clear(&t1); nfe_clear(&t2);
    v3_clear(&v1); v3_clear(&v2); v3_clear(&rvec);
    return n_pts;
}

static bool brep_cert_verify_face_bvh_enclosure(BrepCertReport *rep, const BrepShell *sh,
                                                u32 face_idx, char *reason, size_t rsz) {
    live_stat_inc(&g_live_bvh_enclosure_checks,
                  rep ? &rep->live_bridge.bvh_enclosure_checks : NULL);
    /* [P0-2] Explicit NULL guards on shell, faces, surfs, loops, segs! */
    if (!sh || !sh->faces || !sh->surfs || face_idx >= sh->n_faces) {
        snprintf(reason, rsz, "LiveBVH: NULL shell/faces/surfs or OOB face %u", face_idx);
        return false;
    }
    const BrepFace *f = &sh->faces[face_idx];
    if (f->surf_id >= sh->n_surfs) {
        snprintf(reason, rsz, "LiveBVH: face %u bad surf_id %u", face_idx, f->surf_id);
        return false;
    }
    if (!lb_ivbox3_wf(&f->bbox)) {
        snprintf(reason, rsz, "LiveBVH: face %u has non-finite or inverted bbox", face_idx);
        return false;
    }
    const BrepSurf *s = &sh->surfs[f->surf_id];
    const BrepNumField *nf = &sh->nf;
    u32 d = nf->deg;

    if (s->kind == BREP_SURF_PLANE) {
        if (f->n_loops == 0u || !f->loops || f->loops[0].n_segs == 0u || !f->loops[0].segs) {
            snprintf(reason, rsz, "LiveBVH: planar face %u has empty/NULL loops", face_idx);
            return false;
        }
        bool all_rat_outer = (d == 1u && f->loops[0].n_segs <= 32u);
        BrepVec3Nf outer_pts[32];
        u32 n_outer = 0u;

        for (u32 l = 0; l < f->n_loops; l++) {
            const BrepUvLoop *lp = &f->loops[l];
            if (lp->n_segs == 0u || !lp->segs) {
                for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
                snprintf(reason, rsz, "LiveBVH: planar face %u loop %u empty/NULL segs", face_idx, l);
                return false;
            }
            for (u32 i = 0; i < lp->n_segs; i++) {
                const BrepUvSeg *e = &lp->segs[i];
                if (e->u0.is_nf && e->v0.is_nf) {
                    BrepVec3Nf pt, t1, t2;
                    v3_init(&pt, d); v3_init(&t1, d); v3_init(&t2, d);
                    v3_scale(&t1, nf, &s->e1, &e->u0.val);
                    v3_scale(&t2, nf, &s->e2, &e->v0.val);
                    v3_add(&pt, nf, &s->origin, &t1);
                    v3_add(&pt, nf, &pt, &t2);
                    bool ok = lb_vec3_nfe_in_box(rep, nf, &pt, &f->bbox);
                    if (ok && l == 0u && all_rat_outer && n_outer < 32u) {
                        v3_init(&outer_pts[n_outer], d);
                        v3_copy(&outer_pts[n_outer], &pt);
                        n_outer++;
                    }
                    v3_clear(&pt); v3_clear(&t1); v3_clear(&t2);
                    if (!ok) {
                        for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
                        snprintf(reason, rsz,
                                 "LiveBVH: planar face %u loop %u vert %u outside face bbox",
                                 face_idx, l, i);
                        return false;
                    }
                } else {
                    all_rat_outer = false;
                    int nu = e->u0.is_nf ? 1 : 2, nv = e->v0.is_nf ? 1 : 2;
                    BrepNfElem eu, ev; BrepVec3Nf pt, t1, t2;
                    nfe_init(&eu, d); nfe_init(&ev, d);
                    v3_init(&pt, d); v3_init(&t1, d); v3_init(&t2, d);
                    bool ok = true;
                    for (int iu = 0; iu < nu && ok; iu++) {
                        if (e->u0.is_nf) nfe_copy(&eu, &e->u0.val);
                        else nfe_set_rat(&eu, d, (iu == 0) ? &e->u0.lo : &e->u0.hi);
                        for (int iv = 0; iv < nv && ok; iv++) {
                            if (e->v0.is_nf) nfe_copy(&ev, &e->v0.val);
                            else nfe_set_rat(&ev, d, (iv == 0) ? &e->v0.lo : &e->v0.hi);
                            v3_scale(&t1, nf, &s->e1, &eu);
                            v3_scale(&t2, nf, &s->e2, &ev);
                            v3_add(&pt, nf, &s->origin, &t1);
                            v3_add(&pt, nf, &pt, &t2);
                            if (!lb_vec3_nfe_in_box(rep, nf, &pt, &f->bbox)) ok = false;
                        }
                    }
                    v3_clear(&pt); v3_clear(&t1); v3_clear(&t2);
                    nfe_clear(&eu); nfe_clear(&ev);
                    if (!ok) {
                        for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
                        snprintf(reason, rsz,
                                 "LiveBVH: planar face %u algebraic vert %u outside face bbox",
                                 face_idx, i);
                        return false;
                    }
                }
                if (e->kind == BREP_UV_SEG_ALG) {
                    all_rat_outer = false;
                    if (!lb_check_planar_alg_seg_in_bbox(nf, s, e, &f->bbox)) {
                        for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
                        snprintf(reason, rsz,
                                 "LiveBVH: planar face %u curved-trim ALG arc %u escapes face bbox",
                                 face_idx, i);
                        return false;
                    }
                }
            }
        }
        if (all_rat_outer && n_outer > 0u) {
            int bres = lb_try_bezier_ctrl_net_box_exact(rep, nf, outer_pts, NULL, n_outer, &f->bbox);
            for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
            if (bres < 0) {
                snprintf(reason, rsz,
                         "LiveBVH (NativeBRepBezierCert): planar face %u hull rejected by ctrl_net_box",
                         face_idx);
                return false;
            }
        } else {
            for (u32 k = 0; k < n_outer; k++) v3_clear(&outer_pts[k]);
        }
        return true;
    }

    /* [P0-1] Curved surfaces: FIRST certify every UV trim loop lies strictly inside [0, 1]^2
     * (the exact parametric domain on which the stereographic (1,1,2) enclosure theorems hold)! */
    if (!lb_check_curved_face_uv_domain(nf, f, face_idx, reason, rsz)) return false;

    BrepVec3Nf cpts[9];
    BrepBigRat cw[9];
    u32 n_cp = lb_build_curved_ctrl_net(nf, s, cpts, cw);
    if (n_cp == 0u) {
        snprintf(reason, rsz, "LiveBVH: face %u unsupported surface kind %d", face_idx, (int)s->kind);
        return false;
    }
    bool ok = true;
    for (u32 k = 0; k < n_cp && ok; k++) {
        if (!lb_vec3_nfe_in_box(rep, nf, &cpts[k], &f->bbox)) {
            snprintf(reason, rsz,
                     "LiveBVH: curved face %u (kind=%d) stereographic ctrl pt %u outside face bbox",
                     face_idx, (int)s->kind, k);
            ok = false;
        }
    }
    if (ok) {
        int bres = lb_try_bezier_ctrl_net_box_exact(rep, nf, cpts, cw, n_cp, &f->bbox);
        if (bres < 0) {
            snprintf(reason, rsz,
                     "LiveBVH (NativeBRepBezierCert): curved face %u (kind=%d) rejected by ctrl_net_box",
                     face_idx, (int)s->kind);
            ok = false;
        }
    }
    for (u32 k = 0; k < n_cp; k++) { v3_clear(&cpts[k]); br_clear(&cw[k]); }
    return ok;
}

static bool brep_cert_verify_shell_bvh_enclosure(BrepCertReport *rep, const BrepShell *sh,
                                                 const char *tag, char *reason, size_t rsz) {
    if (!sh) {
        snprintf(reason, rsz, "LiveBVH(%s): NULL shell", tag);
        return false;
    }
    if (sh->n_faces == 0u) return true;
    /* [P0-2] Explicit NULL guards on faces / surfs before indexing! */
    if (!sh->faces || !sh->surfs || sh->n_surfs == 0u) {
        snprintf(reason, rsz, "LiveBVH(%s): NULL faces/surfs on non-empty shell", tag);
        return false;
    }
    if (!lb_ivbox3_wf(&sh->bbox)) {
        snprintf(reason, rsz, "LiveBVH(%s): root shell bbox non-finite or inverted", tag);
        return false;
    }
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        if (!brep_cert_verify_face_bvh_enclosure(rep, sh, fi, reason, rsz)) return false;
        if (!lb_ivbox3_encloses_box(&sh->bbox, &sh->faces[fi].bbox)) {
            snprintf(reason, rsz, "LiveBVH(%s): root shell bbox does not enclose face %u bbox",
                     tag, fi);
            return false;
        }
    }
    /* [P2-5] Guard n_bvh_nodes == UINT32_MAX before n_bvh_nodes + 1u! */
    if (sh->n_bvh_nodes == 0u || sh->n_bvh_nodes == UINT32_MAX ||
        !sh->bvh_nodes || !sh->bvh_face_ids) {
        snprintf(reason, rsz, "LiveBVH(%s): missing or oversized BVH tree on non-empty shell", tag);
        return false;
    }
    if (!lb_ivbox3_encloses_box(&sh->bbox, &sh->bvh_nodes[0].bbox)) {
        snprintf(reason, rsz, "LiveBVH(%s): root shell bbox does not enclose BVH root node 0", tag);
        return false;
    }

    u8  *face_seen = (u8 *)xcalloc(sh->n_faces, 1);
    u8  *node_vis  = (u8 *)xcalloc(sh->n_bvh_nodes, 1);
    u32 *stack     = (u32 *)xcalloc(sh->n_bvh_nodes + 1u, sizeof(u32));
    if (!face_seen || !node_vis || !stack) {
        free(face_seen); free(node_vis); free(stack);
        snprintf(reason, rsz, "LiveBVH(%s): OOM allocating BVH traversal scratch", tag);
        return false;
    }
    u32 sp = 0u;
    stack[sp++] = 0u;
    bool bvh_ok = true;

    while (sp > 0u && bvh_ok) {
        u32 nid = stack[--sp];
        if (nid >= sh->n_bvh_nodes || node_vis[nid]) {
            snprintf(reason, rsz, "LiveBVH(%s): invalid or cyclic BVH node %u", tag, nid);
            bvh_ok = false;
            break;
        }
        node_vis[nid] = 1u;
        const BrepBvhNode *nd = &sh->bvh_nodes[nid];
        if (!lb_ivbox3_wf(&nd->bbox)) {
            snprintf(reason, rsz, "LiveBVH(%s): BVH node %u non-finite or inverted bbox", tag, nid);
            bvh_ok = false;
            break;
        }
        if ((nd->flags & BREP_BVH_LEAF) != 0u) {
            if (nd->right_or_cnt == 0u || nd->left_or_first > sh->n_faces ||
                nd->right_or_cnt > sh->n_faces - nd->left_or_first) {
                snprintf(reason, rsz, "LiveBVH(%s): BVH leaf %u invalid face slice", tag, nid);
                bvh_ok = false;
                break;
            }
            for (u32 k = 0; k < nd->right_or_cnt; k++) {
                u32 fid = sh->bvh_face_ids[nd->left_or_first + k];
                if (fid >= sh->n_faces) {
                    snprintf(reason, rsz, "LiveBVH(%s): BVH leaf %u OOB face_id %u", tag, nid, fid);
                    bvh_ok = false;
                    break;
                }
                if (!lb_ivbox3_encloses_box(&nd->bbox, &sh->faces[fid].bbox)) {
                    snprintf(reason, rsz,
                             "LiveBVH(%s): BVH leaf %u bbox does not enclose face %u bbox",
                             tag, nid, fid);
                    bvh_ok = false;
                    break;
                }
                face_seen[fid] = 1u;
            }
        } else {
            u32 lch = nd->left_or_first, rch = nd->right_or_cnt;
            if (lch >= sh->n_bvh_nodes || rch >= sh->n_bvh_nodes || lch == rch) {
                snprintf(reason, rsz, "LiveBVH(%s): BVH internal node %u bad children (%u,%u)",
                         tag, nid, lch, rch);
                bvh_ok = false;
                break;
            }
            if (!lb_ivbox3_encloses_box(&nd->bbox, &sh->bvh_nodes[lch].bbox) ||
                !lb_ivbox3_encloses_box(&nd->bbox, &sh->bvh_nodes[rch].bbox)) {
                snprintf(reason, rsz,
                         "LiveBVH(%s): BVH internal node %u bbox does not enclose children (%u,%u)",
                         tag, nid, lch, rch);
                bvh_ok = false;
                break;
            }
            stack[sp++] = rch;
            stack[sp++] = lch;
        }
    }
    for (u32 fi = 0; fi < sh->n_faces && bvh_ok; fi++) {
        if (!face_seen[fi]) {
            snprintf(reason, rsz, "LiveBVH(%s): face %u not covered by BVH tree", tag, fi);
            bvh_ok = false;
        }
    }
    free(face_seen); free(node_vis); free(stack);
    return bvh_ok;
}

/* [P2-5] Verify 14-DOP encloses every face bbox when PRUNE_DOP14 is claimed (0 unused locals!). */
static bool brep_cert_verify_shell_dop14_enclosure(const BrepShell *sh, const char *tag,
                                                   char *reason, size_t rsz) {
    if (!sh) return false;
    if (sh->n_faces == 0u) return true;
    if (!sh->faces) return false;
    for (int k = 0; k < 7; k++) {
        if (!lb_key_is_finite(sh->dop14.lo_k[k]) || !lb_key_is_finite(sh->dop14.hi_k[k]) ||
            sh->dop14.lo_k[k] > sh->dop14.hi_k[k]) {
            snprintf(reason, rsz, "LiveBVH(%s): non-finite or inverted dop14 axis %d", tag, k);
            return false;
        }
    }
    static const i32 dirs[7][3] = {
        {1,0,0}, {0,1,0}, {0,0,1}, {1,1,1}, {1,1,-1}, {1,-1,1}, {-1,1,1}
    };
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepIvBox3 *b = &sh->faces[fi].bbox;
        BrepBigRat xs[2], ys[2], zs[2], dlo, dhi;
        for (int i = 0; i < 2; i++) { br_init(&xs[i]); br_init(&ys[i]); br_init(&zs[i]); }
        br_init(&dlo); br_init(&dhi);
        br_set_double_exact(&xs[0], key_to_f64(b->xmin_k));
        br_set_double_exact(&xs[1], key_to_f64(b->xmax_k));
        br_set_double_exact(&ys[0], key_to_f64(b->ymin_k));
        br_set_double_exact(&ys[1], key_to_f64(b->ymax_k));
        br_set_double_exact(&zs[0], key_to_f64(b->zmin_k));
        br_set_double_exact(&zs[1], key_to_f64(b->zmax_k));
        bool ok = true;
        for (int k = 0; k < 7 && ok; k++) {
            br_set_double_exact(&dlo, key_to_f64(sh->dop14.lo_k[k]));
            br_set_double_exact(&dhi, key_to_f64(sh->dop14.hi_k[k]));
            int ix_min = (dirs[k][0] >= 0) ? 0 : 1, ix_max = 1 - ix_min;
            int iy_min = (dirs[k][1] >= 0) ? 0 : 1, iy_max = 1 - iy_min;
            int iz_min = (dirs[k][2] >= 0) ? 0 : 1, iz_max = 1 - iz_min;
            BrepBigRat cmin, cmax;
            br_init(&cmin); br_init(&cmax);
            br_set_i64(&cmin, 0, 1); br_set_i64(&cmax, 0, 1);
            if (dirs[k][0] != 0) {
                if (dirs[k][0] > 0) { br_add(&cmin, &cmin, &xs[ix_min]); br_add(&cmax, &cmax, &xs[ix_max]); }
                else                { br_sub(&cmin, &cmin, &xs[ix_min]); br_sub(&cmax, &cmax, &xs[ix_max]); }
            }
            if (dirs[k][1] != 0) {
                if (dirs[k][1] > 0) { br_add(&cmin, &cmin, &ys[iy_min]); br_add(&cmax, &cmax, &ys[iy_max]); }
                else                { br_sub(&cmin, &cmin, &ys[iy_min]); br_sub(&cmax, &cmax, &ys[iy_max]); }
            }
            if (dirs[k][2] != 0) {
                if (dirs[k][2] > 0) { br_add(&cmin, &cmin, &zs[iz_min]); br_add(&cmax, &cmax, &zs[iz_max]); }
                else                { br_sub(&cmin, &cmin, &zs[iz_min]); br_sub(&cmax, &cmax, &zs[iz_max]); }
            }
            if (br_cmp(&dlo, &cmin) > 0 || br_cmp(&cmax, &dhi) > 0) {
                snprintf(reason, rsz,
                         "LiveBVH(%s): dop14 axis %d does not enclose face %u bbox", tag, k, fi);
                ok = false;
            }
            br_clear(&cmin); br_clear(&cmax);
        }
        for (int i = 0; i < 2; i++) { br_clear(&xs[i]); br_clear(&ys[i]); br_clear(&zs[i]); }
        br_clear(&dlo); br_clear(&dhi);
        if (!ok) return false;
    }
    return true;
}

/* ============================================================================
 * Public Standalone Entrypoints (Shell UV+BVH & Freeform Bezier Patch BVH)
 * ============================================================================ */

u64 brep_live_verify_shell_uv_and_bvh(BrepCtx *ctx, const BrepShell *sh,
                                      char *reason, size_t rsz) {
    char local_buf[256];
    char *rb = reason ? reason : local_buf;
    size_t rlen = reason ? rsz : sizeof(local_buf);
    if (rlen > 0) rb[0] = '\0';
    if (!sh) {
        snprintf(rb, rlen, "LiveBridge: NULL shell");
        return BREP_ERR_CERT_FAIL;
    }
    if (!brep_cert_verify_shell_bvh_enclosure(NULL, sh, "sh", rb, rlen)) {
        return BREP_ERR_CERT_FAIL;
    }
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        u32 uv_ok = 0u, nc_ok = 0u;
        if (!brep_cert_verify_face_uv_dcel2d(ctx, NULL, sh, fi, &uv_ok, &nc_ok, rb, rlen)) {
            return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

u64 brep_live_verify_bezier_patch_bvh(const BrepNumField *nf,
                                      const BrepVec3Nf *ctrl_pts,
                                      const BrepBigRat *weights,
                                      u32 n_pts,
                                      const BrepIvBox3 *bvh_box,
                                      char *reason, size_t rsz) {
    char local_buf[256];
    char *rb = reason ? reason : local_buf;
    size_t rlen = reason ? rsz : sizeof(local_buf);
    if (rlen > 0) rb[0] = '\0';
    live_stat_inc(&g_live_bvh_enclosure_checks, NULL);

    if (!nf || !ctrl_pts || !weights || n_pts == 0u || !lb_ivbox3_wf(bvh_box)) {
        snprintf(rb, rlen, "LiveBezierBVH: invalid arguments or non-finite BVH box");
        return BREP_ERR_CERT_FAIL;
    }
    for (u32 i = 0; i < n_pts; i++) {
        if (weights[i].num.sign <= 0 || weights[i].den.sign <= 0) {
            snprintf(rb, rlen, "LiveBezierBVH: non-positive weight on ctrl pt %u", i);
            return BREP_ERR_CERT_FAIL;
        }
        if (!lb_vec3_nfe_in_box(NULL, nf, &ctrl_pts[i], bvh_box)) {
            snprintf(rb, rlen, "LiveBezierBVH: ctrl pt %u lies outside certified BVH box", i);
            return BREP_ERR_CERT_FAIL;
        }
    }
    if (n_pts <= 32u) {
        int bres = lb_try_bezier_ctrl_net_box_exact(NULL, nf, ctrl_pts, weights, n_pts, bvh_box);
        if (bres < 0) {
            snprintf(rb, rlen,
                     "LiveBezierBVH (NativeBRepBezierCert): ctrl net rejected by bezier_check_ctrl_net_box");
            return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

#endif /* BREP_CERT_LIVE_BVH_INC */
