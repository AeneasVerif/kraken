/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Wave 1 Core (Part 1/2): Exact Number-Field Vector / Frame Helpers,
 * Certified Raw Shell Finalization, Live x86-64 Shell Verification,
 * Exact 3D Convex Hull, Exact Convex Polyhedral Minkowski Sum, and
 * Exact Reflex-Edge BSP Convex Decomposition.
 */

/* ============================================================================
 * 1. Exact Allocation, Rational, Number-Field, & 3D Vector Helpers
 * ============================================================================ */

static void *mink_xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1u, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "brep_minkowski: OOM\n"); abort(); }
    return p;
}

static void *mink_xrealloc(void *ptr, size_t sz) {
    void *p = realloc(ptr, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "brep_minkowski: OOM\n"); abort(); }
    return p;
}

static void mink_br_neg(BrepBigRat *out, const BrepBigRat *a) {
    BrepBigRat z;
    br_init(&z);
    br_set_i64(&z, 0, 1);
    br_sub(out, &z, a);
    br_clear(&z);
}

static bool mink_nfe_to_rat(BrepBigRat *out, const BrepNfElem *e) {
    if (!e || e->deg < 1u) return false;
    for (u32 i = 1u; i < e->deg; i++) {
        if (!br_is_zero(&e->c[i])) return false;
    }
    br_copy(out, &e->c[0]);
    return true;
}

static bool mink_bigint_to_u64(const BrepBigInt *bi, u64 *out) {
    if (!bi || bi->sign < 0 || bi->len > 2u) return false;
    if (bi->sign == 0 || bi->len == 0u) { *out = 0ULL; return true; }
    const u32 *lp = (bi->cap > 0u && bi->limbs) ? bi->limbs : bi->inline_limbs;
    u64 v = (u64)lp[0];
    if (bi->len == 2u) v |= ((u64)lp[1] << 32);
    *out = v;
    return true;
}

/* Decompose positive rational q = N/D into sqrt(q) = k_out * sqrt(d_out) with d_out >= 1 squarefree. */
static bool mink_exact_sqrt_rat(const BrepBigRat *q, BrepBigRat *k_out, u64 *d_out) {
    if (!q || q->num.sign <= 0) return false;
    u64 num_u = 0, den_u = 0;
    if (!mink_bigint_to_u64(&q->num, &num_u) || !mink_bigint_to_u64(&q->den, &den_u)) return false;
    if (num_u == 0ULL || den_u == 0ULL) return false;
    u64 sn = 1ULL, sd = 1ULL;
    u64 dn = brep_squarefree_part(num_u, &sn);
    u64 dd = brep_squarefree_part(den_u, &sd);
    if (dn > (UINT64_MAX / dd) || sd > (UINT64_MAX / dd)) return false;
    u64 prod = dn * dd;
    u64 sp = 1ULL;
    u64 d_sf = brep_squarefree_part(prod, &sp);
    if (sn > ((u64)INT64_MAX / sp) || (sd * dd) > (u64)INT64_MAX) return false;
    br_set_i64(k_out, (i64)(sn * sp), (i64)(sd * dd));
    *d_out = d_sf;
    return true;
}

static void mink_v3_init(BrepVec3Nf *v, u32 deg) {
    nfe_init(&v->x, deg);
    nfe_init(&v->y, deg);
    nfe_init(&v->z, deg);
}

static void mink_v3_clear(BrepVec3Nf *v) {
    nfe_clear(&v->x);
    nfe_clear(&v->y);
    nfe_clear(&v->z);
}

static void mink_v3_copy(BrepVec3Nf *dst, const BrepVec3Nf *src) {
    nfe_copy(&dst->x, &src->x);
    nfe_copy(&dst->y, &src->y);
    nfe_copy(&dst->z, &src->z);
}

static void mink_v3_set_rat3(BrepVec3Nf *v, u32 deg, const BrepBigRat p[3]) {
    nfe_set_rat(&v->x, deg, &p[0]);
    nfe_set_rat(&v->y, deg, &p[1]);
    nfe_set_rat(&v->z, deg, &p[2]);
}

static void mink_v3_set_i64(BrepVec3Nf *v, u32 deg, i64 x, i64 y, i64 z) {
    nfe_set_i64(&v->x, deg, x, 1);
    nfe_set_i64(&v->y, deg, y, 1);
    nfe_set_i64(&v->z, deg, z, 1);
}

static void mink_v3_add(BrepVec3Nf *out, const BrepNumField *nf,
                        const BrepVec3Nf *a, const BrepVec3Nf *b) {
    nfe_add(&out->x, nf, &a->x, &b->x);
    nfe_add(&out->y, nf, &a->y, &b->y);
    nfe_add(&out->z, nf, &a->z, &b->z);
}

static void mink_v3_sub(BrepVec3Nf *out, const BrepNumField *nf,
                        const BrepVec3Nf *a, const BrepVec3Nf *b) {
    nfe_sub(&out->x, nf, &a->x, &b->x);
    nfe_sub(&out->y, nf, &a->y, &b->y);
    nfe_sub(&out->z, nf, &a->z, &b->z);
}

static void mink_v3_neg(BrepVec3Nf *out, const BrepVec3Nf *a) {
    nfe_neg(&out->x, &a->x);
    nfe_neg(&out->y, &a->y);
    nfe_neg(&out->z, &a->z);
}

static void mink_v3_scale(BrepVec3Nf *out, const BrepNumField *nf,
                          const BrepVec3Nf *a, const BrepNfElem *s) {
    nfe_mul(&out->x, nf, &a->x, s);
    nfe_mul(&out->y, nf, &a->y, s);
    nfe_mul(&out->z, nf, &a->z, s);
}

static void mink_v3_dot(BrepNfElem *out, const BrepNumField *nf,
                        const BrepVec3Nf *a, const BrepVec3Nf *b) {
    u32 d = nf->deg;
    BrepNfElem t1, t2, t3, s1;
    nfe_init(&t1, d); nfe_init(&t2, d); nfe_init(&t3, d); nfe_init(&s1, d);
    nfe_mul(&t1, nf, &a->x, &b->x);
    nfe_mul(&t2, nf, &a->y, &b->y);
    nfe_mul(&t3, nf, &a->z, &b->z);
    nfe_add(&s1, nf, &t1, &t2);
    nfe_add(out, nf, &s1, &t3);
    nfe_clear(&t1); nfe_clear(&t2); nfe_clear(&t3); nfe_clear(&s1);
}

static void mink_v3_cross(BrepVec3Nf *out, const BrepNumField *nf,
                          const BrepVec3Nf *a, const BrepVec3Nf *b) {
    u32 d = nf->deg;
    BrepNfElem p1, p2, rx, ry, rz;
    nfe_init(&p1, d); nfe_init(&p2, d);
    nfe_init(&rx, d); nfe_init(&ry, d); nfe_init(&rz, d);
    nfe_mul(&p1, nf, &a->y, &b->z); nfe_mul(&p2, nf, &a->z, &b->y); nfe_sub(&rx, nf, &p1, &p2);
    nfe_mul(&p1, nf, &a->z, &b->x); nfe_mul(&p2, nf, &a->x, &b->z); nfe_sub(&ry, nf, &p1, &p2);
    nfe_mul(&p1, nf, &a->x, &b->y); nfe_mul(&p2, nf, &a->y, &b->x); nfe_sub(&rz, nf, &p1, &p2);
    nfe_copy(&out->x, &rx);
    nfe_copy(&out->y, &ry);
    nfe_copy(&out->z, &rz);
    nfe_clear(&p1); nfe_clear(&p2);
    nfe_clear(&rx); nfe_clear(&ry); nfe_clear(&rz);
}

static bool mink_v3_is_zero(const BrepVec3Nf *v) {
    return nfe_is_zero(&v->x) && nfe_is_zero(&v->y) && nfe_is_zero(&v->z);
}

static bool mink_v3_equal(const BrepNumField *nf, const BrepVec3Nf *a, const BrepVec3Nf *b) {
    BrepVec3Nf diff;
    mink_v3_init(&diff, nf->deg);
    mink_v3_sub(&diff, nf, a, b);
    bool eq = mink_v3_is_zero(&diff);
    mink_v3_clear(&diff);
    return eq;
}

static void mink_nf_init_radicals(BrepNumField *nf, u64 d1, u64 d2) {
    if (d1 <= 1ULL && d2 <= 1ULL) {
        nf_init_field(nf, BREP_NF_Q);
    } else if (d1 <= 1ULL || d2 <= 1ULL || d1 == d2) {
        u64 d = (d1 > 1ULL) ? d1 : d2;
        if (d == 2ULL) nf_init_field(nf, BREP_NF_SQRT2);
        else if (d == 3ULL) nf_init_field(nf, BREP_NF_SQRT3);
        else nf_init_quad_d(nf, d);
    } else {
        u64 a = (d1 < d2) ? d1 : d2;
        u64 b = (d1 < d2) ? d2 : d1;
        if (a == 2ULL && b == 3ULL) nf_init_field(nf, BREP_NF_SQRT2_SQRT3);
        else nf_init_biquad(nf, a, b);
    }
}

/* Construct exact right-handed orthonormal frame (e1, e2, axis) with axis = v / ||v||
 * and length L = ||v|| inside minimal BrepNumField Q / Q(sqrt(d)) / Q(sqrt(d1)+sqrt(d2)). */
static bool mink_make_orthonormal_frame(const BrepBigRat v[3], BrepNumField *nf_out,
                                        BrepVec3Nf *e1_out, BrepVec3Nf *e2_out,
                                        BrepVec3Nf *axis_out, BrepNfElem *len_out) {
    BrepBigRat vx2, vy2, vz2, l1_sq, l2_sq;
    br_init(&vx2); br_init(&vy2); br_init(&vz2); br_init(&l1_sq); br_init(&l2_sq);
    br_mul(&vx2, &v[0], &v[0]);
    br_mul(&vy2, &v[1], &v[1]);
    br_mul(&vz2, &v[2], &v[2]);
    br_add(&l1_sq, &vx2, &vy2);
    br_add(&l2_sq, &l1_sq, &vz2);
    bool z_only = br_is_zero(&l1_sq);
    if (br_is_zero(&l2_sq)) {
        br_clear(&vx2); br_clear(&vy2); br_clear(&vz2); br_clear(&l1_sq); br_clear(&l2_sq);
        return false;
    }

    BrepBigRat k1, k2;
    br_init(&k1); br_init(&k2);
    u64 d1 = 1ULL, d2 = 1ULL;
    bool ok = mink_exact_sqrt_rat(&l2_sq, &k2, &d2);
    if (ok && !z_only) {
        ok = mink_exact_sqrt_rat(&l1_sq, &k1, &d1);
    } else if (ok) {
        br_set_i64(&k1, 1, 1);
        d1 = 1ULL;
    }
    br_clear(&vx2); br_clear(&vy2); br_clear(&vz2); br_clear(&l1_sq); br_clear(&l2_sq);
    if (!ok) { br_clear(&k1); br_clear(&k2); return false; }

    mink_nf_init_radicals(nf_out, d1, d2);
    u32 deg = nf_out->deg;

    BrepNfElem sd1, sd2, k1_nf, k2_nf, len1, len2;
    nfe_init(&sd1, deg); nfe_init(&sd2, deg);
    nfe_init(&k1_nf, deg); nfe_init(&k2_nf, deg);
    nfe_init(&len1, deg); nfe_init(&len2, deg);
    if (d1 > 1ULL) nfe_set_sqrt_d(&sd1, nf_out, d1); else nfe_set_i64(&sd1, deg, 1, 1);
    if (d2 > 1ULL) nfe_set_sqrt_d(&sd2, nf_out, d2); else nfe_set_i64(&sd2, deg, 1, 1);
    nfe_set_rat(&k1_nf, deg, &k1);
    nfe_set_rat(&k2_nf, deg, &k2);
    nfe_mul(&len1, nf_out, &k1_nf, &sd1);
    nfe_mul(&len2, nf_out, &k2_nf, &sd2);

    mink_v3_init(e1_out, deg);
    mink_v3_init(e2_out, deg);
    mink_v3_init(axis_out, deg);
    nfe_init(len_out, deg);
    nfe_copy(len_out, &len2);

    BrepVec3Nf v_nf;
    mink_v3_init(&v_nf, deg);
    mink_v3_set_rat3(&v_nf, deg, v);

    BrepNfElem inv_l2, inv_l1;
    nfe_init(&inv_l2, deg); nfe_init(&inv_l1, deg);
    nfe_inv(&inv_l2, nf_out, &len2);
    mink_v3_scale(axis_out, nf_out, &v_nf, &inv_l2);

    if (z_only) {
        mink_v3_set_i64(e1_out, deg, 1, 0, 0);
    } else {
        BrepBigRat neg_vy;
        br_init(&neg_vy);
        mink_br_neg(&neg_vy, &v[1]);
        nfe_set_rat(&e1_out->x, deg, &neg_vy);
        nfe_set_rat(&e1_out->y, deg, &v[0]);
        nfe_set_i64(&e1_out->z, deg, 0, 1);
        nfe_inv(&inv_l1, nf_out, &len1);
        mink_v3_scale(e1_out, nf_out, e1_out, &inv_l1);
        br_clear(&neg_vy);
    }
    mink_v3_cross(e2_out, nf_out, axis_out, e1_out);

    nfe_clear(&inv_l1); nfe_clear(&inv_l2);
    mink_v3_clear(&v_nf);
    nfe_clear(&sd1); nfe_clear(&sd2); nfe_clear(&k1_nf); nfe_clear(&k2_nf);
    nfe_clear(&len1); nfe_clear(&len2);
    br_clear(&k1); br_clear(&k2);
    return true;
}

/* ============================================================================
 * 2. Raw BrepShell Builder & Identity-Transform Certification Finalizer
 * ============================================================================ */

static void mink_ra_init(BrepRealAlg *r, u32 deg) {
    memset(r, 0, sizeof(*r));
    r->is_nf = true;
    nfe_init(&r->val, deg);
    r->poly = NULL;
    br_init(&r->lo);
    br_init(&r->hi);
}

static void mink_ra_set_nf(BrepRealAlg *r, const BrepNfElem *v) {
    r->is_nf = true;
    nfe_copy(&r->val, v);
    r->sgn_lo = 0;
    r->sgn_hi = 0;
}

static void mink_ra_set_rat(BrepRealAlg *r, u32 deg, const BrepBigRat *q) {
    r->is_nf = true;
    nfe_set_rat(&r->val, deg, q);
    br_copy(&r->lo, q);
    br_copy(&r->hi, q);
    r->sgn_lo = 0;
    r->sgn_hi = 0;
}

static u32 mink_raw_add_surf(BrepShell *raw, BrepSurf **out_ptr) {
    if (raw->n_surfs == raw->cap_surfs) {
        u32 nc = raw->cap_surfs ? raw->cap_surfs * 2u : 16u;
        raw->surfs = (BrepSurf *)mink_xrealloc(raw->surfs, (size_t)nc * sizeof(BrepSurf));
        raw->cap_surfs = nc;
    }
    u32 id = raw->n_surfs++;
    BrepSurf *s = &raw->surfs[id];
    u32 d = raw->nf.deg;
    memset(s, 0, sizeof(*s));
    s->kind = BREP_SURF_PLANE;
    s->orient = 1;
    mink_v3_init(&s->origin, d);
    mink_v3_init(&s->e1, d);
    mink_v3_init(&s->e2, d);
    mink_v3_init(&s->axis, d);
    nfe_init(&s->r_major, d);
    nfe_init(&s->r_minor, d);
    nfe_init(&s->z0, d);
    nfe_init(&s->z1, d);
    for (int i = 0; i < 10; i++) nfe_init(&s->imp_q[i], d);
    if (out_ptr) *out_ptr = s;
    return id;
}

static u32 mink_raw_add_face(BrepShell *raw, BrepFace **out_ptr) {
    if (raw->n_faces == raw->cap_faces) {
        u32 nc = raw->cap_faces ? raw->cap_faces * 2u : 16u;
        raw->faces = (BrepFace *)mink_xrealloc(raw->faces, (size_t)nc * sizeof(BrepFace));
        raw->cap_faces = nc;
    }
    u32 id = raw->n_faces++;
    BrepFace *f = &raw->faces[id];
    memset(f, 0, sizeof(*f));
    f->orient = 1;
    br_init(&f->wit_u);
    br_init(&f->wit_v);
    mink_v3_init(&f->wit_pt3, raw->nf.deg);
    if (out_ptr) *out_ptr = f;
    return id;
}

static BrepUvLoop *mink_raw_face_push_loop(BrepFace *f, bool is_hole) {
    if (f->n_loops == f->cap_loops) {
        u32 nc = f->cap_loops ? f->cap_loops * 2u : 4u;
        f->loops = (BrepUvLoop *)mink_xrealloc(f->loops, (size_t)nc * sizeof(BrepUvLoop));
        f->cap_loops = nc;
    }
    BrepUvLoop *l = &f->loops[f->n_loops++];
    memset(l, 0, sizeof(*l));
    l->is_hole = is_hole;
    return l;
}

static BrepUvSeg *mink_raw_loop_push_seg(BrepUvLoop *l, u32 deg) {
    if (l->n_segs == l->cap_segs) {
        u32 nc = l->cap_segs ? l->cap_segs * 2u : 8u;
        l->segs = (BrepUvSeg *)mink_xrealloc(l->segs, (size_t)nc * sizeof(BrepUvSeg));
        l->cap_segs = nc;
    }
    BrepUvSeg *e = &l->segs[l->n_segs++];
    memset(e, 0, sizeof(*e));
    e->kind = BREP_UV_SEG_LINE;
    mink_ra_init(&e->u0, deg);
    mink_ra_init(&e->v0, deg);
    mink_ra_init(&e->u1, deg);
    mink_ra_init(&e->v1, deg);
    e->curve_g = NULL;
    br_init(&e->mid_param);
    mink_ra_init(&e->mid_val, deg);
    br_init(&e->mid_lo);
    br_init(&e->mid_hi);
    e->alg_branch_rank = -1;
    e->geom_curve_id = UINT32_MAX;
    e->src_vert_id = UINT32_MAX;
    e->dst_vert_id = UINT32_MAX;
    return e;
}

/* Pick strictly positive rational q < u_max (dyadic 1 / 2^k). */
static void mink_pick_interior_rat(BrepBigRat *out, const BrepNumField *nf, const BrepNfElem *u_max) {
    u32 d = nf->deg;
    BrepNfElem cand, diff;
    nfe_init(&cand, d); nfe_init(&diff, d);
    i64 den = 2;
    for (int iter = 0; iter < 50; iter++) {
        br_set_i64(out, 1, den);
        nfe_set_rat(&cand, d, out);
        nfe_sub(&diff, nf, u_max, &cand);
        if (nfe_sgn(nf, &diff) > 0) break;
        den *= 2;
    }
    nfe_clear(&cand); nfe_clear(&diff);
}

/* Add CCW rectangular face [0, u_max] x [0, 1] with optional south/north pole tags. */
static void mink_raw_add_rect_face(BrepShell *raw, u32 surf_id, const BrepNfElem *u_max_opt,
                                   bool south_pole, bool north_pole) {
    u32 d = raw->nf.deg;
    BrepFace *f = NULL;
    mink_raw_add_face(raw, &f);
    f->surf_id = surf_id;
    f->orient = 1;
    BrepUvLoop *l = mink_raw_face_push_loop(f, false);

    BrepNfElem z0, z1, u1;
    nfe_init(&z0, d); nfe_init(&z1, d); nfe_init(&u1, d);
    nfe_set_i64(&z0, d, 0, 1);
    nfe_set_i64(&z1, d, 1, 1);
    if (u_max_opt) nfe_copy(&u1, u_max_opt); else nfe_set_i64(&u1, d, 1, 1);

    const BrepNfElem *us[4][2] = { {&z0, &u1}, {&u1, &u1}, {&u1, &z0}, {&z0, &z0} };
    const BrepNfElem *vs[4][2] = { {&z0, &z0}, {&z0, &z1}, {&z1, &z1}, {&z1, &z0} };
    for (int i = 0; i < 4; i++) {
        BrepUvSeg *e = mink_raw_loop_push_seg(l, d);
        e->kind = BREP_UV_SEG_LINE;
        if (south_pole && i == 0) e->kind = BREP_UV_SEG_POLE;
        if (north_pole && i == 2) e->kind = BREP_UV_SEG_POLE;
        mink_ra_set_nf(&e->u0, us[i][0]);
        mink_ra_set_nf(&e->v0, vs[i][0]);
        mink_ra_set_nf(&e->u1, us[i][1]);
        mink_ra_set_nf(&e->v1, vs[i][1]);
    }
    if (u_max_opt) mink_pick_interior_rat(&f->wit_u, &raw->nf, u_max_opt);
    else br_set_i64(&f->wit_u, 1, 2);
    br_set_i64(&f->wit_v, 1, 2);

    nfe_clear(&z0); nfe_clear(&z1); nfe_clear(&u1);
}

/* Add exact 4-arc circular disk face (matches brep_exact_core add_exact_disk_face). */
static void mink_raw_add_disk_face(BrepShell *raw, const BrepVec3Nf *center,
                                   const BrepVec3Nf *e1_dir, const BrepVec3Nf *e2_dir,
                                   const BrepVec3Nf *normal_dir, const BrepNfElem *r) {
    u32 d = raw->nf.deg;
    BrepSurf *s = NULL;
    u32 sid = mink_raw_add_surf(raw, &s);
    s->kind = BREP_SURF_PLANE;
    s->orient = 1;

    BrepNfElem two, twoR;
    nfe_init(&two, d); nfe_init(&twoR, d);
    nfe_set_i64(&two, d, 2, 1);
    nfe_mul(&twoR, &raw->nf, &two, r);

    BrepVec3Nf t1, t2;
    mink_v3_init(&t1, d); mink_v3_init(&t2, d);
    mink_v3_scale(&t1, &raw->nf, e1_dir, r);
    mink_v3_scale(&t2, &raw->nf, e2_dir, r);
    mink_v3_sub(&s->origin, &raw->nf, center, &t1);
    mink_v3_sub(&s->origin, &raw->nf, &s->origin, &t2);
    mink_v3_scale(&s->e1, &raw->nf, e1_dir, &twoR);
    mink_v3_scale(&s->e2, &raw->nf, e2_dir, &twoR);
    mink_v3_copy(&s->axis, normal_dir);

    BrepFace *f = NULL;
    mink_raw_add_face(raw, &f);
    f->surf_id = sid;
    f->orient = 1;
    BrepUvLoop *l = mink_raw_face_push_loop(f, false);

    BrepBigRat pts_u[4], pts_v[4], mid_u[4];
    for (int i = 0; i < 4; i++) { br_init(&pts_u[i]); br_init(&pts_v[i]); br_init(&mid_u[i]); }
    br_set_i64(&pts_u[0], 1, 1); br_set_i64(&pts_v[0], 1, 2);
    br_set_i64(&pts_u[1], 1, 2); br_set_i64(&pts_v[1], 1, 1);
    br_set_i64(&pts_u[2], 0, 1); br_set_i64(&pts_v[2], 1, 2);
    br_set_i64(&pts_u[3], 1, 2); br_set_i64(&pts_v[3], 0, 1);
    br_set_i64(&mid_u[0], 3, 4);
    br_set_i64(&mid_u[1], 1, 4);
    br_set_i64(&mid_u[2], 1, 4);
    br_set_i64(&mid_u[3], 3, 4);

    for (int i = 0; i < 4; i++) {
        BrepUvSeg *e = mink_raw_loop_push_seg(l, d);
        e->kind = BREP_UV_SEG_ALG;
        mink_ra_set_rat(&e->u0, d, &pts_u[i]);
        mink_ra_set_rat(&e->v0, d, &pts_v[i]);
        mink_ra_set_rat(&e->u1, d, &pts_u[(i + 1) & 3]);
        mink_ra_set_rat(&e->v1, d, &pts_v[(i + 1) & 3]);

        e->curve_g = (BrepPoly2 *)mink_xcalloc(1u, sizeof(BrepPoly2));
        e->curve_g->deg_u = 2;
        e->curve_g->deg_v = 2;
        e->curve_g->alloc_u = 2;
        e->curve_g->alloc_v = 2;
        for (int iu = 0; iu <= 2; iu++)
            for (int iv = 0; iv <= 2; iv++)
                nfe_init(&e->curve_g->c[iu][iv], d);
        nfe_set_i64(&e->curve_g->c[2][0], d,  1, 1);
        nfe_set_i64(&e->curve_g->c[1][0], d, -1, 1);
        nfe_set_i64(&e->curve_g->c[0][2], d,  1, 1);
        nfe_set_i64(&e->curve_g->c[0][1], d, -1, 1);
        nfe_set_i64(&e->curve_g->c[0][0], d,  1, 4);

        e->u_monotone = true;
        br_copy(&e->mid_param, &mid_u[i]);

        e->mid_val.is_nf = false;
        e->mid_val.poly = (BrepPoly1 *)mink_xcalloc(1u, sizeof(BrepPoly1));
        e->mid_val.poly->deg = 2;
        e->mid_val.poly->alloc_deg = 2;
        for (int k = 0; k <= 2; k++) nfe_init(&e->mid_val.poly->c[k], d);
        nfe_set_i64(&e->mid_val.poly->c[0], d,   1, 1);
        nfe_set_i64(&e->mid_val.poly->c[1], d, -16, 1);
        nfe_set_i64(&e->mid_val.poly->c[2], d,  16, 1);
        if (i < 2) {
            /* 1/2 + sqrt(3)/4 = 0.93301270189... isolated tightly in [93301/100000, 93302/100000] */
            br_set_i64(&e->mid_val.lo, 93301, 100000);
            br_set_i64(&e->mid_val.hi, 93302, 100000);
            e->mid_val.sgn_lo = -1;
            e->mid_val.sgn_hi =  1;
            br_set_i64(&e->mid_lo, 93301, 100000);
            br_set_i64(&e->mid_hi, 93302, 100000);
        } else {
            /* 1/2 - sqrt(3)/4 = 0.06698729811... isolated tightly in [6698/100000, 6699/100000] */
            br_set_i64(&e->mid_val.lo, 6698, 100000);
            br_set_i64(&e->mid_val.hi, 6699, 100000);
            e->mid_val.sgn_lo =  1;
            e->mid_val.sgn_hi = -1;
            br_set_i64(&e->mid_lo, 6698, 100000);
            br_set_i64(&e->mid_hi, 6699, 100000);
        }
    }
    br_set_i64(&f->wit_u, 1, 2);
    br_set_i64(&f->wit_v, 1, 2);

    for (int i = 0; i < 4; i++) { br_clear(&pts_u[i]); br_clear(&pts_v[i]); br_clear(&mid_u[i]); }
    mink_v3_clear(&t1); mink_v3_clear(&t2);
    nfe_clear(&two); nfe_clear(&twoR);
}

static u64 mink_raw_finalize_certified(BrepShell *out, BrepShell *raw) {
    memset(out, 0, sizeof(*out));
    u32 d = raw->nf.deg;
    BrepNfElem I[3][3];
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++) {
            nfe_init(&I[r][c], d);
            nfe_set_i64(&I[r][c], d, (r == c) ? 1 : 0, 1);
        }
    }
    BrepVec3Nf zero_t;
    mink_v3_init(&zero_t, d);
    u64 rc = brep_shell_transform_field(out, raw, &raw->nf, I, &zero_t);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) nfe_clear(&I[r][c]);
    mink_v3_clear(&zero_t);
    brep_shell_free(raw);
    if (rc != BREP_OK) {
        brep_shell_free(out);
        return rc;
    }
    for (u32 i = 0; i < out->n_surfs; i++) {
        if (!out->surfs[i].certified) {
            brep_shell_free(out);
            return BREP_ERR_CERT_FAIL;
        }
    }
    return BREP_OK;
}

static u64 mink_shell_clone(BrepShell *out, const BrepShell *in) {
    memset(out, 0, sizeof(*out));
    u32 d = in->nf.deg;
    BrepNfElem I[3][3];
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++) {
            nfe_init(&I[r][c], d);
            nfe_set_i64(&I[r][c], d, (r == c) ? 1 : 0, 1);
        }
    }
    BrepVec3Nf zero_t;
    mink_v3_init(&zero_t, d);
    u64 rc = brep_shell_transform_field(out, in, &in->nf, I, &zero_t);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) nfe_clear(&I[r][c]);
    mink_v3_clear(&zero_t);
    if (rc != BREP_OK) brep_shell_free(out);
    return rc;
}

static u64 mink_certified_boolean(BrepCtx *ctx, BrepShell *out,
                                  const BrepShell *shA, const BrepShell *shB,
                                  u64 op_flags, BrepMinkowskiReport *rep) {
    memset(out, 0, sizeof(*out));
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, out, &wit, shA, shB, op_flags);
    if (rep) rep->n_boolean_ops++;
    if (rc != BREP_OK) {
        brep_shell_free(out);
        brep_witness_free(&wit);
        if (rep) snprintf(rep->detail, sizeof(rep->detail), "brep_boolean_exec failed (rc=%llu)", (unsigned long long)rc);
        return rc;
    }
    BrepCertReport crep;
    memset(&crep, 0, sizeof(crep));
    u64 crc = brep_cert_check(ctx, &crep, &wit, out, shA, shB);
    brep_witness_free(&wit);
    if (crc != BREP_OK) {
        brep_shell_free(out);
        if (rep) snprintf(rep->detail, sizeof(rep->detail), "brep_cert_check failed: %.220s", crep.fail_reason);
        return crc;
    }
    if (rep) rep->n_cert_passed++;
    return BREP_OK;
}

/* ============================================================================
 * 3. Live Verified x86-64 Shell Topology & Mesh Watertightness Verification
 * ============================================================================ */

u64 brep_minkowski_verify_shell(BrepCtx *ctx, const BrepShell *sh, BrepMinkowskiReport *rep) {
    if (!sh) return BREP_ERR_DEGENERATE;
    bool topo_ok = true;
    char reason[256] = {0};

    if (sh->n_faces == 0u || sh->n_sheets == 0u) {
        topo_ok = false;
        snprintf(reason, sizeof(reason), "empty shell (faces=%u sheets=%u)", sh->n_faces, sh->n_sheets);
    }
    for (u32 i = 0; i < sh->n_surfs && topo_ok; i++) {
        if (!sh->surfs[i].certified) {
            topo_ok = false;
            snprintf(reason, sizeof(reason), "surface %u failed algebraic F(S)===0 certification", i);
        }
    }
    for (u32 h = 0; h < sh->n_hes && topo_ok; h++) {
        u32 tw = sh->hes[h].twin_he;
        if (tw == UINT32_MAX || tw >= sh->n_hes || sh->hes[tw].twin_he != h) {
            topo_ok = false;
            snprintf(reason, sizeof(reason), "naked or non-involutive half-edge %u on face %u", h, sh->hes[h].face_id);
        } else if (sh->hes[tw].src_geom_vert != sh->hes[h].dst_geom_vert ||
                   sh->hes[tw].dst_geom_vert != sh->hes[h].src_geom_vert) {
            topo_ok = false;
            snprintf(reason, sizeof(reason), "orientation mismatch on half-edge %u", h);
        }
    }
    for (u32 s = 0; s < sh->n_sheets && topo_ok; s++) {
        i32 chi = sh->sheets[s].euler_chi;
        if (chi > 2 || (chi & 1) != 0) {
            topo_ok = false;
            snprintf(reason, sizeof(reason), "sheet %u invalid Euler chi=%d", s, chi);
            break;
        }
#ifdef BREP_LINK_VERIFIED_X64
        u32 n_he_s = 0u;
        for (u32 h = 0; h < sh->n_hes; h++) {
            u32 fi = sh->hes[h].face_id;
            if (fi < sh->n_faces && sh->faces[fi].sheet_id == s) n_he_s++;
        }
        if (n_he_s > 0u) {
            u32 *he_loc = (u32 *)mink_xcalloc(sh->n_hes, sizeof(u32));
            u32 *tv_loc = (u32 *)mink_xcalloc(sh->n_tverts ? sh->n_tverts : 1u, sizeof(u32));
            u32 *te_loc = (u32 *)mink_xcalloc(sh->n_tedges ? sh->n_tedges : 1u, sizeof(u32));
            u32 *fa_loc = (u32 *)mink_xcalloc(sh->n_faces ? sh->n_faces : 1u, sizeof(u32));
            for (u32 i = 0; i < sh->n_hes; i++) he_loc[i] = UINT32_MAX;
            for (u32 i = 0; i < sh->n_tverts; i++) tv_loc[i] = UINT32_MAX;
            for (u32 i = 0; i < sh->n_tedges; i++) te_loc[i] = UINT32_MAX;
            for (u32 i = 0; i < sh->n_faces; i++) fa_loc[i] = UINT32_MAX;
            u32 l_he = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;
            for (u32 fi = 0; fi < sh->n_faces; fi++) if (sh->faces[fi].sheet_id == s) fa_loc[fi] = l_fa++;
            for (u32 i = 0; i < sh->n_tverts; i++) if (sh->tverts[i].sheet_id == s) tv_loc[i] = l_tv++;
            for (u32 h = 0; h < sh->n_hes; h++) {
                u32 fi = sh->hes[h].face_id;
                if (fi < sh->n_faces && sh->faces[fi].sheet_id == s) he_loc[h] = l_he++;
            }
            for (u32 e = 0; e < sh->n_tedges; e++) {
                u32 h0 = sh->tedges[e].he0;
                if (h0 < sh->n_hes && he_loc[h0] != UINT32_MAX) te_loc[e] = l_te++;
            }
            BrepX64HalfEdge *shes = (BrepX64HalfEdge *)mink_xcalloc(n_he_s, sizeof(BrepX64HalfEdge));
            for (u32 h = 0; h < sh->n_hes; h++) {
                u32 lh = he_loc[h];
                if (lh == UINT32_MAX) continue;
                const BrepHalfEdge *src = &sh->hes[h];
                shes[lh] = (BrepX64HalfEdge){
                    (src->src_topo_vert < sh->n_tverts) ? tv_loc[src->src_topo_vert] : UINT32_MAX,
                    (src->dst_topo_vert < sh->n_tverts) ? tv_loc[src->dst_topo_vert] : UINT32_MAX,
                    src->src_geom_vert, src->dst_geom_vert,
                    (src->topo_edge_id < sh->n_tedges) ? te_loc[src->topo_edge_id] : UINT32_MAX,
                    src->geom_curve_id,
                    (src->face_id < sh->n_faces) ? fa_loc[src->face_id] : UINT32_MAX,
                    (src->twin_he < sh->n_hes) ? he_loc[src->twin_he] : UINT32_MAX,
                    (src->next_he < sh->n_hes) ? he_loc[src->next_he] : UINT32_MAX,
                    (src->prev_he < sh->n_hes) ? he_loc[src->prev_he] : UINT32_MAX,
                    src->is_pole ? 1u : 0u, 0u
                };
            }
            u64 xrc = leanqbe_brep_check_sheet_topo(
                shes, (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa, (u64)sh->sheets[s].n_hole_rings);
            if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
            free(shes); free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
            if (xrc != BREP_OK) {
                topo_ok = false;
                snprintf(reason, sizeof(reason), "verified x86-64 check_sheet_topo rejected sheet %u", s);
            }
        }
#endif
    }

    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(ctx, &mesh, sh, 8u, 0ULL);
    bool mesh_ok = false;
    double mesh_vol = 0.0;
    if (mrc == BREP_OK && mesh.n_tris > 0u) {
        mesh_vol = brep_mesh_signed_volume(&mesh);
        mesh_ok = (brep_x64_verify_mesh_out_watertight(ctx, &mesh) == BREP_OK);
        if (!mesh_ok && topo_ok) {
            snprintf(reason, sizeof(reason), "mesh watertight check failed (tris=%u)", mesh.n_tris);
        }
    } else if (topo_ok) {
        snprintf(reason, sizeof(reason), "brep_export_mesh failed (rc=%llu)", (unsigned long long)mrc);
    }
    brep_mesh_free(&mesh);

    double exact_vol = brep_shell_exact_volume(sh);
    bool vol_ok = isfinite(exact_vol) && exact_vol > 0.0 && isfinite(mesh_vol) && mesh_vol > 0.0;
    if (!vol_ok && topo_ok && mesh_ok) {
        snprintf(reason, sizeof(reason), "non-positive or non-finite shell volume (exact=%.6g mesh=%.6g)",
                 exact_vol, mesh_vol);
    }
    bool ok = topo_ok && mesh_ok && vol_ok;
    if (rep) {
        rep->status = ok ? BREP_OK : BREP_ERR_CERT_FAIL;
        rep->topo_watertight_ok = topo_ok;
        rep->mesh_watertight_ok = mesh_ok;
        rep->exact_volume = exact_vol;
        rep->mesh_volume = mesh_vol;
        if (!ok) snprintf(rep->detail, sizeof(rep->detail), "%s", reason);
        else snprintf(rep->detail, sizeof(rep->detail), "OK (sheets=%u faces=%u vol=%.6f)",
                      sh->n_sheets, sh->n_faces, exact_vol);
    }
    return ok ? BREP_OK : BREP_ERR_CERT_FAIL;
}

/* Verify shell; on failure free and zero-init *out so callers never leak on error. */
static u64 mink_verify_or_free(BrepCtx *ctx, BrepShell *out, BrepMinkowskiReport *rep) {
    u64 rc = brep_minkowski_verify_shell(ctx, out, rep);
    if (rc != BREP_OK) brep_shell_free(out);
    return rc;
}

/* ============================================================================
 * 4. Exact 3D Convex Hull over BrepNumField (with Exact Coplanar Facet Merging)
 * ============================================================================ */

static i32 mink_orient3d_nf(const BrepNumField *nf,
                            const BrepVec3Nf *a, const BrepVec3Nf *b,
                            const BrepVec3Nf *c, const BrepVec3Nf *d_pt) {
    u32 deg = nf->deg;
    BrepVec3Nf ab, ac, ad, cr;
    mink_v3_init(&ab, deg); mink_v3_init(&ac, deg);
    mink_v3_init(&ad, deg); mink_v3_init(&cr, deg);
    mink_v3_sub(&ab, nf, b, a);
    mink_v3_sub(&ac, nf, c, a);
    mink_v3_sub(&ad, nf, d_pt, a);
    mink_v3_cross(&cr, nf, &ab, &ac);
    BrepNfElem det;
    nfe_init(&det, deg);
    mink_v3_dot(&det, nf, &cr, &ad);
    i32 sgn = nfe_sgn(nf, &det);
    nfe_clear(&det);
    mink_v3_clear(&ab); mink_v3_clear(&ac); mink_v3_clear(&ad); mink_v3_clear(&cr);
    return sgn;
}

typedef struct {
    u32  v[3];
    bool alive;
    bool vis;
} MinkHullTri;

typedef struct {
    u32 u, v;
} MinkHullEdge;

/* Build exact closed convex polyhedral BrepShell from unique points P[0..n-1] over nf. */
static u64 mink_make_convex_hull_nf(BrepShell *out, const BrepNumField *nf,
                                    const BrepVec3Nf *in_pts, u32 n_in) {
    if (!out || !nf || !in_pts || n_in < 4u) return BREP_ERR_DEGENERATE;
    u32 d = nf->deg;

    /* 1. Deduplicate exact points */
    BrepVec3Nf *pts = (BrepVec3Nf *)mink_xcalloc(n_in, sizeof(BrepVec3Nf));
    u32 n_pts = 0u;
    for (u32 i = 0; i < n_in; i++) {
        bool dup = false;
        for (u32 j = 0; j < n_pts; j++) {
            if (mink_v3_equal(nf, &in_pts[i], &pts[j])) { dup = true; break; }
        }
        if (!dup) {
            mink_v3_init(&pts[n_pts], d);
            mink_v3_copy(&pts[n_pts], &in_pts[i]);
            n_pts++;
        }
    }
    if (n_pts < 4u) {
        for (u32 i = 0; i < n_pts; i++) mink_v3_clear(&pts[i]);
        free(pts);
        return BREP_ERR_DEGENERATE;
    }

    /* 2. Find initial non-degenerate tetrahedron (i0, i1, i2, i3) */
    u32 i0 = 0u, i1 = 1u, i2 = UINT32_MAX, i3 = UINT32_MAX;
    for (u32 i = 2u; i < n_pts; i++) {
        BrepVec3Nf ab, ac, cr;
        mink_v3_init(&ab, d); mink_v3_init(&ac, d); mink_v3_init(&cr, d);
        mink_v3_sub(&ab, nf, &pts[i1], &pts[i0]);
        mink_v3_sub(&ac, nf, &pts[i], &pts[i0]);
        mink_v3_cross(&cr, nf, &ab, &ac);
        bool noncol = !mink_v3_is_zero(&cr);
        mink_v3_clear(&ab); mink_v3_clear(&ac); mink_v3_clear(&cr);
        if (noncol) { i2 = i; break; }
    }
    if (i2 == UINT32_MAX) {
        for (u32 i = 0; i < n_pts; i++) mink_v3_clear(&pts[i]);
        free(pts);
        return BREP_ERR_DEGENERATE;
    }
    i32 o3 = 0;
    for (u32 i = 0u; i < n_pts; i++) {
        if (i == i0 || i == i1 || i == i2) continue;
        o3 = mink_orient3d_nf(nf, &pts[i0], &pts[i1], &pts[i2], &pts[i]);
        if (o3 != 0) { i3 = i; break; }
    }
    if (i3 == UINT32_MAX) {
        for (u32 i = 0; i < n_pts; i++) mink_v3_clear(&pts[i]);
        free(pts);
        return BREP_ERR_DEGENERATE;
    }
    /* Orient so (i0, i1, i2) sees i3 strictly BEHIND (orient3d < 0 -> outward CCW!) */
    if (o3 > 0) { u32 tmp = i1; i1 = i2; i2 = tmp; }

    u32 cap_t = 32u, n_t = 0u;
    MinkHullTri *tris = (MinkHullTri *)mink_xcalloc(cap_t, sizeof(MinkHullTri));
    tris[n_t++] = (MinkHullTri){ {i0, i1, i2}, true, false };
    tris[n_t++] = (MinkHullTri){ {i0, i3, i1}, true, false };
    tris[n_t++] = (MinkHullTri){ {i1, i3, i2}, true, false };
    tris[n_t++] = (MinkHullTri){ {i2, i3, i0}, true, false };

    /* 3. Exact Beneath-Beyond Incremental Hull */
    u32 cap_he = 64u;
    MinkHullEdge *hor = (MinkHullEdge *)mink_xcalloc(cap_he, sizeof(MinkHullEdge));

    for (u32 pi = 0; pi < n_pts; pi++) {
        if (pi == i0 || pi == i1 || pi == i2 || pi == i3) continue;
        u32 n_vis = 0u;
        for (u32 t = 0; t < n_t; t++) {
            if (!tris[t].alive) continue;
            i32 s = mink_orient3d_nf(nf, &pts[tris[t].v[0]], &pts[tris[t].v[1]], &pts[tris[t].v[2]], &pts[pi]);
            tris[t].vis = (s > 0);
            if (tris[t].vis) n_vis++;
        }
        if (n_vis == 0u) continue;

        /* Horizon edges: directed (u -> v) on visible tri whose twin (v -> u) is on a non-visible alive tri */
        u32 n_hor = 0u;
        for (u32 t = 0; t < n_t; t++) {
            if (!tris[t].alive || !tris[t].vis) continue;
            for (int e = 0; e < 3; e++) {
                u32 u = tris[t].v[e];
                u32 v = tris[t].v[(e + 1) % 3];
                bool twin_vis = false;
                for (u32 o = 0; o < n_t; o++) {
                    if (!tris[o].alive || o == t) continue;
                    for (int oe = 0; oe < 3; oe++) {
                        if (tris[o].v[oe] == v && tris[o].v[(oe + 1) % 3] == u) {
                            twin_vis = tris[o].vis;
                            goto found_twin;
                        }
                    }
                }
            found_twin:
                if (!twin_vis) {
                    if (n_hor == cap_he) {
                        cap_he *= 2u;
                        hor = (MinkHullEdge *)mink_xrealloc(hor, (size_t)cap_he * sizeof(MinkHullEdge));
                    }
                    hor[n_hor++] = (MinkHullEdge){ u, v };
                }
            }
        }
        for (u32 t = 0; t < n_t; t++) {
            if (tris[t].alive && tris[t].vis) { tris[t].alive = false; tris[t].vis = false; }
        }
        for (u32 k = 0; k < n_hor; k++) {
            if (n_t == cap_t) {
                cap_t *= 2u;
                tris = (MinkHullTri *)mink_xrealloc(tris, (size_t)cap_t * sizeof(MinkHullTri));
            }
            tris[n_t++] = (MinkHullTri){ {hor[k].u, hor[k].v, pi}, true, false };
        }
    }
    free(hor);

    /* 4. Merge coplanar alive triangles into exact minimal convex polygon faces */
    u32 n_alive = 0u;
    for (u32 t = 0; t < n_t; t++) if (tris[t].alive) n_alive++;
    BrepVec3Nf *tnorm = (BrepVec3Nf *)mink_xcalloc(n_t, sizeof(BrepVec3Nf));
    bool *used = (bool *)mink_xcalloc(n_t, sizeof(bool));
    for (u32 t = 0; t < n_t; t++) {
        mink_v3_init(&tnorm[t], d);
        if (!tris[t].alive) continue;
        BrepVec3Nf e1, e2;
        mink_v3_init(&e1, d); mink_v3_init(&e2, d);
        mink_v3_sub(&e1, nf, &pts[tris[t].v[1]], &pts[tris[t].v[0]]);
        mink_v3_sub(&e2, nf, &pts[tris[t].v[2]], &pts[tris[t].v[0]]);
        mink_v3_cross(&tnorm[t], nf, &e1, &e2);
        mink_v3_clear(&e1); mink_v3_clear(&e2);
    }

    BrepShell raw;
    brep_shell_init_field(&raw, nf);

    for (u32 t = 0; t < n_t; t++) {
        if (!tris[t].alive || used[t]) continue;
        /* Gather all triangles coplanar with t and same outward sense */
        u32 *grp = (u32 *)mink_xcalloc(n_alive, sizeof(u32));
        u32 n_grp = 0u;
        grp[n_grp++] = t;
        used[t] = true;
        for (u32 o = t + 1u; o < n_t; o++) {
            if (!tris[o].alive || used[o]) continue;
            BrepVec3Nf cr, dp;
            BrepNfElem dt, pl;
            mink_v3_init(&cr, d); mink_v3_init(&dp, d);
            nfe_init(&dt, d); nfe_init(&pl, d);
            mink_v3_cross(&cr, nf, &tnorm[t], &tnorm[o]);
            bool same = false;
            if (mink_v3_is_zero(&cr)) {
                mink_v3_dot(&dt, nf, &tnorm[t], &tnorm[o]);
                if (nfe_sgn(nf, &dt) > 0) {
                    mink_v3_sub(&dp, nf, &pts[tris[o].v[0]], &pts[tris[t].v[0]]);
                    mink_v3_dot(&pl, nf, &tnorm[t], &dp);
                    if (nfe_is_zero(&pl)) same = true;
                }
            }
            mink_v3_clear(&cr); mink_v3_clear(&dp);
            nfe_clear(&dt); nfe_clear(&pl);
            if (same) { grp[n_grp++] = o; used[o] = true; }
        }

        /* Collect boundary half-edges of this coplanar group (cancel interior shared pairs) */
        MinkHullEdge *eds = (MinkHullEdge *)mink_xcalloc(3u * n_grp, sizeof(MinkHullEdge));
        u32 n_eds = 0u;
        for (u32 g = 0; g < n_grp; g++) {
            const MinkHullTri *gt = &tris[grp[g]];
            for (int e = 0; e < 3; e++) {
                u32 u = gt->v[e], v = gt->v[(e + 1) % 3];
                bool canceled = false;
                for (u32 k = 0; k < n_eds; k++) {
                    if (eds[k].u == v && eds[k].v == u) {
                        eds[k] = eds[--n_eds];
                        canceled = true;
                        break;
                    }
                }
                if (!canceled) eds[n_eds++] = (MinkHullEdge){ u, v };
            }
        }
        free(grp);
        if (n_eds < 3u) { free(eds); continue; }

        /* Walk single CCW polygon cycle */
        u32 *cyc = (u32 *)mink_xcalloc(n_eds, sizeof(u32));
        u32 n_cyc = 0u;
        u32 cur_v = eds[0].u;
        for (u32 step = 0; step < n_eds; step++) {
            cyc[n_cyc++] = cur_v;
            u32 nxt = UINT32_MAX;
            for (u32 k = 0; k < n_eds; k++) {
                if (eds[k].u == cur_v) { nxt = eds[k].v; break; }
            }
            if (nxt == UINT32_MAX || nxt == cyc[0]) break;
            cur_v = nxt;
        }
        free(eds);

        /* Remove strictly collinear intermediate polygon vertices */
        u32 *poly = (u32 *)mink_xcalloc(n_cyc, sizeof(u32));
        u32 n_poly = 0u;
        for (u32 k = 0; k < n_cyc; k++) {
            u32 vp = cyc[(k + n_cyc - 1u) % n_cyc];
            u32 vc = cyc[k];
            u32 vn = cyc[(k + 1u) % n_cyc];
            BrepVec3Nf d1, d2, cr;
            mink_v3_init(&d1, d); mink_v3_init(&d2, d); mink_v3_init(&cr, d);
            mink_v3_sub(&d1, nf, &pts[vc], &pts[vp]);
            mink_v3_sub(&d2, nf, &pts[vn], &pts[vc]);
            mink_v3_cross(&cr, nf, &d1, &d2);
            bool keep = !mink_v3_is_zero(&cr);
            mink_v3_clear(&d1); mink_v3_clear(&d2); mink_v3_clear(&cr);
            if (keep) poly[n_poly++] = vc;
        }
        free(cyc);
        if (n_poly < 3u) { free(poly); continue; }

        /* Build exact planar surface with origin = pts[poly[0]], e1 = pts[poly[1]]-O, e2 = pts[poly[n-1]]-O */
        BrepSurf *s = NULL;
        u32 sid = mink_raw_add_surf(&raw, &s);
        s->kind = BREP_SURF_PLANE;
        s->orient = 1;
        mink_v3_copy(&s->origin, &pts[poly[0]]);
        mink_v3_sub(&s->e1, nf, &pts[poly[1]], &s->origin);
        mink_v3_sub(&s->e2, nf, &pts[poly[n_poly - 1u]], &s->origin);
        mink_v3_cross(&s->axis, nf, &s->e1, &s->e2);

        /* Solve exact 2x2 Gram system to project each poly vertex to (u_k, v_k) */
        BrepNfElem g11, g12, g22, det, t1, t2;
        nfe_init(&g11, d); nfe_init(&g12, d); nfe_init(&g22, d);
        nfe_init(&det, d); nfe_init(&t1, d); nfe_init(&t2, d);
        mink_v3_dot(&g11, nf, &s->e1, &s->e1);
        mink_v3_dot(&g12, nf, &s->e1, &s->e2);
        mink_v3_dot(&g22, nf, &s->e2, &s->e2);
        nfe_mul(&t1, nf, &g11, &g22);
        nfe_mul(&t2, nf, &g12, &g12);
        nfe_sub(&det, nf, &t1, &t2);

        BrepNfElem *us = (BrepNfElem *)mink_xcalloc(n_poly, sizeof(BrepNfElem));
        BrepNfElem *vs = (BrepNfElem *)mink_xcalloc(n_poly, sizeof(BrepNfElem));
        for (u32 k = 0; k < n_poly; k++) {
            nfe_init(&us[k], d); nfe_init(&vs[k], d);
            BrepVec3Nf dp;
            BrepNfElem b1, b2;
            mink_v3_init(&dp, d); nfe_init(&b1, d); nfe_init(&b2, d);
            mink_v3_sub(&dp, nf, &pts[poly[k]], &s->origin);
            mink_v3_dot(&b1, nf, &dp, &s->e1);
            mink_v3_dot(&b2, nf, &dp, &s->e2);
            nfe_mul(&t1, nf, &b1, &g22); nfe_mul(&t2, nf, &b2, &g12);
            nfe_sub(&us[k], nf, &t1, &t2); nfe_div(&us[k], nf, &us[k], &det);
            nfe_mul(&t1, nf, &g11, &b2); nfe_mul(&t2, nf, &g12, &b1);
            nfe_sub(&vs[k], nf, &t1, &t2); nfe_div(&vs[k], nf, &vs[k], &det);
            mink_v3_clear(&dp); nfe_clear(&b1); nfe_clear(&b2);
        }

        /* Normalize planar surface parameterization strictly into [0, 1]^2!
         * Without this, >4-gon or wider-far-edge frustum faces exceed [0, 1]^2
         * and get clipped by uv_arrange_face's [0, 1]^2 arrangement walls! */
        {
            BrepNfElem umin, umax, vmin, vmax, du, dv, diff;
            nfe_init(&umin, d); nfe_init(&umax, d); nfe_init(&vmin, d); nfe_init(&vmax, d);
            nfe_init(&du, d); nfe_init(&dv, d); nfe_init(&diff, d);
            nfe_copy(&umin, &us[0]); nfe_copy(&umax, &us[0]);
            nfe_copy(&vmin, &vs[0]); nfe_copy(&vmax, &vs[0]);
            for (u32 k = 1; k < n_poly; k++) {
                nfe_sub(&diff, nf, &us[k], &umin); if (nfe_sgn(nf, &diff) < 0) nfe_copy(&umin, &us[k]);
                nfe_sub(&diff, nf, &us[k], &umax); if (nfe_sgn(nf, &diff) > 0) nfe_copy(&umax, &us[k]);
                nfe_sub(&diff, nf, &vs[k], &vmin); if (nfe_sgn(nf, &diff) < 0) nfe_copy(&vmin, &vs[k]);
                nfe_sub(&diff, nf, &vs[k], &vmax); if (nfe_sgn(nf, &diff) > 0) nfe_copy(&vmax, &vs[k]);
            }
            nfe_sub(&du, nf, &umax, &umin);
            nfe_sub(&dv, nf, &vmax, &vmin);
            if (nfe_sgn(nf, &du) > 0 && nfe_sgn(nf, &dv) > 0) {
                BrepVec3Nf sh1, sh2, ne1, ne2;
                mink_v3_init(&sh1, d); mink_v3_init(&sh2, d);
                mink_v3_init(&ne1, d); mink_v3_init(&ne2, d);
                mink_v3_scale(&sh1, nf, &s->e1, &umin);
                mink_v3_scale(&sh2, nf, &s->e2, &vmin);
                mink_v3_add(&s->origin, nf, &s->origin, &sh1);
                mink_v3_add(&s->origin, nf, &s->origin, &sh2);
                mink_v3_scale(&ne1, nf, &s->e1, &du);
                mink_v3_scale(&ne2, nf, &s->e2, &dv);
                mink_v3_copy(&s->e1, &ne1);
                mink_v3_copy(&s->e2, &ne2);
                mink_v3_cross(&s->axis, nf, &s->e1, &s->e2);
                for (u32 k = 0; k < n_poly; k++) {
                    nfe_sub(&diff, nf, &us[k], &umin); nfe_div(&us[k], nf, &diff, &du);
                    nfe_sub(&diff, nf, &vs[k], &vmin); nfe_div(&vs[k], nf, &diff, &dv);
                }
                mink_v3_clear(&sh1); mink_v3_clear(&sh2);
                mink_v3_clear(&ne1); mink_v3_clear(&ne2);
            }
            nfe_clear(&umin); nfe_clear(&umax); nfe_clear(&vmin); nfe_clear(&vmax);
            nfe_clear(&du); nfe_clear(&dv); nfe_clear(&diff);
        }

        double sum_u = 0.0, sum_v = 0.0;
        for (u32 k = 0; k < n_poly; k++) {
            sum_u += nfe_to_double(nf, &us[k]);
            sum_v += nfe_to_double(nf, &vs[k]);
        }

        BrepFace *f = NULL;
        mink_raw_add_face(&raw, &f);
        f->surf_id = sid;
        f->orient = 1;
        BrepUvLoop *l = mink_raw_face_push_loop(f, false);
        for (u32 k = 0; k < n_poly; k++) {
            u32 kn = (k + 1u) % n_poly;
            BrepUvSeg *e = mink_raw_loop_push_seg(l, d);
            e->kind = BREP_UV_SEG_LINE;
            mink_ra_set_nf(&e->u0, &us[k]);
            mink_ra_set_nf(&e->v0, &vs[k]);
            mink_ra_set_nf(&e->u1, &us[kn]);
            mink_ra_set_nf(&e->v1, &vs[kn]);
        }

        /* Exact rational witness: centroid if Q, else tight dyadic rational near centroid (strictly inside convex poly!) */
        if (d == 1u) {
            BrepBigRat acc_u, acc_v, inv_n, rtmp;
            br_init(&acc_u); br_init(&acc_v); br_init(&inv_n); br_init(&rtmp);
            br_set_i64(&acc_u, 0, 1); br_set_i64(&acc_v, 0, 1);
            for (u32 k = 0; k < n_poly; k++) {
                mink_nfe_to_rat(&rtmp, &us[k]); br_add(&acc_u, &acc_u, &rtmp);
                mink_nfe_to_rat(&rtmp, &vs[k]); br_add(&acc_v, &acc_v, &rtmp);
            }
            br_set_i64(&inv_n, 1, (i64)n_poly);
            br_mul(&f->wit_u, &acc_u, &inv_n);
            br_mul(&f->wit_v, &acc_v, &inv_n);
            br_clear(&acc_u); br_clear(&acc_v); br_clear(&inv_n); br_clear(&rtmp);
        } else {
            double cu = sum_u / (double)n_poly;
            double cv = sum_v / (double)n_poly;
            i64 q_u = (i64)llround(cu * 1024.0);
            i64 q_v = (i64)llround(cv * 1024.0);
            br_set_i64(&f->wit_u, q_u, 1024);
            br_set_i64(&f->wit_v, q_v, 1024);
        }

        for (u32 k = 0; k < n_poly; k++) { nfe_clear(&us[k]); nfe_clear(&vs[k]); }
        free(us); free(vs); free(poly);
        nfe_clear(&g11); nfe_clear(&g12); nfe_clear(&g22);
        nfe_clear(&det); nfe_clear(&t1); nfe_clear(&t2);
    }

    for (u32 t = 0; t < n_t; t++) mink_v3_clear(&tnorm[t]);
    free(tnorm); free(used); free(tris);
    for (u32 i = 0; i < n_pts; i++) mink_v3_clear(&pts[i]);
    free(pts);

    return mink_raw_finalize_certified(out, &raw);
}

u64 brep_minkowski_make_convex_hull_rat(BrepShell *out, const BrepBigRat (*pts)[3], u32 n_pts) {
    if (!out || !pts || n_pts < 4u) return BREP_ERR_DEGENERATE;
    BrepNumField nf;
    nf_init_field(&nf, BREP_NF_Q);
    BrepVec3Nf *vpts = (BrepVec3Nf *)mink_xcalloc(n_pts, sizeof(BrepVec3Nf));
    for (u32 i = 0; i < n_pts; i++) {
        mink_v3_init(&vpts[i], 1u);
        mink_v3_set_rat3(&vpts[i], 1u, pts[i]);
    }
    u64 rc = mink_make_convex_hull_nf(out, &nf, vpts, n_pts);
    for (u32 i = 0; i < n_pts; i++) mink_v3_clear(&vpts[i]);
    free(vpts);
    nf_clear_field(&nf);
    return rc;
}

u64 brep_minkowski_make_convex_hull_i64(BrepShell *out, const i64 (*pts)[3], u32 n_pts) {
    if (!out || !pts || n_pts < 4u) return BREP_ERR_DEGENERATE;
    BrepBigRat (*rpts)[3] = (BrepBigRat (*)[3])mink_xcalloc(n_pts, sizeof(BrepBigRat[3]));
    for (u32 i = 0; i < n_pts; i++) {
        for (int c = 0; c < 3; c++) {
            br_init(&rpts[i][c]);
            br_set_i64(&rpts[i][c], pts[i][c], 1);
        }
    }
    u64 rc = brep_minkowski_make_convex_hull_rat(out, (const BrepBigRat (*)[3])rpts, n_pts);
    for (u32 i = 0; i < n_pts; i++)
        for (int c = 0; c < 3; c++) br_clear(&rpts[i][c]);
    free(rpts);
    return rc;
}

/* ============================================================================
 * 5. Exact Convex Polyhedral Minkowski Sum P (+) Q
 * ============================================================================ */

static bool mink_extract_shell_verts_nf(const BrepShell *sh, const BrepNumField *dst_nf,
                                        BrepVec3Nf **pts_out, u32 *n_out) {
    if (!sh || sh->n_gverts == 0u) return false;
    u32 d = dst_nf->deg;
    BrepVec3Nf *pts = (BrepVec3Nf *)mink_xcalloc(sh->n_gverts, sizeof(BrepVec3Nf));
    for (u32 i = 0; i < sh->n_gverts; i++) {
        mink_v3_init(&pts[i], d);
        if (!sh->gverts[i].x.is_nf || !sh->gverts[i].y.is_nf || !sh->gverts[i].z.is_nf) {
            for (u32 j = 0; j <= i; j++) mink_v3_clear(&pts[j]);
            free(pts);
            return false;
        }
        (void)nfe_embed_field(&pts[i].x, dst_nf, &sh->gverts[i].x.val, &sh->nf);
        (void)nfe_embed_field(&pts[i].y, dst_nf, &sh->gverts[i].y.val, &sh->nf);
        (void)nfe_embed_field(&pts[i].z, dst_nf, &sh->gverts[i].z.val, &sh->nf);
    }
    *pts_out = pts;
    *n_out = sh->n_gverts;
    return true;
}

u64 brep_minkowski_sum_convex_poly(BrepShell *out, const BrepShell *shA, const BrepShell *shB) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !shA || !shB) return BREP_ERR_DEGENERATE;
    BrepNumField nf;
    if (!nf_join_fields(&nf, &shA->nf, &shB->nf)) return BREP_ERR_UNSUPPORTED;

    BrepVec3Nf *va = NULL, *vb = NULL;
    u32 na = 0u, nb = 0u;
    if (!mink_extract_shell_verts_nf(shA, &nf, &va, &na) ||
        !mink_extract_shell_verts_nf(shB, &nf, &vb, &nb)) {
        if (va) { for (u32 i = 0; i < na; i++) mink_v3_clear(&va[i]); free(va); }
        if (vb) { for (u32 i = 0; i < nb; i++) mink_v3_clear(&vb[i]); free(vb); }
        nf_clear_field(&nf);
        return BREP_ERR_UNSUPPORTED;
    }
    if (na == 0u || nb == 0u || na > UINT32_MAX / nb) {
        for (u32 i = 0; i < na; i++) mink_v3_clear(&va[i]);
        free(va);
        for (u32 i = 0; i < nb; i++) mink_v3_clear(&vb[i]);
        free(vb);
        nf_clear_field(&nf);
        return BREP_ERR_CAPACITY;
    }

    u32 n_sum = na * nb;
    BrepVec3Nf *sums = (BrepVec3Nf *)mink_xcalloc(n_sum, sizeof(BrepVec3Nf));
    u32 idx = 0u;
    for (u32 i = 0; i < na; i++) {
        for (u32 j = 0; j < nb; j++) {
            mink_v3_init(&sums[idx], nf.deg);
            mink_v3_add(&sums[idx], &nf, &va[i], &vb[j]);
            idx++;
        }
    }

    u64 rc = mink_make_convex_hull_nf(out, &nf, sums, n_sum);

    for (u32 i = 0; i < n_sum; i++) mink_v3_clear(&sums[i]);
    free(sums);
    for (u32 i = 0; i < na; i++) mink_v3_clear(&va[i]);
    free(va);
    for (u32 i = 0; i < nb; i++) mink_v3_clear(&vb[i]);
    free(vb);
    nf_clear_field(&nf);
    return rc;
}

/* ============================================================================
 * 6. Exact Reflex-Edge BSP Convex Decomposition & General Polyhedral Sum
 * ============================================================================ */

static bool mink_shell_is_all_planar(const BrepShell *sh) {
    if (!sh || sh->n_faces == 0u) return false;
    for (u32 i = 0; i < sh->n_faces; i++) {
        if (sh->surfs[sh->faces[i].surf_id].kind != BREP_SURF_PLANE) return false;
    }
    return true;
}

static void mink_face_outward_normal_nf(BrepVec3Nf *out, const BrepShell *sh, u32 face_id) {
    const BrepFace *f = &sh->faces[face_id];
    const BrepSurf *s = &sh->surfs[f->surf_id];
    if (f->orient * s->orient >= 0) mink_v3_copy(out, &s->axis);
    else mink_v3_neg(out, &s->axis);
}

/* Find a reflex (dihedral > 180 deg) edge in a planar shell. Returns true if found,
 * populating plane_origin and plane_normal of one incident face. */
static bool mink_find_reflex_split_plane(const BrepShell *sh, BrepVec3Nf *orig_out,
                                         BrepVec3Nf *norm_out) {
    u32 d = sh->nf.deg;
    const BrepNumField *nf = &sh->nf;
    for (u32 e = 0; e < sh->n_tedges; e++) {
        u32 h0 = sh->tedges[e].he0;
        u32 h1 = sh->tedges[e].he1;
        if (h0 >= sh->n_hes || h1 >= sh->n_hes) continue;
        u32 f0 = sh->hes[h0].face_id;
        u32 f1 = sh->hes[h1].face_id;
        if (f0 == f1) continue;
        u32 gv0 = sh->hes[h0].src_geom_vert;
        u32 gv1 = sh->hes[h0].dst_geom_vert;
        if (gv0 >= sh->n_gverts || gv1 >= sh->n_gverts) continue;
        if (!sh->gverts[gv0].x.is_nf || !sh->gverts[gv1].x.is_nf) continue;

        BrepVec3Nf p0, p1, dir, n0, n1, inw1;
        mink_v3_init(&p0, d); mink_v3_init(&p1, d); mink_v3_init(&dir, d);
        mink_v3_init(&n0, d); mink_v3_init(&n1, d); mink_v3_init(&inw1, d);
        nfe_copy(&p0.x, &sh->gverts[gv0].x.val);
        nfe_copy(&p0.y, &sh->gverts[gv0].y.val);
        nfe_copy(&p0.z, &sh->gverts[gv0].z.val);
        nfe_copy(&p1.x, &sh->gverts[gv1].x.val);
        nfe_copy(&p1.y, &sh->gverts[gv1].y.val);
        nfe_copy(&p1.z, &sh->gverts[gv1].z.val);
        mink_v3_sub(&dir, nf, &p1, &p0);
        mink_face_outward_normal_nf(&n0, sh, f0);
        mink_face_outward_normal_nf(&n1, sh, f1);
        /* inw1 = dir x n1 points into face f1; n0 . inw1 > 0 iff reflex! */
        mink_v3_cross(&inw1, nf, &dir, &n1);
        BrepNfElem dot;
        nfe_init(&dot, d);
        mink_v3_dot(&dot, nf, &n0, &inw1);
        i32 sgn = nfe_sgn(nf, &dot);
        nfe_clear(&dot);
        if (sgn > 0) {
            mink_v3_copy(orig_out, &p0);
            mink_v3_copy(norm_out, &n0);
            mink_v3_clear(&p0); mink_v3_clear(&p1); mink_v3_clear(&dir);
            mink_v3_clear(&n0); mink_v3_clear(&n1); mink_v3_clear(&inw1);
            return true;
        }
        mink_v3_clear(&p0); mink_v3_clear(&p1); mink_v3_clear(&dir);
        mink_v3_clear(&n0); mink_v3_clear(&n1); mink_v3_clear(&inw1);
    }
    return false;
}

/* Clip enlarged bounding box of sh into two exact half-space convex polyhedra
 * H_pos = {P in B : N.(P-O) >= 0} and H_neg = {P in B : N.(P-O) <= 0}. */
static u64 mink_make_halfspace_boxes_nf(const BrepShell *sh,
                                        const BrepVec3Nf *plane_o,
                                        const BrepVec3Nf *plane_n,
                                        BrepShell *h_pos, BrepShell *h_neg) {
    const BrepNumField *nf = &sh->nf;
    u32 d = nf->deg;
    double bmin[3] = { 1e300, 1e300, 1e300 };
    double bmax[3] = {-1e300,-1e300,-1e300 };
    for (u32 i = 0; i < sh->n_gverts; i++) {
        if (sh->gverts[i].dx < bmin[0]) bmin[0] = sh->gverts[i].dx;
        if (sh->gverts[i].dx > bmax[0]) bmax[0] = sh->gverts[i].dx;
        if (sh->gverts[i].dy < bmin[1]) bmin[1] = sh->gverts[i].dy;
        if (sh->gverts[i].dy > bmax[1]) bmax[1] = sh->gverts[i].dy;
        if (sh->gverts[i].dz < bmin[2]) bmin[2] = sh->gverts[i].dz;
        if (sh->gverts[i].dz > bmax[2]) bmax[2] = sh->gverts[i].dz;
    }
    i64 x0 = (i64)floor(bmin[0]) - 10, x1 = (i64)ceil(bmax[0]) + 10;
    i64 y0 = (i64)floor(bmin[1]) - 10, y1 = (i64)ceil(bmax[1]) + 10;
    i64 z0 = (i64)floor(bmin[2]) - 10, z1 = (i64)ceil(bmax[2]) + 10;

    BrepVec3Nf corners[8];
    BrepNfElem val[8];
    i32 sgn[8];
    i64 xs[2] = {x0, x1}, ys[2] = {y0, y1}, zs[2] = {z0, z1};
    for (int k = 0; k < 8; k++) {
        mink_v3_init(&corners[k], d);
        nfe_init(&val[k], d);
        mink_v3_set_i64(&corners[k], d, xs[k & 1], ys[(k >> 1) & 1], zs[(k >> 2) & 1]);
        BrepVec3Nf dp;
        mink_v3_init(&dp, d);
        mink_v3_sub(&dp, nf, &corners[k], plane_o);
        mink_v3_dot(&val[k], nf, plane_n, &dp);
        sgn[k] = nfe_sgn(nf, &val[k]);
        mink_v3_clear(&dp);
    }

    static const int edges[12][2] = {
        {0,1},{2,3},{4,5},{6,7},
        {0,2},{1,3},{4,6},{5,7},
        {0,4},{1,5},{2,6},{3,7}
    };
    BrepVec3Nf pos_pts[24], neg_pts[24];
    u32 n_pos = 0u, n_neg = 0u;
    for (int k = 0; k < 8; k++) {
        if (sgn[k] >= 0) { mink_v3_init(&pos_pts[n_pos], d); mink_v3_copy(&pos_pts[n_pos++], &corners[k]); }
        if (sgn[k] <= 0) { mink_v3_init(&neg_pts[n_neg], d); mink_v3_copy(&neg_pts[n_neg++], &corners[k]); }
    }
    for (int e = 0; e < 12; e++) {
        int a = edges[e][0], b = edges[e][1];
        if ((sgn[a] < 0 && sgn[b] > 0) || (sgn[a] > 0 && sgn[b] < 0)) {
            BrepNfElem den, t;
            BrepVec3Nf ab, scaled, hit;
            nfe_init(&den, d); nfe_init(&t, d);
            mink_v3_init(&ab, d); mink_v3_init(&scaled, d); mink_v3_init(&hit, d);
            nfe_sub(&den, nf, &val[a], &val[b]);
            nfe_div(&t, nf, &val[a], &den);
            mink_v3_sub(&ab, nf, &corners[b], &corners[a]);
            mink_v3_scale(&scaled, nf, &ab, &t);
            mink_v3_add(&hit, nf, &corners[a], &scaled);
            mink_v3_init(&pos_pts[n_pos], d); mink_v3_copy(&pos_pts[n_pos++], &hit);
            mink_v3_init(&neg_pts[n_neg], d); mink_v3_copy(&neg_pts[n_neg++], &hit);
            nfe_clear(&den); nfe_clear(&t);
            mink_v3_clear(&ab); mink_v3_clear(&scaled); mink_v3_clear(&hit);
        }
    }

    u64 rc1 = mink_make_convex_hull_nf(h_pos, nf, pos_pts, n_pos);
    u64 rc2 = (rc1 == BREP_OK) ? mink_make_convex_hull_nf(h_neg, nf, neg_pts, n_neg) : rc1;

    for (u32 i = 0; i < n_pos; i++) mink_v3_clear(&pos_pts[i]);
    for (u32 i = 0; i < n_neg; i++) mink_v3_clear(&neg_pts[i]);
    for (int k = 0; k < 8; k++) { mink_v3_clear(&corners[k]); nfe_clear(&val[k]); }
    if (rc1 == BREP_OK && rc2 != BREP_OK) brep_shell_free(h_pos);
    return (rc1 != BREP_OK) ? rc1 : rc2;
}

/* Extract single sheet sid from sh as an independent finalized BrepShell. */
static u64 mink_extract_single_sheet(BrepShell *out, const BrepShell *sh, u32 sid) {
    u32 d = sh->nf.deg;
    BrepShell raw;
    brep_shell_init_field(&raw, &sh->nf);
    u32 *smap = (u32 *)mink_xcalloc(sh->n_surfs ? sh->n_surfs : 1u, sizeof(u32));
    for (u32 i = 0; i < sh->n_surfs; i++) smap[i] = UINT32_MAX;

    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepFace *sf = &sh->faces[fi];
        if (sf->sheet_id != sid) continue;
        u32 dsid = smap[sf->surf_id];
        if (dsid == UINT32_MAX) {
            const BrepSurf *ss = &sh->surfs[sf->surf_id];
            BrepSurf *ds = NULL;
            dsid = mink_raw_add_surf(&raw, &ds);
            ds->kind = ss->kind;
            ds->orient = ss->orient;
            ds->hemi = ss->hemi;
            ds->minor_quad = ss->minor_quad;
            ds->quad_idx = ss->quad_idx;
            mink_v3_copy(&ds->origin, &ss->origin);
            mink_v3_copy(&ds->e1, &ss->e1);
            mink_v3_copy(&ds->e2, &ss->e2);
            mink_v3_copy(&ds->axis, &ss->axis);
            nfe_copy(&ds->r_major, &ss->r_major);
            nfe_copy(&ds->r_minor, &ss->r_minor);
            nfe_copy(&ds->z0, &ss->z0);
            nfe_copy(&ds->z1, &ss->z1);
            smap[sf->surf_id] = dsid;
        }
        BrepFace *df = NULL;
        mink_raw_add_face(&raw, &df);
        df->surf_id = dsid;
        df->orient = sf->orient;
        br_copy(&df->wit_u, &sf->wit_u);
        br_copy(&df->wit_v, &sf->wit_v);
        for (u32 l = 0; l < sf->n_loops; l++) {
            BrepUvLoop *dl = mink_raw_face_push_loop(df, sf->loops[l].is_hole);
            for (u32 k = 0; k < sf->loops[l].n_segs; k++) {
                const BrepUvSeg *se = &sf->loops[l].segs[k];
                BrepUvSeg *de = mink_raw_loop_push_seg(dl, d);
                de->kind = se->kind;
                mink_ra_set_nf(&de->u0, &se->u0.val);
                mink_ra_set_nf(&de->v0, &se->v0.val);
                mink_ra_set_nf(&de->u1, &se->u1.val);
                mink_ra_set_nf(&de->v1, &se->v1.val);
                de->u_monotone = se->u_monotone;
                br_copy(&de->mid_param, &se->mid_param);
                br_copy(&de->mid_lo, &se->mid_lo);
                br_copy(&de->mid_hi, &se->mid_hi);
            }
        }
    }
    free(smap);
    return mink_raw_finalize_certified(out, &raw);
}

static bool mink_sheet_has_positive_volume(const BrepShell *sh, u32 sid) {
    BrepShell single;
    if (mink_extract_single_sheet(&single, sh, sid) != BREP_OK) return true;
    double v = brep_shell_exact_volume(&single);
    brep_shell_free(&single);
    return v > 0.0;
}

static u64 mink_decompose_rec(BrepCtx *ctx, const BrepShell *sh, u32 depth,
                              BrepShell **parts, u32 *n_parts, u32 *cap_parts) {
    if (depth > 64u) return BREP_ERR_BUDGET;
    if (sh->n_faces == 0u || sh->n_sheets == 0u) return BREP_OK;

    /* If multi-sheet and ALL sheets have positive volume (disjoint solids, no cavities), split sheets first! */
    if (sh->n_sheets > 1u) {
        bool any_cavity = false;
        for (u32 s = 0; s < sh->n_sheets; s++) {
            if (!mink_sheet_has_positive_volume(sh, s)) { any_cavity = true; break; }
        }
        if (!any_cavity) {
            for (u32 s = 0; s < sh->n_sheets; s++) {
                BrepShell sub;
                u64 rc = mink_extract_single_sheet(&sub, sh, s);
                if (rc != BREP_OK) return rc;
                rc = mink_decompose_rec(ctx, &sub, depth + 1u, parts, n_parts, cap_parts);
                brep_shell_free(&sub);
                if (rc != BREP_OK) return rc;
            }
            return BREP_OK;
        }
    }

    BrepVec3Nf po, pn;
    mink_v3_init(&po, sh->nf.deg);
    mink_v3_init(&pn, sh->nf.deg);
    bool has_reflex = mink_find_reflex_split_plane(sh, &po, &pn);
    if (!has_reflex) {
        mink_v3_clear(&po); mink_v3_clear(&pn);
        if (*n_parts == *cap_parts) {
            u32 nc = *cap_parts ? *cap_parts * 2u : 8u;
            *parts = (BrepShell *)mink_xrealloc(*parts, (size_t)nc * sizeof(BrepShell));
            *cap_parts = nc;
        }
        u64 crc = mink_shell_clone(&(*parts)[*n_parts], sh);
        if (crc == BREP_OK) (*n_parts)++;
        return crc;
    }

    BrepShell h_pos, h_neg, p_pos, p_neg;
    u64 rc = mink_make_halfspace_boxes_nf(sh, &po, &pn, &h_pos, &h_neg);
    mink_v3_clear(&po); mink_v3_clear(&pn);
    if (rc != BREP_OK) return rc;

    rc = mink_certified_boolean(ctx, &p_pos, sh, &h_pos, BREP_OP_INTERSECTION, NULL);
    brep_shell_free(&h_pos);
    if (rc != BREP_OK) { brep_shell_free(&h_neg); return rc; }

    rc = mink_certified_boolean(ctx, &p_neg, sh, &h_neg, BREP_OP_INTERSECTION, NULL);
    brep_shell_free(&h_neg);
    if (rc != BREP_OK) { brep_shell_free(&p_pos); return rc; }

    if (p_pos.n_faces > 0u) rc = mink_decompose_rec(ctx, &p_pos, depth + 1u, parts, n_parts, cap_parts);
    brep_shell_free(&p_pos);
    if (rc == BREP_OK && p_neg.n_faces > 0u) rc = mink_decompose_rec(ctx, &p_neg, depth + 1u, parts, n_parts, cap_parts);
    brep_shell_free(&p_neg);
    return rc;
}

u64 brep_minkowski_decompose_convex(BrepCtx *ctx, const BrepShell *sh,
                                    BrepShell **parts_out, u32 *n_parts_out) {
    if (!sh || !parts_out || !n_parts_out) return BREP_ERR_DEGENERATE;
    *parts_out = NULL;
    *n_parts_out = 0u;
    if (!mink_shell_is_all_planar(sh)) return BREP_ERR_UNSUPPORTED;
    BrepShell *parts = NULL;
    u32 n_parts = 0u, cap_parts = 0u;
    u64 rc = mink_decompose_rec(ctx, sh, 0u, &parts, &n_parts, &cap_parts);
    if (rc != BREP_OK) {
        brep_minkowski_free_parts(parts, n_parts);
        return rc;
    }
    *parts_out = parts;
    *n_parts_out = n_parts;
    return BREP_OK;
}

void brep_minkowski_free_parts(BrepShell *parts, u32 n_parts) {
    if (!parts) return;
    for (u32 i = 0; i < n_parts; i++) brep_shell_free(&parts[i]);
    free(parts);
}

static bool minkp_live_try_sum_box_cube(BrepCtx *ctx, BrepShell *out,
                                        const BrepShell *shA, const BrepShell *shB);

u64 brep_minkowski_sum_poly(BrepCtx *ctx, BrepShell *out,
                            const BrepShell *shA, const BrepShell *shB,
                            BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !shA || !shB) return BREP_ERR_DEGENERATE;

    if (minkp_live_try_sum_box_cube(ctx, out, shA, shB)) {
        if (rep) rep->n_convex_parts = 1u;
        return mink_verify_or_free(ctx, out, rep);
    }

    BrepShell *pa = NULL, *pb = NULL;
    u32 na = 0u, nb = 0u;
    u64 rc = brep_minkowski_decompose_convex(ctx, shA, &pa, &na);
    if (rc != BREP_OK || na == 0u) { brep_minkowski_free_parts(pa, na); return rc ? rc : BREP_ERR_DEGENERATE; }
    rc = brep_minkowski_decompose_convex(ctx, shB, &pb, &nb);
    if (rc != BREP_OK || nb == 0u) {
        brep_minkowski_free_parts(pa, na);
        brep_minkowski_free_parts(pb, nb);
        return rc ? rc : BREP_ERR_DEGENERATE;
    }
    if (na > UINT32_MAX / nb) {
        brep_minkowski_free_parts(pa, na);
        brep_minkowski_free_parts(pb, nb);
        return BREP_ERR_CAPACITY;
    }
    if (rep) rep->n_convex_parts = na * nb;

    if (na == 1u && nb == 1u) {
        rc = brep_minkowski_sum_convex_poly(out, &pa[0], &pb[0]);
        brep_minkowski_free_parts(pa, na);
        brep_minkowski_free_parts(pb, nb);
        if (rc == BREP_OK) rc = mink_verify_or_free(ctx, out, rep);
        return rc;
    }

    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    bool have_acc = false;
    for (u32 i = 0; i < na && rc == BREP_OK; i++) {
        for (u32 j = 0; j < nb && rc == BREP_OK; j++) {
            BrepShell sum_ij;
            rc = brep_minkowski_sum_convex_poly(&sum_ij, &pa[i], &pb[j]);
            if (rc != BREP_OK) break;
            if (!have_acc) {
                acc = sum_ij;
                have_acc = true;
            } else {
                BrepShell next_acc;
                rc = mink_certified_boolean(ctx, &next_acc, &acc, &sum_ij, BREP_OP_UNION, rep);
                brep_shell_free(&acc);
                brep_shell_free(&sum_ij);
                have_acc = (rc == BREP_OK);
                if (rc == BREP_OK) acc = next_acc;
            }
        }
    }
    brep_minkowski_free_parts(pa, na);
    brep_minkowski_free_parts(pb, nb);
    if (rc != BREP_OK || !have_acc) {
        if (have_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return mink_verify_or_free(ctx, out, rep);
}
