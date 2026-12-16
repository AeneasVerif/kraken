/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Native Linear Array, Arbitrary-Plane Householder Mirror (det = -1), and
 * ISO 10303-214 AP214 STEP Root Export Helper (included by brep_profiles.c).
 */

/* ============================================================================
 * 1. Certified Shell Combine Helper (Shared by LinearArray & Mirror)
 * ============================================================================ */

static u64 prof_combine_shells(BrepCtx *ctx, BrepShell *out,
                               const BrepShell *a, const BrepShell *b,
                               u64 flags) {
    bool use_union = false;
    if (flags == BREP_ARRAY_ASSEMBLE_ONLY) {
        use_union = false;
    } else if (flags == BREP_ARRAY_FORCE_UNION) {
        use_union = true;
    } else {
        /* BREP_ARRAY_AUTO_UNION: fast assemble iff AABBs strictly disjoint! */
        use_union = (brep_ivbox3_overlaps(&a->bbox, &b->bbox) != 0ULL);
    }

    if (!use_union) {
        u64 rc = brep_shell_assemble(out, a, b);
        if (rc != BREP_OK) brep_shell_free(out);
        return rc;
    }

    BrepCtx local_ctx;
    BrepCtx *use_ctx = ctx;
    if (!use_ctx) {
        brep_ctx_init(&local_ctx, 0ULL);
        use_ctx = &local_ctx;
    }

    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(use_ctx, out, &wit, a, b, BREP_OP_UNION);
    if (rc != BREP_OK) {
        brep_witness_free(&wit);
        brep_shell_free(out);
        return rc;
    }

    BrepCertReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 crc = brep_cert_check(use_ctx, &rep, &wit, out, a, b);
    brep_witness_free(&wit);
    if (crc != BREP_OK) {
        brep_shell_free(out);
        return crc;
    }
    return BREP_OK;
}

static u32 prof_encode_array_tag(u32 base_tag, u32 idx) {
    if (base_tag == 0u) return idx;
    return ((base_tag & 0xFFFFu) << 16) | (idx & 0xFFFFu);
}

/* ============================================================================
 * 2. Native `GroupLinearArray`
 * ============================================================================ */

u64 brep_make_linear_array_nf(BrepCtx *ctx,
                              BrepShell *out,
                              const BrepShell *src,
                              u32 count,
                              const BrepVec3Nf *step,
                              u64 flags) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !src || !step || count == 0u || src->n_faces == 0u) {
        return BREP_ERR_DEGENERATE;
    }
    const BrepNumField *nf = &src->nf;
    u32 d = nf->deg;

    if (count > 1u && nfe_is_zero(&step->x) && nfe_is_zero(&step->y) && nfe_is_zero(&step->z)) {
        return BREP_ERR_DEGENERATE;
    }

    BrepNfElem id_rot[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&id_rot[i][j], d);
            nfe_set_i64(&id_rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    }

    BrepVec3Nf t_vec;
    prof_v3_init(&t_vec, d);
    BrepNfElem k_elem;
    nfe_init(&k_elem, d);

    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    u64 rc = brep_shell_transform_field(&acc, src, nf, id_rot, &t_vec);
    if (rc != BREP_OK) {
        brep_shell_free(&acc);
    } else {
        for (u32 fi = 0; fi < acc.n_faces; fi++) {
            acc.faces[fi].user_tag = prof_encode_array_tag(src->faces[fi].user_tag, 0u);
        }
    }

    for (u32 k = 1u; k < count && rc == BREP_OK; k++) {
        nfe_set_i64(&k_elem, d, (i64)k, 1);
        prof_v3_scale(&t_vec, nf, step, &k_elem);

        BrepShell copy_k;
        memset(&copy_k, 0, sizeof(copy_k));
        rc = brep_shell_transform_field(&copy_k, src, nf, id_rot, &t_vec);
        if (rc != BREP_OK) {
            brep_shell_free(&copy_k);
            brep_shell_free(&acc);
            break;
        }

        for (u32 fi = 0; fi < copy_k.n_faces; fi++) {
            copy_k.faces[fi].user_tag = prof_encode_array_tag(src->faces[fi].user_tag, k);
        }

        BrepShell next;
        memset(&next, 0, sizeof(next));
        rc = prof_combine_shells(ctx, &next, &acc, &copy_k, flags);
        brep_shell_free(&copy_k);
        brep_shell_free(&acc);
        if (rc == BREP_OK) {
            acc = next;
        } else {
            brep_shell_free(&next);
        }
    }

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&id_rot[i][j]);
    prof_v3_clear(&t_vec);
    nfe_clear(&k_elem);

    if (rc != BREP_OK) {
        return rc;
    }
    *out = acc;
    return BREP_OK;
}

u64 brep_make_linear_array_rat(BrepCtx *ctx,
                               BrepShell *out,
                               const BrepShell *src,
                               u32 count,
                               const BrepBigRat step[3],
                               u64 flags) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !src || !step || count == 0u || src->n_faces == 0u) {
        return BREP_ERR_DEGENERATE;
    }
    BrepVec3Nf step_nf;
    prof_v3_init(&step_nf, src->nf.deg);
    prof_v3_set_rat(&step_nf, src->nf.deg, step);
    u64 rc = brep_make_linear_array_nf(ctx, out, src, count, &step_nf, flags);
    prof_v3_clear(&step_nf);
    return rc;
}

/* ============================================================================
 * 3. Exact Mirror Polynomial & RealAlg Transforms (Map 1 & Map 2)
 * ============================================================================ */

/* Map 1 (1D): Q(x') = P(1 - x') */
static void prof_p1_mirror_1_minus_x(BrepPoly1 *out, const BrepNumField *nf, const BrepPoly1 *p) {
    u32 d = nf->deg;
    prof_p1_init(out);
    if (p->deg < 0) return;

    BrepPoly1 base, pow_k, acc;
    prof_p1_init(&base); prof_p1_init(&pow_k); prof_p1_init(&acc);
    prof_p1_ensure(&base, 1, d);
    base.deg = 1;
    nfe_set_i64(&base.c[0], d, 1, 1);
    nfe_set_i64(&base.c[1], d, -1, 1);

    prof_p1_ensure(&pow_k, 0, d);
    pow_k.deg = 0;
    nfe_set_i64(&pow_k.c[0], d, 1, 1);

    prof_p1_ensure(&acc, p->deg, d);
    acc.deg = p->deg;

    BrepNfElem t;
    nfe_init(&t, d);
    for (i32 k = 0; k <= p->deg; k++) {
        if (!nfe_is_zero(&p->c[k])) {
            for (i32 m = 0; m <= pow_k.deg; m++) {
                if (nfe_is_zero(&pow_k.c[m])) continue;
                nfe_mul(&t, nf, &p->c[k], &pow_k.c[m]);
                nfe_add(&acc.c[m], nf, &acc.c[m], &t);
            }
        }
        if (k < p->deg) {
            prof_p1_mul(&pow_k, nf, &pow_k, &base);
        }
    }
    prof_p1_norm(&acc);
    prof_p1_copy(out, &acc, d);

    nfe_clear(&t);
    prof_p1_clear(&base); prof_p1_clear(&pow_k); prof_p1_clear(&acc);
}

/* Map 2 (1D): Q(u') = (1 + u')^n * P((1 - u') / (1 + u')) for explicit degree n >= p->deg! */
static void prof_p1_mirror_mobius_deg(BrepPoly1 *out, const BrepNumField *nf,
                                      const BrepPoly1 *p, i32 n_homog) {
    u32 d = nf->deg;
    prof_p1_init(out);
    if (p->deg < 0 || n_homog < p->deg || n_homog > BREP_POLY1_MAX_DEG) return;

    BrepPoly1 *am = (BrepPoly1 *)prof_xcalloc((size_t)(n_homog + 1), sizeof(BrepPoly1));
    BrepPoly1 *ap = (BrepPoly1 *)prof_xcalloc((size_t)(n_homog + 1), sizeof(BrepPoly1));
    for (i32 k = 0; k <= n_homog; k++) { prof_p1_init(&am[k]); prof_p1_init(&ap[k]); }

    BrepPoly1 f_m, f_p;
    prof_p1_init(&f_m); prof_p1_init(&f_p);
    prof_p1_ensure(&f_m, 1, d); f_m.deg = 1;
    nfe_set_i64(&f_m.c[0], d, 1, 1); nfe_set_i64(&f_m.c[1], d, -1, 1);
    prof_p1_ensure(&f_p, 1, d); f_p.deg = 1;
    nfe_set_i64(&f_p.c[0], d, 1, 1); nfe_set_i64(&f_p.c[1], d, 1, 1);

    prof_p1_ensure(&am[0], 0, d); am[0].deg = 0; nfe_set_i64(&am[0].c[0], d, 1, 1);
    prof_p1_ensure(&ap[0], 0, d); ap[0].deg = 0; nfe_set_i64(&ap[0].c[0], d, 1, 1);
    for (i32 k = 1; k <= n_homog; k++) {
        prof_p1_mul(&am[k], nf, &am[k - 1], &f_m);
        prof_p1_mul(&ap[k], nf, &ap[k - 1], &f_p);
    }

    BrepPoly1 acc, prod;
    prof_p1_init(&acc); prof_p1_init(&prod);
    prof_p1_ensure(&acc, n_homog, d);
    acc.deg = n_homog;
    BrepNfElem t;
    nfe_init(&t, d);

    for (i32 k = 0; k <= p->deg; k++) {
        if (nfe_is_zero(&p->c[k])) continue;
        prof_p1_mul(&prod, nf, &am[k], &ap[n_homog - k]);
        for (i32 m = 0; m <= prod.deg; m++) {
            if (nfe_is_zero(&prod.c[m])) continue;
            nfe_mul(&t, nf, &p->c[k], &prod.c[m]);
            nfe_add(&acc.c[m], nf, &acc.c[m], &t);
        }
    }
    prof_p1_norm(&acc);
    prof_p1_copy(out, &acc, d);

    nfe_clear(&t);
    prof_p1_clear(&acc); prof_p1_clear(&prod);
    prof_p1_clear(&f_m); prof_p1_clear(&f_p);
    for (i32 k = 0; k <= n_homog; k++) { prof_p1_clear(&am[k]); prof_p1_clear(&ap[k]); }
    free(am); free(ap);
}

/* Map 1 (2D): G'(u', v') = G(u', 1 - v') */
static void prof_p2_mirror_v_1_minus(BrepPoly2 *out, const BrepNumField *nf, const BrepPoly2 *g) {
    u32 d = nf->deg;
    prof_p2_init(out);
    if (g->deg_u < 0 || g->deg_v < 0) return;
    prof_p2_ensure(out, g->deg_u, g->deg_v, d);

    BrepPoly1 slice, res;
    prof_p1_init(&slice); prof_p1_init(&res);
    for (i32 i = 0; i <= g->deg_u; i++) {
        prof_p1_ensure(&slice, g->deg_v, d);
        slice.deg = g->deg_v;
        for (i32 j = 0; j <= g->deg_v; j++) nfe_copy(&slice.c[j], &g->c[i][j]);
        prof_p1_norm(&slice);
        prof_p1_mirror_1_minus_x(&res, nf, &slice);
        for (i32 j = 0; j <= res.deg && j <= BREP_POLY2_MAX_V; j++) {
            nfe_copy(&out->c[i][j], &res.c[j]);
        }
        prof_p1_clear(&res);
    }
    prof_p1_clear(&slice);
    prof_p2_norm(out);
}

/* Map 2 (2D): G'(u', v') = (1 + u')^(deg_u) * G((1 - u') / (1 + u'), v') */
static void prof_p2_mirror_u_mobius(BrepPoly2 *out, const BrepNumField *nf, const BrepPoly2 *g) {
    u32 d = nf->deg;
    prof_p2_init(out);
    if (g->deg_u < 0 || g->deg_v < 0) return;
    i32 nu = g->deg_u;
    prof_p2_ensure(out, nu, g->deg_v, d);

    BrepPoly1 slice, res;
    prof_p1_init(&slice); prof_p1_init(&res);
    for (i32 j = 0; j <= g->deg_v; j++) {
        prof_p1_ensure(&slice, nu, d);
        slice.deg = nu;
        for (i32 i = 0; i <= nu; i++) nfe_copy(&slice.c[i], &g->c[i][j]);
        prof_p1_norm(&slice);
        prof_p1_mirror_mobius_deg(&res, nf, &slice, nu);
        for (i32 i = 0; i <= res.deg && i <= BREP_POLY2_MAX_U; i++) {
            nfe_copy(&out->c[i][j], &res.c[i]);
        }
        prof_p1_clear(&res);
    }
    prof_p1_clear(&slice);
    prof_p2_norm(out);
}

static void prof_br_mobius(BrepBigRat *out, const BrepBigRat *q) {
    BrepBigRat one, num, den;
    br_init(&one); br_init(&num); br_init(&den);
    br_set_i64(&one, 1, 1);
    br_sub(&num, &one, q);
    br_add(&den, &one, q);
    br_div(out, &num, &den);
    br_clear(&one); br_clear(&num); br_clear(&den);
}

static void prof_nfe_mobius(BrepNfElem *out, const BrepNumField *nf, const BrepNfElem *u) {
    u32 d = nf->deg;
    BrepNfElem one, num, den;
    nfe_init(&one, d); nfe_init(&num, d); nfe_init(&den, d);
    nfe_set_i64(&one, d, 1, 1);
    nfe_sub(&num, nf, &one, u);
    nfe_add(&den, nf, &one, u);
    nfe_div(out, nf, &num, &den);
    nfe_clear(&one); nfe_clear(&num); nfe_clear(&den);
}

/* Transform BrepRealAlg under x' = 1 - x */
static void prof_ra_mirror_1_minus(BrepRealAlg *dst, const BrepNumField *nf, const BrepRealAlg *src) {
    u32 d = nf->deg;
    BrepBigRat one; br_init(&one); br_set_i64(&one, 1, 1);
    BrepNfElem none; nfe_init(&none, d); nfe_set_i64(&none, d, 1, 1);

    dst->is_nf = src->is_nf;
    nfe_sub(&dst->val, nf, &none, &src->val);
    br_sub(&dst->lo, &one, &src->hi);
    br_sub(&dst->hi, &one, &src->lo);
    dst->sgn_lo = src->sgn_hi;
    dst->sgn_hi = src->sgn_lo;

    if (!src->is_nf && src->poly) {
        if (!dst->poly) {
            dst->poly = (BrepPoly1 *)prof_xcalloc(1, sizeof(BrepPoly1));
            prof_p1_init(dst->poly);
        } else {
            prof_p1_clear(dst->poly);
        }
        prof_p1_mirror_1_minus_x(dst->poly, nf, src->poly);
    } else if (dst->poly) {
        prof_p1_clear(dst->poly);
        free(dst->poly);
        dst->poly = NULL;
    }

    br_clear(&one);
    nfe_clear(&none);
}

/* Transform BrepRealAlg under u' = (1 - u) / (1 + u) */
static void prof_ra_mirror_mobius(BrepRealAlg *dst, const BrepNumField *nf, const BrepRealAlg *src) {
    dst->is_nf = src->is_nf;
    if (src->is_nf) {
        prof_nfe_mobius(&dst->val, nf, &src->val);
        br_set_i64(&dst->lo, 0, 1);
        br_set_i64(&dst->hi, 0, 1);
        dst->sgn_lo = 0;
        dst->sgn_hi = 0;
        if (dst->poly) {
            prof_p1_clear(dst->poly);
            free(dst->poly);
            dst->poly = NULL;
        }
        return;
    }
    nfe_set_i64(&dst->val, nf->deg, 0, 1);
    prof_br_mobius(&dst->lo, &src->hi);
    prof_br_mobius(&dst->hi, &src->lo);
    dst->sgn_lo = src->sgn_hi;
    dst->sgn_hi = src->sgn_lo;

    if (src->poly) {
        if (!dst->poly) {
            dst->poly = (BrepPoly1 *)prof_xcalloc(1, sizeof(BrepPoly1));
            prof_p1_init(dst->poly);
        } else {
            prof_p1_clear(dst->poly);
        }
        prof_p1_mirror_mobius_deg(dst->poly, nf, src->poly, src->poly->deg);
    } else if (dst->poly) {
        prof_p1_clear(dst->poly);
        free(dst->poly);
        dst->poly = NULL;
    }
}

static bool prof_ra_equal_approx_or_exact(const BrepNumField *nf,
                                          const BrepRealAlg *a, const BrepRealAlg *b) {
    if (a->is_nf && b->is_nf) {
        return prof_nfe_cmp(nf, &a->val, &b->val) == 0;
    }
    if (br_cmp(&a->hi, &b->lo) < 0 || br_cmp(&b->hi, &a->lo) < 0) return false;
    return fabs(prof_ra_to_double(nf, a) - prof_ra_to_double(nf, b)) < 1e-13;
}

/* ============================================================================
 * 4. Native `GroupMirror` Across Arbitrary Plane (det = -1)
 * ============================================================================ */

u64 brep_make_mirror_plane_nf(BrepCtx *ctx,
                              BrepShell *out,
                              const BrepShell *src,
                              const BrepVec3Nf *plane_pt,
                              const BrepVec3Nf *plane_n,
                              bool include_original,
                              u64 flags) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !src || !plane_pt || !plane_n || src->n_faces == 0u) {
        return BREP_ERR_DEGENERATE;
    }
    const BrepNumField *nf = &src->nf;
    u32 d = nf->deg;

    /* 1. Compute Householder reflection M = I - 2 n n^T / |n|^2, T = 2 (n.P0) / |n|^2 * n */
    BrepNfElem n2, two, two_over_n2, n_dot_p0, t_scale, prod;
    nfe_init(&n2, d); nfe_init(&two, d); nfe_init(&two_over_n2, d);
    nfe_init(&n_dot_p0, d); nfe_init(&t_scale, d); nfe_init(&prod, d);
    nfe_set_i64(&two, d, 2, 1);

    prof_v3_dot(&n2, nf, plane_n, plane_n);
    if (nfe_sgn(nf, &n2) <= 0) {
        nfe_clear(&n2); nfe_clear(&two); nfe_clear(&two_over_n2);
        nfe_clear(&n_dot_p0); nfe_clear(&t_scale); nfe_clear(&prod);
        return BREP_ERR_DEGENERATE;
    }
    nfe_div(&two_over_n2, nf, &two, &n2);
    prof_v3_dot(&n_dot_p0, nf, plane_n, plane_pt);
    nfe_mul(&t_scale, nf, &two_over_n2, &n_dot_p0);

    const BrepNfElem *nc[3] = { &plane_n->x, &plane_n->y, &plane_n->z };
    BrepNfElem M[3][3];
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            nfe_init(&M[i][j], d);
            BrepNfElem delta, term;
            nfe_init(&delta, d); nfe_init(&term, d);
            nfe_set_i64(&delta, d, (i == j) ? 1 : 0, 1);
            nfe_mul(&prod, nf, nc[i], nc[j]);
            nfe_mul(&term, nf, &two_over_n2, &prod);
            nfe_sub(&M[i][j], nf, &delta, &term);
            nfe_clear(&delta); nfe_clear(&term);
        }
    }
    BrepVec3Nf T;
    prof_v3_init(&T, d);
    prof_v3_scale(&T, nf, plane_n, &t_scale);

    nfe_clear(&n2); nfe_clear(&two); nfe_clear(&two_over_n2);
    nfe_clear(&n_dot_p0); nfe_clear(&t_scale); nfe_clear(&prod);

    /* 2. Build reflected raw shell with strictly right-handed frames & exact UV maps! */
    BrepShell raw;
    brep_shell_init_field(&raw, nf);

    for (u32 si = 0; si < src->n_surfs; si++) {
        const BrepSurf *ss = &src->surfs[si];
        BrepSurf *ds = NULL;
        prof_shell_add_surf(&raw, &ds);
        ds->kind = ss->kind;
        ds->orient = ss->orient; /* Preserved! Outward normal transforms via M! */
        ds->hemi = ss->hemi;
        ds->minor_quad = ss->minor_quad;
        ds->quad_idx = ss->quad_idx;
        nfe_copy(&ds->r_major, &ss->r_major);
        nfe_copy(&ds->r_minor, &ss->r_minor);
        nfe_copy(&ds->z0, &ss->z0);
        nfe_copy(&ds->z1, &ss->z1);

        BrepVec3Nf mo, me1, me2, ma;
        prof_v3_init(&mo, d); prof_v3_init(&me1, d);
        prof_v3_init(&me2, d); prof_v3_init(&ma, d);
        prof_mat3_mul_v3(&mo, nf, M, &ss->origin);
        prof_v3_add(&mo, nf, &mo, &T);
        prof_mat3_mul_v3(&me1, nf, M, &ss->e1);
        prof_mat3_mul_v3(&me2, nf, M, &ss->e2);
        prof_mat3_mul_v3(&ma, nf, M, &ss->axis);

        if (ss->kind == BREP_SURF_PLANE) {
            /* Map 1 (u', v') = (u, 1 - v): O' = M*O + T + M*e2, E1 = M*e1, E2 = -M*e2, A = M*a */
            prof_v3_add(&ds->origin, nf, &mo, &me2);
            prof_v3_copy(&ds->e1, &me1);
            prof_v3_neg(&ds->e2, &me2);
            prof_v3_copy(&ds->axis, &ma);
        } else if (ss->kind == BREP_SURF_CYLINDER || ss->kind == BREP_SURF_HYPERBOLOID) {
            /* Map 1 (u', v') = (u, 1 - v): O' = M*O + T, E1 = M*e1, E2 = M*e2, A = -M*a,
             * z0' = -z1, z1' = -z0 (+ r_minor' = -r_minor for HYPERBOLOID) */
            prof_v3_copy(&ds->origin, &mo);
            prof_v3_copy(&ds->e1, &me1);
            prof_v3_copy(&ds->e2, &me2);
            prof_v3_neg(&ds->axis, &ma);
            nfe_neg(&ds->z0, &ss->z1);
            nfe_neg(&ds->z1, &ss->z0);
            if (ss->kind == BREP_SURF_HYPERBOLOID) {
                nfe_neg(&ds->r_minor, &ss->r_minor);
            }
        } else {
            /* CONE, SPHERE, TORUS — Map 2 (u', v') = ((1-u)/(1+u), v):
             * O' = M*O + T, E1 = M*e2, E2 = M*e1, A = M*a */
            prof_v3_copy(&ds->origin, &mo);
            prof_v3_copy(&ds->e1, &me2);
            prof_v3_copy(&ds->e2, &me1);
            prof_v3_copy(&ds->axis, &ma);
        }

        prof_v3_clear(&mo); prof_v3_clear(&me1);
        prof_v3_clear(&me2); prof_v3_clear(&ma);
    }

    bool build_ok = true;
    BrepBigRat br_one; br_init(&br_one); br_set_i64(&br_one, 1, 1);

    for (u32 fi = 0; fi < src->n_faces && build_ok; fi++) {
        const BrepFace *sf = &src->faces[fi];
        const BrepSurf *ss = &src->surfs[sf->surf_id];
        bool use_mobius = (ss->kind == BREP_SURF_CONE ||
                           ss->kind == BREP_SURF_SPHERE ||
                           ss->kind == BREP_SURF_TORUS);

        BrepFace *df = NULL;
        prof_shell_add_face(&raw, &df);
        df->surf_id = sf->surf_id;
        df->orient = sf->orient; /* Preserved! */
        df->user_face_entity = sf->user_face_entity;
        df->user_color = sf->user_color;
        df->user_tag = sf->user_tag;

        if (!use_mobius) {
            br_copy(&df->wit_u, &sf->wit_u);
            br_sub(&df->wit_v, &br_one, &sf->wit_v);
        } else {
            prof_br_mobius(&df->wit_u, &sf->wit_u);
            br_copy(&df->wit_v, &sf->wit_v);
        }

        /* Transform every loop & REVERSE segment order + swap (u0,v0)<->(u1,v1) to restore CCW/CW! */
        for (u32 li = 0; li < sf->n_loops && build_ok; li++) {
            const BrepUvLoop *sl = &sf->loops[li];
            BrepUvLoop *dl = prof_face_push_loop(df, sl->is_hole);
            u32 ns = sl->n_segs;
            for (u32 step = 0; step < ns && build_ok; step++) {
                const BrepUvSeg *se = &sl->segs[ns - 1u - step];
                BrepUvSeg *de = prof_uvloop_push(dl, d);
                de->kind = se->kind;
                de->u_monotone = se->u_monotone;
                de->alg_branch_rank = -1;

                /* Note: reversed segment starts at transformed (u1, v1) and ends at transformed (u0, v0)! */
                if (!use_mobius) {
                    /* Map 1: (u', v') = (u, 1 - v) */
                    prof_ra_copy(&de->u0, &se->u1, d);
                    prof_ra_mirror_1_minus(&de->v0, nf, &se->v1);
                    prof_ra_copy(&de->u1, &se->u0, d);
                    prof_ra_mirror_1_minus(&de->v1, nf, &se->v0);
                    if (se->curve_g) {
                        de->curve_g = (BrepPoly2 *)prof_xcalloc(1, sizeof(BrepPoly2));
                        prof_p2_mirror_v_1_minus(de->curve_g, nf, se->curve_g);
                    }
                    if (se->kind == BREP_UV_SEG_ALG) {
                        if (se->u_monotone) {
                            br_copy(&de->mid_param, &se->mid_param);
                            prof_ra_mirror_1_minus(&de->mid_val, nf, &se->mid_val);
                            br_sub(&de->mid_lo, &br_one, &se->mid_hi);
                            br_sub(&de->mid_hi, &br_one, &se->mid_lo);
                        } else {
                            br_sub(&de->mid_param, &br_one, &se->mid_param);
                            prof_ra_copy(&de->mid_val, &se->mid_val, d);
                            br_copy(&de->mid_lo, &se->mid_lo);
                            br_copy(&de->mid_hi, &se->mid_hi);
                        }
                    }
                } else {
                    /* Map 2: (u', v') = ((1 - u)/(1 + u), v) */
                    prof_ra_mirror_mobius(&de->u0, nf, &se->u1);
                    prof_ra_copy(&de->v0, &se->v1, d);
                    prof_ra_mirror_mobius(&de->u1, nf, &se->u0);
                    prof_ra_copy(&de->v1, &se->v0, d);

                    if (se->kind == BREP_UV_SEG_LINE) {
                        bool horiz = prof_ra_equal_approx_or_exact(nf, &se->v0, &se->v1);
                        bool vert  = prof_ra_equal_approx_or_exact(nf, &se->u0, &se->u1);
                        if (!horiz && !vert) {
                            /* Diagonal LINE on CONE/SPHERE/TORUS -> exact deg-(1,1) BREP_UV_SEG_ALG! */
                            BrepPoly2 lin;
                            prof_p2_init(&lin);
                            if (se->curve_g && se->curve_g->deg_u >= 0 && se->curve_g->deg_v >= 0) {
                                prof_p2_copy(&lin, se->curve_g, d);
                            } else if (se->u0.is_nf && se->v0.is_nf && se->u1.is_nf && se->v1.is_nf) {
                                /* (v0 - v1)*u + (u1 - u0)*v + (u0*v1 - u1*v0) = 0 */
                                BrepNfElem c10, c01, c00, p1, p2;
                                nfe_init(&c10, d); nfe_init(&c01, d); nfe_init(&c00, d);
                                nfe_init(&p1, d);  nfe_init(&p2, d);
                                nfe_sub(&c10, nf, &se->v0.val, &se->v1.val);
                                nfe_sub(&c01, nf, &se->u1.val, &se->u0.val);
                                nfe_mul(&p1, nf, &se->u0.val, &se->v1.val);
                                nfe_mul(&p2, nf, &se->u1.val, &se->v0.val);
                                nfe_sub(&c00, nf, &p1, &p2);
                                prof_p2_ensure(&lin, 1, 1, d);
                                nfe_copy(&lin.c[1][0], &c10);
                                nfe_copy(&lin.c[0][1], &c01);
                                nfe_copy(&lin.c[0][0], &c00);
                                prof_p2_norm(&lin);
                                nfe_clear(&c10); nfe_clear(&c01); nfe_clear(&c00);
                                nfe_clear(&p1);  nfe_clear(&p2);
                            } else {
                                build_ok = false;
                            }
                            if (build_ok) {
                                de->kind = BREP_UV_SEG_ALG;
                                de->u_monotone = true;
                                de->curve_g = (BrepPoly2 *)prof_xcalloc(1, sizeof(BrepPoly2));
                                prof_p2_mirror_u_mobius(de->curve_g, nf, &lin);

                                /* Exact rational midpoint strictly between u0' and u1' */
                                i32 ucmp = (de->u0.is_nf && de->u1.is_nf)
                                         ? prof_nfe_cmp(nf, &de->u0.val, &de->u1.val)
                                         : ((prof_ra_to_double(nf, &de->u0) < prof_ra_to_double(nf, &de->u1)) ? -1 : 1);
                                if (de->u0.is_nf && de->u1.is_nf) {
                                    const BrepNfElem *ul = (ucmp < 0) ? &de->u0.val : &de->u1.val;
                                    const BrepNfElem *uh = (ucmp < 0) ? &de->u1.val : &de->u0.val;
                                    build_ok = prof_nf_rat_between(&de->mid_param, nf, ul, uh);
                                } else {
                                    double um = 0.5 * (prof_ra_to_double(nf, &de->u0) + prof_ra_to_double(nf, &de->u1));
                                    br_snap_from_double(&de->mid_param, um, 65536LL, 1e-9);
                                }
                                if (build_ok) {
                                    /* Solve linear G'(mid_param, v') = 0 for exact mid_val! */
                                    BrepPoly1 fv;
                                    prof_p2_eval_u_rat(&fv, nf, de->curve_g, &de->mid_param);
                                    if (fv.deg == 1 && !nfe_is_zero(&fv.c[1])) {
                                        BrepNfElem vm; nfe_init(&vm, d);
                                        nfe_div(&vm, nf, &fv.c[0], &fv.c[1]);
                                        nfe_neg(&vm, &vm);
                                        prof_ra_set_nf(&de->mid_val, &vm);
                                        double vmd = nfe_to_double(nf, &vm);
                                        br_set_double_exact(&de->mid_lo, vmd);
                                        br_set_double_exact(&de->mid_hi, vmd);
                                        nfe_clear(&vm);
                                    } else {
                                        build_ok = false;
                                    }
                                    prof_p1_clear(&fv);
                                }
                            }
                            prof_p2_clear(&lin);
                        } else if (se->curve_g) {
                            /* Preserve & transform exact implicit equation (e.g. irrational latitude P(v)=0
                             * or meridian P(u)=0 on CONE/SPHERE/TORUS!) so downstream uv_arrange_face
                             * retains the exact trim curve after Mirror(det=-1)! */
                            de->curve_g = (BrepPoly2 *)prof_xcalloc(1, sizeof(BrepPoly2));
                            prof_p2_mirror_u_mobius(de->curve_g, nf, se->curve_g);
                        } else if (horiz) {
                            const BrepPoly1 *vp = (!de->v0.is_nf && de->v0.poly) ? de->v0.poly
                                                : ((!de->v1.is_nf && de->v1.poly) ? de->v1.poly : NULL);
                            if (vp && vp->deg >= 1 && vp->deg <= BREP_POLY2_MAX_V) {
                                de->curve_g = (BrepPoly2 *)prof_xcalloc(1, sizeof(BrepPoly2));
                                prof_p2_init(de->curve_g);
                                prof_p2_ensure(de->curve_g, 0, vp->deg, d);
                                for (i32 pk = 0; pk <= vp->deg; pk++) {
                                    nfe_copy(&de->curve_g->c[0][pk], &vp->c[pk]);
                                }
                                prof_p2_norm(de->curve_g);
                            }
                        }
                    } else if (se->kind == BREP_UV_SEG_ALG) {
                        if (se->curve_g) {
                            de->curve_g = (BrepPoly2 *)prof_xcalloc(1, sizeof(BrepPoly2));
                            prof_p2_mirror_u_mobius(de->curve_g, nf, se->curve_g);
                        }
                        if (se->u_monotone) {
                            prof_br_mobius(&de->mid_param, &se->mid_param);
                            prof_ra_copy(&de->mid_val, &se->mid_val, d);
                            br_copy(&de->mid_lo, &se->mid_lo);
                            br_copy(&de->mid_hi, &se->mid_hi);
                        } else {
                            br_copy(&de->mid_param, &se->mid_param);
                            prof_ra_mirror_mobius(&de->mid_val, nf, &se->mid_val);
                            prof_br_mobius(&de->mid_lo, &se->mid_hi);
                            prof_br_mobius(&de->mid_hi, &se->mid_lo);
                        }
                    }
                }
            }
        }
    }

    br_clear(&br_one);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&M[i][j]);
    prof_v3_clear(&T);

    if (!build_ok) {
        brep_shell_free(&raw);
        return BREP_ERR_DEGENERATE;
    }

    BrepShell mirrored;
    memset(&mirrored, 0, sizeof(mirrored));
    u64 rc = prof_certify_raw_shell(&mirrored, &raw, NULL, NULL);
    if (rc != BREP_OK) return rc;

    if (!include_original) {
        *out = mirrored;
        return BREP_OK;
    }

    rc = prof_combine_shells(ctx, out, src, &mirrored, flags);
    brep_shell_free(&mirrored);
    return rc;
}

u64 brep_make_mirror_plane_rat(BrepCtx *ctx,
                               BrepShell *out,
                               const BrepShell *src,
                               const BrepBigRat plane_pt[3],
                               const BrepBigRat plane_n[3],
                               bool include_original,
                               u64 flags) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !src || !plane_pt || !plane_n || src->n_faces == 0u) {
        return BREP_ERR_DEGENERATE;
    }
    u32 d = src->nf.deg;
    BrepVec3Nf pt_nf, n_nf;
    prof_v3_init(&pt_nf, d);
    prof_v3_init(&n_nf, d);
    prof_v3_set_rat(&pt_nf, d, plane_pt);
    prof_v3_set_rat(&n_nf, d, plane_n);
    u64 rc = brep_make_mirror_plane_nf(ctx, out, src, &pt_nf, &n_nf, include_original, flags);
    prof_v3_clear(&pt_nf);
    prof_v3_clear(&n_nf);
    return rc;
}

/* ============================================================================
 * 5. ISO 10303-214/242 STEP Root Export Helper
 *    (brep_export_step_ap214 moved to brep_exact_core.c; brep_export_step_ap242
 *     lives here and emits AP242 MIM LF Ed.1 with canonical ASCII-sorted units.)
 * ============================================================================ */

u64 brep_export_step_ap242(const BrepShell *sh,
                           const char *path,
                           const char *product_name) {
    if (!sh || !path) return BREP_ERR_DEGENERATE;
    u64 rc = brep_export_step(sh, path);
    if (rc != BREP_OK) return rc;

    FILE *fp = fopen(path, "rb");
    if (!fp) return BREP_ERR_OOM;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return BREP_ERR_OOM; }
    long fsz = ftell(fp);
    if (fsz <= 0) { fclose(fp); return BREP_ERR_DEGENERATE; }
    if (fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return BREP_ERR_OOM; }

    char *buf = (char *)prof_xcalloc((size_t)fsz + 1u, 1u);
    size_t nread = fread(buf, 1u, (size_t)fsz, fp);
    fclose(fp);
    buf[nread] = '\0';

    /* Scan for max entity ID, all MANIFOLD_SOLID_BREP IDs, and last ENDSEC; position */
    u32 max_id = 10u;
    u32 msb_cap = 16u, n_msb = 0u;
    u32 *msb_ids = (u32 *)prof_xcalloc(msb_cap, sizeof(u32));
    const char *last_endsec = NULL;

    const char *p = buf;
    while (*p != '\0') {
        const char *eol = strchr(p, '\n');
        size_t len = eol ? (size_t)(eol - p) : strlen(p);

        if (len >= 7u && strncmp(p, "ENDSEC;", 7u) == 0) {
            last_endsec = p;
        } else if (p[0] == '#') {
            char *endptr = NULL;
            unsigned long id_ul = strtoul(p + 1, &endptr, 10);
            if (endptr && *endptr == '=') {
                u32 id = (u32)id_ul;
                if (id > max_id) max_id = id;
                if (strncmp(endptr + 1, "MANIFOLD_SOLID_BREP(", 20u) == 0) {
                    if (n_msb == msb_cap) {
                        msb_cap *= 2u;
                        msb_ids = (u32 *)prof_xrealloc(msb_ids, (size_t)msb_cap * sizeof(u32));
                    }
                    msb_ids[n_msb++] = id;
                }
            }
        }
        if (!eol) break;
        p = eol + 1;
    }

    if (!last_endsec || n_msb == 0u) {
        free(msb_ids);
        free(buf);
        return BREP_ERR_DEGENERATE;
    }

    /* Sanitize product_name for STEP single-quoted string */
    char clean_name[128];
    const char *src_name = (product_name && product_name[0] != '\0') ? product_name : "LeanQbe_BRep";
    size_t ni = 0u;
    for (size_t k = 0; src_name[k] != '\0' && ni + 1u < sizeof(clean_name); k++) {
        unsigned char ch = (unsigned char)src_name[k];
        if (ch < 32u || ch > 126u || ch == '\'' || ch == '\\') clean_name[ni++] = '_';
        else clean_name[ni++] = (char)ch;
    }
    clean_name[ni] = '\0';

    FILE *out = fopen(path, "wb");
    if (!out) {
        free(msb_ids);
        free(buf);
        return BREP_ERR_OOM;
    }

    size_t prefix_len = (size_t)(last_endsec - buf);
    const char *old_sc = "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }'));";
    const char *new_sc =
        "FILE_SCHEMA(('AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }'));";
    const char *sc_hit = strstr(buf, old_sc);
    if (sc_hit && sc_hit < last_endsec) {
        size_t pre1 = (size_t)(sc_hit - buf);
        size_t old_len = strlen(old_sc);
        size_t new_len = strlen(new_sc);
        size_t tail_len = prefix_len - (pre1 + old_len);
        if (fwrite(buf, 1u, pre1, out) != pre1 ||
            fwrite(new_sc, 1u, new_len, out) != new_len ||
            fwrite(sc_hit + old_len, 1u, tail_len, out) != tail_len) {
            fclose(out);
            free(msb_ids);
            free(buf);
            return BREP_ERR_OOM;
        }
    } else if (fwrite(buf, 1u, prefix_len, out) != prefix_len) {
        fclose(out);
        free(msb_ids);
        free(buf);
        return BREP_ERR_OOM;
    }

    u32 nid = max_id + 1u;
    u32 app_ctx = nid++;
    u32 app_pd  = nid++;
    u32 prod_ctx = nid++;
    u32 prod_id = nid++;
    u32 prod_cat = nid++;
    u32 pdf_id  = nid++;
    u32 pdc_id  = nid++;
    u32 pd_id   = nid++;
    u32 pds_id  = nid++;
    u32 len_u   = nid++;
    u32 ang_u   = nid++;
    u32 sa_u    = nid++;
    u32 unc_id  = nid++;
    u32 gctx_id = nid++;
    u32 w_cp    = nid++;
    u32 w_dz    = nid++;
    u32 w_dx    = nid++;
    u32 w_ax2   = nid++;
    u32 absr_id = nid++;
    u32 sdr_id  = nid++;

    fprintf(out, "#%u=APPLICATION_CONTEXT('managed model based 3d engineering');\n", app_ctx);
    fprintf(out, "#%u=APPLICATION_PROTOCOL_DEFINITION('international standard',"
                 "'ap242_managed_model_based_3d_engineering_mim_lf',2013,#%u);\n",
            app_pd, app_ctx);
    fprintf(out, "#%u=PRODUCT_CONTEXT('',#%u,'mechanical');\n", prod_ctx, app_ctx);
    fprintf(out, "#%u=PRODUCT('%s','%s','',(#%u));\n", prod_id, clean_name, clean_name, prod_ctx);
    fprintf(out, "#%u=PRODUCT_RELATED_PRODUCT_CATEGORY('part',$,(#%u));\n", prod_cat, prod_id);
    fprintf(out, "#%u=PRODUCT_DEFINITION_FORMATION('','',#%u);\n", pdf_id, prod_id);
    fprintf(out, "#%u=PRODUCT_DEFINITION_CONTEXT('part definition',#%u,'design');\n", pdc_id, app_ctx);
    fprintf(out, "#%u=PRODUCT_DEFINITION('design','',#%u,#%u);\n", pd_id, pdf_id, pdc_id);
    fprintf(out, "#%u=PRODUCT_DEFINITION_SHAPE('','',#%u);\n", pds_id, pd_id);
    fprintf(out, "#%u=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n", len_u);
    fprintf(out, "#%u=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n", ang_u);
    fprintf(out, "#%u=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n", sa_u);
    fprintf(out, "#%u=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#%u,'distance_accuracy_value','confusion accuracy');\n",
            unc_id, len_u);
    fprintf(out, "#%u=(GEOMETRIC_REPRESENTATION_CONTEXT(3)GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#%u))GLOBAL_UNIT_ASSIGNED_CONTEXT((#%u,#%u,#%u))REPRESENTATION_CONTEXT('Context #1','3D Context with UNIT and UNCERTAINTY'));\n",
            gctx_id, unc_id, len_u, ang_u, sa_u);
    fprintf(out, "#%u=CARTESIAN_POINT('',(0.,0.,0.));\n", w_cp);
    fprintf(out, "#%u=DIRECTION('',(0.,0.,1.));\n", w_dz);
    fprintf(out, "#%u=DIRECTION('',(1.,0.,0.));\n", w_dx);
    fprintf(out, "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n", w_ax2, w_cp, w_dz, w_dx);
    fprintf(out, "#%u=ADVANCED_BREP_SHAPE_REPRESENTATION('%s',(#%u", absr_id, clean_name, w_ax2);
    for (u32 i = 0; i < n_msb; i++) {
        fprintf(out, ",#%u", msb_ids[i]);
    }
    fprintf(out, "),#%u);\n", gctx_id);
    fprintf(out, "#%u=SHAPE_DEFINITION_REPRESENTATION(#%u,#%u);\n", sdr_id, pds_id, absr_id);
    fprintf(out, "ENDSEC;\n");
    fprintf(out, "END-ISO-10303-21;\n");

    fclose(out);
    free(msb_ids);
    free(buf);
    return BREP_OK;
}
