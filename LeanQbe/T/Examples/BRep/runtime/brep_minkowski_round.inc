/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Wave 1 Core (Part 2/2): Exact Analytical Sphere-Rounded Primitives
 * (Rounded Box, 3D Capsule, Rounded Convex Z-Prism, Rounded Toroidal-Rim Cylinder)
 * and General Exact Sphere Dilation A (+) B_r (Convex & Non-Convex).
 */

/* ============================================================================
 * 1. Exact Analytical Rounded Box [x0,x1]x[y0,y1]x[z0,z1] (+) B_r (26 faces in Q)
 * ============================================================================ */

u64 brep_minkowski_make_rounded_box_rat(BrepShell *out,
                                        BrepBigRat x0, BrepBigRat y0, BrepBigRat z0,
                                        BrepBigRat x1, BrepBigRat y1, BrepBigRat z1,
                                        BrepBigRat r) {
    if (!out) return BREP_ERR_DEGENERATE;
    BrepBigRat dx, dy, dz;
    br_init(&dx); br_init(&dy); br_init(&dz);
    br_sub(&dx, &x1, &x0);
    br_sub(&dy, &y1, &y0);
    br_sub(&dz, &z1, &z0);
    if (dx.num.sign <= 0 || dy.num.sign <= 0 || dz.num.sign <= 0 || r.num.sign <= 0) {
        br_clear(&dx); br_clear(&dy); br_clear(&dz);
        return BREP_ERR_DEGENERATE;
    }

    BrepBigRat zero, one, neg1, ndx, ndy;
    BrepBigRat x0m, x1p, y0m, y1p, z0m, z1p;
    br_init(&zero); br_init(&one); br_init(&neg1); br_init(&ndx); br_init(&ndy);
    br_init(&x0m); br_init(&x1p); br_init(&y0m); br_init(&y1p); br_init(&z0m); br_init(&z1p);
    br_set_i64(&zero, 0, 1); br_set_i64(&one, 1, 1); br_set_i64(&neg1, -1, 1);
    mink_br_neg(&ndx, &dx); mink_br_neg(&ndy, &dy);
    br_sub(&x0m, &x0, &r); br_add(&x1p, &x1, &r);
    br_sub(&y0m, &y0, &r); br_add(&y1p, &y1, &r);
    br_sub(&z0m, &z0, &r); br_add(&z1p, &z1, &r);

    BrepShell raw;
    brep_shell_init(&raw, BREP_NF_Q);

    /* 1a. 6 shifted planar rectangular faces (outward normal = e1 x e2) */
    const BrepBigRat *pO[6][3] = {
        { &x0,  &y1,  &z0m }, /* -Z */
        { &x0,  &y0,  &z1p }, /* +Z */
        { &x0,  &y0m, &z0  }, /* -Y */
        { &x1,  &y1p, &z0  }, /* +Y */
        { &x0m, &y1,  &z0  }, /* -X */
        { &x1p, &y0,  &z0  }  /* +X */
    };
    const BrepBigRat *pU[6][3] = {
        { &dx,   &zero, &zero },
        { &dx,   &zero, &zero },
        { &dx,   &zero, &zero },
        { &ndx,  &zero, &zero },
        { &zero, &ndy,  &zero },
        { &zero, &dy,   &zero }
    };
    const BrepBigRat *pV[6][3] = {
        { &zero, &ndy,  &zero },
        { &zero, &dy,   &zero },
        { &zero, &zero, &dz   },
        { &zero, &zero, &dz   },
        { &zero, &zero, &dz   },
        { &zero, &zero, &dz   }
    };
    const i64 pN[6][3] = {
        { 0, 0,-1 }, { 0, 0, 1 },
        { 0,-1, 0 }, { 0, 1, 0 },
        {-1, 0, 0 }, { 1, 0, 0 }
    };
    for (int i = 0; i < 6; i++) {
        BrepSurf *s = NULL;
        u32 sid = mink_raw_add_surf(&raw, &s);
        s->kind = BREP_SURF_PLANE;
        s->orient = 1;
        nfe_set_rat(&s->origin.x, 1u, pO[i][0]); nfe_set_rat(&s->origin.y, 1u, pO[i][1]); nfe_set_rat(&s->origin.z, 1u, pO[i][2]);
        nfe_set_rat(&s->e1.x,     1u, pU[i][0]); nfe_set_rat(&s->e1.y,     1u, pU[i][1]); nfe_set_rat(&s->e1.z,     1u, pU[i][2]);
        nfe_set_rat(&s->e2.x,     1u, pV[i][0]); nfe_set_rat(&s->e2.y,     1u, pV[i][1]); nfe_set_rat(&s->e2.z,     1u, pV[i][2]);
        mink_v3_set_i64(&s->axis, 1u, pN[i][0], pN[i][1], pN[i][2]);
        mink_raw_add_rect_face(&raw, sid, NULL, false, false);
    }

    /* 1b. 4 Z-axis quarter-cylinders (axis = +Z, span [z0, z1]) */
    const BrepBigRat *zC[4][2] = { {&x1,&y1}, {&x0,&y1}, {&x0,&y0}, {&x1,&y0} };
    static const i64 zB[4][3] = { {1,0,0}, {0,1,0}, {-1,0,0}, {0,-1,0} };
    for (int q = 0; q < 4; q++) {
        BrepSurf *s = NULL;
        u32 sid = mink_raw_add_surf(&raw, &s);
        s->kind = BREP_SURF_CYLINDER;
        s->orient = 1;
        s->quad_idx = q;
        nfe_set_rat(&s->origin.x, 1u, zC[q][0]);
        nfe_set_rat(&s->origin.y, 1u, zC[q][1]);
        nfe_set_i64(&s->origin.z, 1u, 0, 1);
        mink_v3_set_i64(&s->e1,   1u, zB[q][0], zB[q][1], zB[q][2]);
        mink_v3_set_i64(&s->e2,   1u, zB[(q+1)&3][0], zB[(q+1)&3][1], zB[(q+1)&3][2]);
        mink_v3_set_i64(&s->axis, 1u, 0, 0, 1);
        nfe_set_rat(&s->r_major,  1u, &r);
        nfe_set_rat(&s->z0,       1u, &z0);
        nfe_set_rat(&s->z1,       1u, &z1);
        mink_raw_add_rect_face(&raw, sid, NULL, false, false);
    }

    /* 1c. 4 X-axis quarter-cylinders (axis = +X, span [x0, x1]) */
    const BrepBigRat *xC[4][2] = { {&y1,&z1}, {&y0,&z1}, {&y0,&z0}, {&y1,&z0} };
    static const i64 xB[4][3] = { {0,1,0}, {0,0,1}, {0,-1,0}, {0,0,-1} };
    for (int q = 0; q < 4; q++) {
        BrepSurf *s = NULL;
        u32 sid = mink_raw_add_surf(&raw, &s);
        s->kind = BREP_SURF_CYLINDER;
        s->orient = 1;
        s->quad_idx = q;
        nfe_set_i64(&s->origin.x, 1u, 0, 1);
        nfe_set_rat(&s->origin.y, 1u, xC[q][0]);
        nfe_set_rat(&s->origin.z, 1u, xC[q][1]);
        mink_v3_set_i64(&s->e1,   1u, xB[q][0], xB[q][1], xB[q][2]);
        mink_v3_set_i64(&s->e2,   1u, xB[(q+1)&3][0], xB[(q+1)&3][1], xB[(q+1)&3][2]);
        mink_v3_set_i64(&s->axis, 1u, 1, 0, 0);
        nfe_set_rat(&s->r_major,  1u, &r);
        nfe_set_rat(&s->z0,       1u, &x0);
        nfe_set_rat(&s->z1,       1u, &x1);
        mink_raw_add_rect_face(&raw, sid, NULL, false, false);
    }

    /* 1d. 4 Y-axis quarter-cylinders (axis = +Y, span [y0, y1]) */
    const BrepBigRat *yC[4][2] = { {&x1,&z1}, {&x1,&z0}, {&x0,&z0}, {&x0,&z1} };
    static const i64 yB[4][3] = { {0,0,1}, {1,0,0}, {0,0,-1}, {-1,0,0} };
    for (int q = 0; q < 4; q++) {
        BrepSurf *s = NULL;
        u32 sid = mink_raw_add_surf(&raw, &s);
        s->kind = BREP_SURF_CYLINDER;
        s->orient = 1;
        s->quad_idx = q;
        nfe_set_rat(&s->origin.x, 1u, yC[q][0]);
        nfe_set_i64(&s->origin.y, 1u, 0, 1);
        nfe_set_rat(&s->origin.z, 1u, yC[q][1]);
        mink_v3_set_i64(&s->e1,   1u, yB[q][0], yB[q][1], yB[q][2]);
        mink_v3_set_i64(&s->e2,   1u, yB[(q+1)&3][0], yB[(q+1)&3][1], yB[(q+1)&3][2]);
        mink_v3_set_i64(&s->axis, 1u, 0, 1, 0);
        nfe_set_rat(&s->r_major,  1u, &r);
        nfe_set_rat(&s->z0,       1u, &y0);
        nfe_set_rat(&s->z1,       1u, &y1);
        mink_raw_add_rect_face(&raw, sid, NULL, false, false);
    }

    /* 1e. 8 corner octant-spheres (axis = +Z, hemi 0 at z0, hemi 1 at z1) */
    for (int hemi = 0; hemi < 2; hemi++) {
        const BrepBigRat *cz = (hemi == 0) ? &z0 : &z1;
        for (int q = 0; q < 4; q++) {
            BrepSurf *s = NULL;
            u32 sid = mink_raw_add_surf(&raw, &s);
            s->kind = BREP_SURF_SPHERE;
            s->orient = 1;
            s->hemi = hemi;
            s->quad_idx = q;
            nfe_set_rat(&s->origin.x, 1u, zC[q][0]);
            nfe_set_rat(&s->origin.y, 1u, zC[q][1]);
            nfe_set_rat(&s->origin.z, 1u, cz);
            mink_v3_set_i64(&s->e1,   1u, zB[q][0], zB[q][1], zB[q][2]);
            mink_v3_set_i64(&s->e2,   1u, zB[(q+1)&3][0], zB[(q+1)&3][1], zB[(q+1)&3][2]);
            mink_v3_set_i64(&s->axis, 1u, 0, 0, 1);
            nfe_set_rat(&s->r_major,  1u, &r);
            mink_raw_add_rect_face(&raw, sid, NULL, (hemi == 0), (hemi == 1));
        }
    }

    br_clear(&dx); br_clear(&dy); br_clear(&dz);
    br_clear(&zero); br_clear(&one); br_clear(&neg1); br_clear(&ndx); br_clear(&ndy);
    br_clear(&x0m); br_clear(&x1p); br_clear(&y0m); br_clear(&y1p); br_clear(&z0m); br_clear(&z1p);

    return mink_raw_finalize_certified(out, &raw);
}

u64 brep_minkowski_make_rounded_box_i64(BrepShell *out,
                                        i64 x0, i64 y0, i64 z0,
                                        i64 x1, i64 y1, i64 z1,
                                        i64 r_num, i64 r_den) {
    if (r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat rx0, ry0, rz0, rx1, ry1, rz1, rr;
    br_init(&rx0); br_init(&ry0); br_init(&rz0);
    br_init(&rx1); br_init(&ry1); br_init(&rz1); br_init(&rr);
    br_set_i64(&rx0, x0, 1); br_set_i64(&ry0, y0, 1); br_set_i64(&rz0, z0, 1);
    br_set_i64(&rx1, x1, 1); br_set_i64(&ry1, y1, 1); br_set_i64(&rz1, z1, 1);
    br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_make_rounded_box_rat(out, rx0, ry0, rz0, rx1, ry1, rz1, rr);
    br_clear(&rx0); br_clear(&ry0); br_clear(&rz0);
    br_clear(&rx1); br_clear(&ry1); br_clear(&rz1); br_clear(&rr);
    return rc;
}

/* ============================================================================
 * 2. Exact 3D Capsule [p0, p1] (+) B_r (12 faces in minimal exact BrepNumField)
 * ============================================================================ */

u64 brep_minkowski_make_capsule_rat(BrepShell *out,
                                    const BrepBigRat p0[3], const BrepBigRat p1[3],
                                    BrepBigRat r) {
    if (!out || !p0 || !p1 || r.num.sign <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat dv[3];
    for (int i = 0; i < 3; i++) { br_init(&dv[i]); br_sub(&dv[i], &p1[i], &p0[i]); }
    bool zero_len = br_is_zero(&dv[0]) && br_is_zero(&dv[1]) && br_is_zero(&dv[2]);
    if (zero_len) {
        for (int i = 0; i < 3; i++) br_clear(&dv[i]);
        memset(out, 0, sizeof(*out));
        BrepNfElem cx, cy, cz, rn;
        nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&cz, 1u); nfe_init(&rn, 1u);
        nfe_set_rat(&cx, 1u, &p0[0]); nfe_set_rat(&cy, 1u, &p0[1]);
        nfe_set_rat(&cz, 1u, &p0[2]); nfe_set_rat(&rn, 1u, &r);
        u64 rc = brep_make_sphere_nf(out, BREP_NF_Q, cx, cy, cz, rn);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&rn);
        if (rc != BREP_OK) brep_shell_free(out);
        return rc;
    }

    BrepNumField nf;
    BrepVec3Nf e1, e2, axis;
    BrepNfElem len;
    bool ok = mink_make_orthonormal_frame(dv, &nf, &e1, &e2, &axis, &len);
    for (int i = 0; i < 3; i++) br_clear(&dv[i]);
    if (!ok) return BREP_ERR_UNSUPPORTED;

    u32 d = nf.deg;
    BrepVec3Nf b[4], P0, P1;
    for (int q = 0; q < 4; q++) mink_v3_init(&b[q], d);
    mink_v3_copy(&b[0], &e1);
    mink_v3_copy(&b[1], &e2);
    mink_v3_neg(&b[2], &e1);
    mink_v3_neg(&b[3], &e2);
    mink_v3_init(&P0, d); mink_v3_set_rat3(&P0, d, p0);
    mink_v3_init(&P1, d); mink_v3_set_rat3(&P1, d, p1);

    BrepNfElem r_nf, z0_nf;
    nfe_init(&r_nf, d); nfe_init(&z0_nf, d);
    nfe_set_rat(&r_nf, d, &r);
    nfe_set_i64(&z0_nf, d, 0, 1);

    BrepShell raw;
    brep_shell_init_field(&raw, &nf);

    /* 4 cylinder quadrants from P0 along axis [0, len] */
    for (int q = 0; q < 4; q++) {
        BrepSurf *s = NULL;
        u32 sid = mink_raw_add_surf(&raw, &s);
        s->kind = BREP_SURF_CYLINDER;
        s->orient = 1;
        s->quad_idx = q;
        mink_v3_copy(&s->origin, &P0);
        mink_v3_copy(&s->e1, &b[q]);
        mink_v3_copy(&s->e2, &b[(q + 1) & 3]);
        mink_v3_copy(&s->axis, &axis);
        nfe_copy(&s->r_major, &r_nf);
        nfe_copy(&s->z0, &z0_nf);
        nfe_copy(&s->z1, &len);
        mink_raw_add_rect_face(&raw, sid, NULL, false, false);
    }
    /* 4 south hemisphere octants at P0 (hemi=0) + 4 north hemisphere octants at P1 (hemi=1) */
    for (int hemi = 0; hemi < 2; hemi++) {
        const BrepVec3Nf *ctr = (hemi == 0) ? &P0 : &P1;
        for (int q = 0; q < 4; q++) {
            BrepSurf *s = NULL;
            u32 sid = mink_raw_add_surf(&raw, &s);
            s->kind = BREP_SURF_SPHERE;
            s->orient = 1;
            s->hemi = hemi;
            s->quad_idx = q;
            mink_v3_copy(&s->origin, ctr);
            mink_v3_copy(&s->e1, &b[q]);
            mink_v3_copy(&s->e2, &b[(q + 1) & 3]);
            mink_v3_copy(&s->axis, &axis);
            nfe_copy(&s->r_major, &r_nf);
            mink_raw_add_rect_face(&raw, sid, NULL, (hemi == 0), (hemi == 1));
        }
    }

    for (int q = 0; q < 4; q++) mink_v3_clear(&b[q]);
    mink_v3_clear(&P0); mink_v3_clear(&P1);
    mink_v3_clear(&e1); mink_v3_clear(&e2); mink_v3_clear(&axis);
    nfe_clear(&len); nfe_clear(&r_nf); nfe_clear(&z0_nf);
    nf_clear_field(&nf);

    return mink_raw_finalize_certified(out, &raw);
}

u64 brep_minkowski_make_capsule_i64(BrepShell *out,
                                    const i64 p0[3], const i64 p1[3],
                                    i64 r_num, i64 r_den) {
    if (!p0 || !p1 || r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat rp0[3], rp1[3], rr;
    for (int i = 0; i < 3; i++) {
        br_init(&rp0[i]); br_set_i64(&rp0[i], p0[i], 1);
        br_init(&rp1[i]); br_set_i64(&rp1[i], p1[i], 1);
    }
    br_init(&rr); br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_make_capsule_rat(out, rp0, rp1, rr);
    for (int i = 0; i < 3; i++) { br_clear(&rp0[i]); br_clear(&rp1[i]); }
    br_clear(&rr);
    return rc;
}

/* ============================================================================
 * 3. Exact Rounded Convex Z-Extruded Polygon Prism Q x [z0, z1] (+) B_r
 * ============================================================================ */

u64 brep_minkowski_make_rounded_prism_z_rat(BrepShell *out,
                                            const BrepBigRat *xs_in, const BrepBigRat *ys_in,
                                            u32 n_verts, BrepBigRat z0, BrepBigRat z1,
                                            BrepBigRat r) {
    if (!out || !xs_in || !ys_in || n_verts < 3u || r.num.sign <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat dz; br_init(&dz); br_sub(&dz, &z1, &z0);
    if (dz.num.sign <= 0) { br_clear(&dz); return BREP_ERR_DEGENERATE; }

    /* Copy vertices and verify strict convexity + CCW orientation */
    BrepBigRat *xs = (BrepBigRat *)mink_xcalloc(n_verts, sizeof(BrepBigRat));
    BrepBigRat *ys = (BrepBigRat *)mink_xcalloc(n_verts, sizeof(BrepBigRat));
    for (u32 i = 0; i < n_verts; i++) {
        br_init(&xs[i]); br_copy(&xs[i], &xs_in[i]);
        br_init(&ys[i]); br_copy(&ys[i], &ys_in[i]);
    }

    BrepBigRat area2; br_init(&area2); br_set_i64(&area2, 0, 1);
    for (u32 i = 0; i < n_verts; i++) {
        u32 j = (i + 1u) % n_verts;
        BrepBigRat p1, p2, diff;
        br_init(&p1); br_init(&p2); br_init(&diff);
        br_mul(&p1, &xs[i], &ys[j]); br_mul(&p2, &xs[j], &ys[i]);
        br_sub(&diff, &p1, &p2); br_add(&area2, &area2, &diff);
        br_clear(&p1); br_clear(&p2); br_clear(&diff);
    }
    if (area2.num.sign == 0) {
        br_clear(&area2); br_clear(&dz);
        for (u32 i = 0; i < n_verts; i++) { br_clear(&xs[i]); br_clear(&ys[i]); }
        free(xs); free(ys);
        return BREP_ERR_DEGENERATE;
    }
    if (area2.num.sign < 0) {
        for (u32 i = 0; i < n_verts / 2u; i++) {
            BrepBigRat tx = xs[i], ty = ys[i];
            xs[i] = xs[n_verts - 1u - i]; ys[i] = ys[n_verts - 1u - i];
            xs[n_verts - 1u - i] = tx; ys[n_verts - 1u - i] = ty;
        }
    }
    br_clear(&area2);

    /* Check strict convexity and collect edge length squarefree radicals */
    BrepBigRat *ek = (BrepBigRat *)mink_xcalloc(n_verts, sizeof(BrepBigRat));
    u64 *ed = (u64 *)mink_xcalloc(n_verts, sizeof(u64));
    u64 rads[2] = { 1ULL, 1ULL };
    u32 n_rads = 0u;
    bool convex_ok = true;

    for (u32 i = 0; i < n_verts && convex_ok; i++) {
        br_init(&ek[i]);
        u32 ip = (i + n_verts - 1u) % n_verts;
        u32 in = (i + 1u) % n_verts;
        BrepBigRat dx0, dy0, dx1, dy1, cr, p1, p2, l2;
        br_init(&dx0); br_init(&dy0); br_init(&dx1); br_init(&dy1);
        br_init(&cr); br_init(&p1); br_init(&p2); br_init(&l2);
        br_sub(&dx0, &xs[i], &xs[ip]); br_sub(&dy0, &ys[i], &ys[ip]);
        br_sub(&dx1, &xs[in], &xs[i]); br_sub(&dy1, &ys[in], &ys[i]);
        br_mul(&p1, &dx0, &dy1); br_mul(&p2, &dy0, &dx1);
        br_sub(&cr, &p1, &p2);
        if (cr.num.sign <= 0) convex_ok = false;
        br_mul(&p1, &dx1, &dx1); br_mul(&p2, &dy1, &dy1); br_add(&l2, &p1, &p2);
        if (convex_ok && !mink_exact_sqrt_rat(&l2, &ek[i], &ed[i])) convex_ok = false;
        if (convex_ok && ed[i] > 1ULL) {
            bool seen = false;
            for (u32 k = 0; k < n_rads; k++) if (rads[k] == ed[i]) seen = true;
            if (!seen) {
                if (n_rads < 2u) rads[n_rads++] = ed[i];
                else convex_ok = false;
            }
        }
        br_clear(&dx0); br_clear(&dy0); br_clear(&dx1); br_clear(&dy1);
        br_clear(&cr); br_clear(&p1); br_clear(&p2); br_clear(&l2);
    }
    if (!convex_ok) {
        br_clear(&dz);
        for (u32 i = 0; i < n_verts; i++) { br_clear(&xs[i]); br_clear(&ys[i]); br_clear(&ek[i]); }
        free(xs); free(ys); free(ek); free(ed);
        return BREP_ERR_UNSUPPORTED;
    }

    BrepNumField nf;
    mink_nf_init_radicals(&nf, rads[0], rads[1]);
    u32 d = nf.deg;

    /* Precompute exact unit tangent t_i, unit outward normal n_i, and edge length L_i in nf */
    BrepVec3Nf *tvec = (BrepVec3Nf *)mink_xcalloc(n_verts, sizeof(BrepVec3Nf));
    BrepVec3Nf *nvec = (BrepVec3Nf *)mink_xcalloc(n_verts, sizeof(BrepVec3Nf));
    BrepNfElem *elen = (BrepNfElem *)mink_xcalloc(n_verts, sizeof(BrepNfElem));
    for (u32 i = 0; i < n_verts; i++) {
        u32 in = (i + 1u) % n_verts;
        mink_v3_init(&tvec[i], d); mink_v3_init(&nvec[i], d); nfe_init(&elen[i], d);
        BrepNfElem sd, kn, inv_l, edx, edy, nedx;
        nfe_init(&sd, d); nfe_init(&kn, d); nfe_init(&inv_l, d);
        nfe_init(&edx, d); nfe_init(&edy, d); nfe_init(&nedx, d);
        if (ed[i] > 1ULL) nfe_set_sqrt_d(&sd, &nf, ed[i]); else nfe_set_i64(&sd, d, 1, 1);
        nfe_set_rat(&kn, d, &ek[i]);
        nfe_mul(&elen[i], &nf, &kn, &sd);
        nfe_inv(&inv_l, &nf, &elen[i]);

        BrepBigRat rdx, rdy; br_init(&rdx); br_init(&rdy);
        br_sub(&rdx, &xs[in], &xs[i]); br_sub(&rdy, &ys[in], &ys[i]);
        nfe_set_rat(&edx, d, &rdx); nfe_set_rat(&edy, d, &rdy);
        nfe_neg(&nedx, &edx);
        nfe_mul(&tvec[i].x, &nf, &edx, &inv_l);
        nfe_mul(&tvec[i].y, &nf, &edy, &inv_l);
        nfe_mul(&nvec[i].x, &nf, &edy, &inv_l);
        nfe_mul(&nvec[i].y, &nf, &nedx, &inv_l);
        br_clear(&rdx); br_clear(&rdy);
        nfe_clear(&sd); nfe_clear(&kn); nfe_clear(&inv_l);
        nfe_clear(&edx); nfe_clear(&edy); nfe_clear(&nedx);
    }

    BrepShell raw;
    brep_shell_init_field(&raw, &nf);
    BrepNfElem r_nf, z0_nf, z1_nf, dz_nf, zero_nf, one_nf;
    nfe_init(&r_nf, d); nfe_init(&z0_nf, d); nfe_init(&z1_nf, d);
    nfe_init(&dz_nf, d); nfe_init(&zero_nf, d); nfe_init(&one_nf, d);
    nfe_set_rat(&r_nf, d, &r);
    nfe_set_rat(&z0_nf, d, &z0);
    nfe_set_rat(&z1_nf, d, &z1);
    nfe_set_rat(&dz_nf, d, &dz);
    nfe_set_i64(&zero_nf, d, 0, 1);
    nfe_set_i64(&one_nf, d, 1, 1);

    BrepBigRat z0m, z1p; br_init(&z0m); br_init(&z1p);
    br_sub(&z0m, &z0, &r); br_add(&z1p, &z1, &r);

    /* Rational centroid of 2D polygon for exact interior witness */
    BrepBigRat cx_r, cy_r, inv_n;
    br_init(&cx_r); br_init(&cy_r); br_init(&inv_n);
    br_set_i64(&cx_r, 0, 1); br_set_i64(&cy_r, 0, 1);
    for (u32 i = 0; i < n_verts; i++) { br_add(&cx_r, &cx_r, &xs[i]); br_add(&cy_r, &cy_r, &ys[i]); }
    br_set_i64(&inv_n, 1, (i64)n_verts);
    br_mul(&cx_r, &cx_r, &inv_n);
    br_mul(&cy_r, &cy_r, &inv_n);

    /* 3a. Top planar polygon at z = z1 + r (+Z) and Bottom planar polygon at z = z0 - r (-Z) */
    for (int top = 0; top < 2; top++) {
        BrepSurf *s = NULL;
        u32 sid = mink_raw_add_surf(&raw, &s);
        s->kind = BREP_SURF_PLANE;
        s->orient = 1;
        nfe_set_rat(&s->origin.x, d, &xs[0]);
        nfe_set_rat(&s->origin.y, d, &ys[0]);
        nfe_set_rat(&s->origin.z, d, top ? &z1p : &z0m);
        mink_v3_set_i64(&s->e1, d, 1, 0, 0);
        mink_v3_set_i64(&s->e2, d, 0, top ? 1 : -1, 0);
        mink_v3_set_i64(&s->axis, d, 0, 0, top ? 1 : -1);

        BrepFace *f = NULL;
        mink_raw_add_face(&raw, &f);
        f->surf_id = sid;
        f->orient = 1;
        BrepUvLoop *l = mink_raw_face_push_loop(f, false);
        for (u32 k = 0; k < n_verts; k++) {
            u32 ia = top ? k : (n_verts - 1u - k);
            u32 ib = top ? ((k + 1u) % n_verts) : (n_verts - 1u - ((k + 1u) % n_verts));
            BrepBigRat u0, v0, u1, v1;
            br_init(&u0); br_init(&v0); br_init(&u1); br_init(&v1);
            br_sub(&u0, &xs[ia], &xs[0]);
            br_sub(&u1, &xs[ib], &xs[0]);
            if (top) { br_sub(&v0, &ys[ia], &ys[0]); br_sub(&v1, &ys[ib], &ys[0]); }
            else     { br_sub(&v0, &ys[0], &ys[ia]); br_sub(&v1, &ys[0], &ys[ib]); }
            BrepUvSeg *e = mink_raw_loop_push_seg(l, d);
            e->kind = BREP_UV_SEG_LINE;
            mink_ra_set_rat(&e->u0, d, &u0); mink_ra_set_rat(&e->v0, d, &v0);
            mink_ra_set_rat(&e->u1, d, &u1); mink_ra_set_rat(&e->v1, d, &v1);
            br_clear(&u0); br_clear(&v0); br_clear(&u1); br_clear(&v1);
        }
        br_sub(&f->wit_u, &cx_r, &xs[0]);
        if (top) br_sub(&f->wit_v, &cy_r, &ys[0]);
        else     br_sub(&f->wit_v, &ys[0], &cy_r);
    }

    BrepVec3Nf az_pos, az_neg;
    mink_v3_init(&az_pos, d); mink_v3_init(&az_neg, d);
    mink_v3_set_i64(&az_pos, d, 0, 0,  1);
    mink_v3_set_i64(&az_neg, d, 0, 0, -1);

    /* 3b. Side planar rectangles + Top & Bottom horizontal 90-deg edge cylinders */
    for (u32 i = 0; i < n_verts; i++) {
        u32 in = (i + 1u) % n_verts;
        BrepVec3Nf vi, rni;
        mink_v3_init(&vi, d); mink_v3_init(&rni, d);
        nfe_set_rat(&vi.x, d, &xs[i]); nfe_set_rat(&vi.y, d, &ys[i]); nfe_copy(&vi.z, &z0_nf);
        mink_v3_scale(&rni, &nf, &nvec[i], &r_nf);

        /* Side plane */
        BrepSurf *sp = NULL;
        u32 spid = mink_raw_add_surf(&raw, &sp);
        sp->kind = BREP_SURF_PLANE; sp->orient = 1;
        mink_v3_add(&sp->origin, &nf, &vi, &rni);
        BrepBigRat rdx, rdy; br_init(&rdx); br_init(&rdy);
        br_sub(&rdx, &xs[in], &xs[i]); br_sub(&rdy, &ys[in], &ys[i]);
        nfe_set_rat(&sp->e1.x, d, &rdx); nfe_set_rat(&sp->e1.y, d, &rdy); nfe_set_i64(&sp->e1.z, d, 0, 1);
        nfe_set_i64(&sp->e2.x, d, 0, 1); nfe_set_i64(&sp->e2.y, d, 0, 1); nfe_copy(&sp->e2.z, &dz_nf);
        mink_v3_copy(&sp->axis, &nvec[i]);
        mink_raw_add_rect_face(&raw, spid, NULL, false, false);
        br_clear(&rdx); br_clear(&rdy);

        /* Top horizontal quarter-cylinder: axis = +t_i, e1 = +Z, e2 = +n_i */
        BrepSurf *ct = NULL;
        u32 ctid = mink_raw_add_surf(&raw, &ct);
        ct->kind = BREP_SURF_CYLINDER; ct->orient = 1; ct->quad_idx = 0;
        nfe_set_rat(&ct->origin.x, d, &xs[i]); nfe_set_rat(&ct->origin.y, d, &ys[i]); nfe_copy(&ct->origin.z, &z1_nf);
        mink_v3_copy(&ct->e1, &az_pos);
        mink_v3_copy(&ct->e2, &nvec[i]);
        mink_v3_copy(&ct->axis, &tvec[i]);
        nfe_copy(&ct->r_major, &r_nf);
        nfe_copy(&ct->z0, &zero_nf);
        nfe_copy(&ct->z1, &elen[i]);
        mink_raw_add_rect_face(&raw, ctid, NULL, false, false);

        /* Bottom horizontal quarter-cylinder: axis = +t_i, e1 = +n_i, e2 = -Z */
        BrepSurf *cb = NULL;
        u32 cbid = mink_raw_add_surf(&raw, &cb);
        cb->kind = BREP_SURF_CYLINDER; cb->orient = 1; cb->quad_idx = 1;
        nfe_set_rat(&cb->origin.x, d, &xs[i]); nfe_set_rat(&cb->origin.y, d, &ys[i]); nfe_copy(&cb->origin.z, &z0_nf);
        mink_v3_copy(&cb->e1, &nvec[i]);
        mink_v3_copy(&cb->e2, &az_neg);
        mink_v3_copy(&cb->axis, &tvec[i]);
        nfe_copy(&cb->r_major, &r_nf);
        nfe_copy(&cb->z0, &zero_nf);
        nfe_copy(&cb->z1, &elen[i]);
        mink_raw_add_rect_face(&raw, cbid, NULL, false, false);

        mink_v3_clear(&vi); mink_v3_clear(&rni);
    }

    /* 3c. Vertical vertex cylinders + Top & Bottom spherical corner caps */
    for (u32 i = 0; i < n_verts; i++) {
        u32 ip = (i + n_verts - 1u) % n_verts;
        BrepVec3Nf e1_v, e2_v, ne1_v;
        mink_v3_init(&e1_v, d); mink_v3_init(&e2_v, d); mink_v3_init(&ne1_v, d);
        mink_v3_copy(&e1_v, &nvec[ip]);
        mink_v3_cross(&e2_v, &nf, &az_pos, &e1_v); /* (+Z) x e1 -> right-handed around +Z */
        mink_v3_neg(&ne1_v, &e1_v);

        BrepNfElem ca, sa, den, u_end;
        nfe_init(&ca, d); nfe_init(&sa, d); nfe_init(&den, d); nfe_init(&u_end, d);
        mink_v3_dot(&ca, &nf, &nvec[i], &e1_v);
        mink_v3_dot(&sa, &nf, &nvec[i], &e2_v);

        int n_patches = (nfe_sgn(&nf, &ca) >= 0) ? 1 : 2;
        for (int p = 0; p < n_patches; p++) {
            const BrepVec3Nf *pe1 = (p == 0) ? &e1_v : &e2_v;
            const BrepVec3Nf *pe2 = (p == 0) ? &e2_v : &ne1_v;
            const BrepNfElem *umax_ptr = NULL;
            if (n_patches == 1) {
                nfe_add(&den, &nf, &one_nf, &ca);
                nfe_div(&u_end, &nf, &sa, &den);
                umax_ptr = &u_end;
            } else if (p == 1) {
                BrepNfElem nca; nfe_init(&nca, d); nfe_neg(&nca, &ca);
                nfe_add(&den, &nf, &one_nf, &sa);
                nfe_div(&u_end, &nf, &nca, &den);
                nfe_clear(&nca);
                umax_ptr = &u_end;
            }

            /* Vertical cylinder patch */
            BrepSurf *vc = NULL;
            u32 vcid = mink_raw_add_surf(&raw, &vc);
            vc->kind = BREP_SURF_CYLINDER; vc->orient = 1; vc->quad_idx = p;
            nfe_set_rat(&vc->origin.x, d, &xs[i]); nfe_set_rat(&vc->origin.y, d, &ys[i]); nfe_set_i64(&vc->origin.z, d, 0, 1);
            mink_v3_copy(&vc->e1, pe1);
            mink_v3_copy(&vc->e2, pe2);
            mink_v3_copy(&vc->axis, &az_pos);
            nfe_copy(&vc->r_major, &r_nf);
            nfe_copy(&vc->z0, &z0_nf); nfe_copy(&vc->z1, &z1_nf);
            mink_raw_add_rect_face(&raw, vcid, umax_ptr, false, false);

            /* South & North sphere corner patches */
            for (int hemi = 0; hemi < 2; hemi++) {
                BrepSurf *ss = NULL;
                u32 ssid = mink_raw_add_surf(&raw, &ss);
                ss->kind = BREP_SURF_SPHERE; ss->orient = 1;
                ss->hemi = hemi; ss->quad_idx = p;
                nfe_set_rat(&ss->origin.x, d, &xs[i]);
                nfe_set_rat(&ss->origin.y, d, &ys[i]);
                nfe_copy(&ss->origin.z, hemi ? &z1_nf : &z0_nf);
                mink_v3_copy(&ss->e1, pe1);
                mink_v3_copy(&ss->e2, pe2);
                mink_v3_copy(&ss->axis, &az_pos);
                nfe_copy(&ss->r_major, &r_nf);
                mink_raw_add_rect_face(&raw, ssid, umax_ptr, (hemi == 0), (hemi == 1));
            }
        }
        nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&den); nfe_clear(&u_end);
        mink_v3_clear(&e1_v); mink_v3_clear(&e2_v); mink_v3_clear(&ne1_v);
    }

    mink_v3_clear(&az_pos); mink_v3_clear(&az_neg);
    br_clear(&cx_r); br_clear(&cy_r); br_clear(&inv_n);
    br_clear(&z0m); br_clear(&z1p); br_clear(&dz);
    nfe_clear(&r_nf); nfe_clear(&z0_nf); nfe_clear(&z1_nf);
    nfe_clear(&dz_nf); nfe_clear(&zero_nf); nfe_clear(&one_nf);
    for (u32 i = 0; i < n_verts; i++) {
        mink_v3_clear(&tvec[i]); mink_v3_clear(&nvec[i]); nfe_clear(&elen[i]);
        br_clear(&xs[i]); br_clear(&ys[i]); br_clear(&ek[i]);
    }
    free(tvec); free(nvec); free(elen); free(xs); free(ys); free(ek); free(ed);
    nf_clear_field(&nf);

    return mink_raw_finalize_certified(out, &raw);
}

u64 brep_minkowski_make_rounded_prism_z_i64(BrepShell *out,
                                            const i64 *xs, const i64 *ys,
                                            u32 n_verts, i64 z0, i64 z1,
                                            i64 r_num, i64 r_den) {
    if (!xs || !ys || n_verts < 3u || r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat *rxs = (BrepBigRat *)mink_xcalloc(n_verts, sizeof(BrepBigRat));
    BrepBigRat *rys = (BrepBigRat *)mink_xcalloc(n_verts, sizeof(BrepBigRat));
    for (u32 i = 0; i < n_verts; i++) {
        br_init(&rxs[i]); br_set_i64(&rxs[i], xs[i], 1);
        br_init(&rys[i]); br_set_i64(&rys[i], ys[i], 1);
    }
    BrepBigRat rz0, rz1, rr;
    br_init(&rz0); br_init(&rz1); br_init(&rr);
    br_set_i64(&rz0, z0, 1); br_set_i64(&rz1, z1, 1); br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_make_rounded_prism_z_rat(out, rxs, rys, n_verts, rz0, rz1, rr);
    for (u32 i = 0; i < n_verts; i++) { br_clear(&rxs[i]); br_clear(&rys[i]); }
    free(rxs); free(rys);
    br_clear(&rz0); br_clear(&rz1); br_clear(&rr);
    return rc;
}

/* ============================================================================
 * 4. Exact Rounded Z-Cylinder C(cx, cy, [z0, z1], R) (+) B_r (Toroidal Blends!)
 * ============================================================================ */

u64 brep_minkowski_make_rounded_cyl_z_rat(BrepShell *out,
                                          BrepBigRat cx, BrepBigRat cy,
                                          BrepBigRat z0, BrepBigRat z1,
                                          BrepBigRat R, BrepBigRat r) {
    if (!out || R.num.sign <= 0 || r.num.sign <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat dz; br_init(&dz); br_sub(&dz, &z1, &z0);
    if (dz.num.sign <= 0) { br_clear(&dz); return BREP_ERR_DEGENERATE; }
    br_clear(&dz);

    BrepBigRat R_plus_r, z0m, z1p;
    br_init(&R_plus_r); br_init(&z0m); br_init(&z1p);
    br_add(&R_plus_r, &R, &r);
    br_sub(&z0m, &z0, &r);
    br_add(&z1p, &z1, &r);

    BrepShell raw;
    brep_shell_init(&raw, BREP_NF_Q);
    static const i64 zB[4][3] = { {1,0,0}, {0,1,0}, {-1,0,0}, {0,-1,0} };

    /* 4 outer cylindrical walls (radius R + r, span [z0, z1]) */
    for (int q = 0; q < 4; q++) {
        BrepSurf *s = NULL;
        u32 sid = mink_raw_add_surf(&raw, &s);
        s->kind = BREP_SURF_CYLINDER; s->orient = 1; s->quad_idx = q;
        nfe_set_rat(&s->origin.x, 1u, &cx);
        nfe_set_rat(&s->origin.y, 1u, &cy);
        nfe_set_i64(&s->origin.z, 1u, 0, 1);
        mink_v3_set_i64(&s->e1,   1u, zB[q][0], zB[q][1], zB[q][2]);
        mink_v3_set_i64(&s->e2,   1u, zB[(q+1)&3][0], zB[(q+1)&3][1], zB[(q+1)&3][2]);
        mink_v3_set_i64(&s->axis, 1u, 0, 0, 1);
        nfe_set_rat(&s->r_major,  1u, &R_plus_r);
        nfe_set_rat(&s->z0,       1u, &z0);
        nfe_set_rat(&s->z1,       1u, &z1);
        mink_raw_add_rect_face(&raw, sid, NULL, false, false);
    }

    /* 4 top outer quarter-torus blends (minor_quad=0 at z1) + 4 bottom (minor_quad=3 at z0) */
    for (int top = 0; top < 2; top++) {
        const BrepBigRat *cz = top ? &z1 : &z0;
        int mq = top ? 0 : 3;
        for (int q = 0; q < 4; q++) {
            BrepSurf *s = NULL;
            u32 sid = mink_raw_add_surf(&raw, &s);
            s->kind = BREP_SURF_TORUS; s->orient = 1;
            s->quad_idx = q; s->minor_quad = mq;
            nfe_set_rat(&s->origin.x, 1u, &cx);
            nfe_set_rat(&s->origin.y, 1u, &cy);
            nfe_set_rat(&s->origin.z, 1u, cz);
            mink_v3_set_i64(&s->e1,   1u, zB[q][0], zB[q][1], zB[q][2]);
            mink_v3_set_i64(&s->e2,   1u, zB[(q+1)&3][0], zB[(q+1)&3][1], zB[(q+1)&3][2]);
            mink_v3_set_i64(&s->axis, 1u, 0, 0, 1);
            nfe_set_rat(&s->r_major,  1u, &R);
            nfe_set_rat(&s->r_minor,  1u, &r);
            mink_raw_add_rect_face(&raw, sid, NULL, false, false);
        }
    }

    /* Bottom & Top exact circular disk caps (radius R at z0 - r and z1 + r) */
    BrepVec3Nf c_bot, c_top, ex, ey, ney, az, naz;
    BrepNfElem R_nf;
    mink_v3_init(&c_bot, 1u); mink_v3_init(&c_top, 1u);
    mink_v3_init(&ex, 1u); mink_v3_init(&ey, 1u); mink_v3_init(&ney, 1u);
    mink_v3_init(&az, 1u); mink_v3_init(&naz, 1u);
    nfe_init(&R_nf, 1u); nfe_set_rat(&R_nf, 1u, &R);
    nfe_set_rat(&c_bot.x, 1u, &cx); nfe_set_rat(&c_bot.y, 1u, &cy); nfe_set_rat(&c_bot.z, 1u, &z0m);
    nfe_set_rat(&c_top.x, 1u, &cx); nfe_set_rat(&c_top.y, 1u, &cy); nfe_set_rat(&c_top.z, 1u, &z1p);
    mink_v3_set_i64(&ex, 1u, 1, 0, 0); mink_v3_set_i64(&ey, 1u, 0, 1, 0); mink_v3_set_i64(&ney, 1u, 0, -1, 0);
    mink_v3_set_i64(&az, 1u, 0, 0, 1); mink_v3_set_i64(&naz, 1u, 0, 0, -1);

    mink_raw_add_disk_face(&raw, &c_bot, &ex, &ney, &naz, &R_nf);
    mink_raw_add_disk_face(&raw, &c_top, &ex, &ey,  &az,  &R_nf);

    mink_v3_clear(&c_bot); mink_v3_clear(&c_top);
    mink_v3_clear(&ex); mink_v3_clear(&ey); mink_v3_clear(&ney);
    mink_v3_clear(&az); mink_v3_clear(&naz); nfe_clear(&R_nf);
    br_clear(&R_plus_r); br_clear(&z0m); br_clear(&z1p);

    return mink_raw_finalize_certified(out, &raw);
}

u64 brep_minkowski_make_rounded_cyl_z_i64(BrepShell *out,
                                          i64 cx, i64 cy, i64 z0, i64 z1,
                                          i64 R, i64 r_num, i64 r_den) {
    if (r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat rcx, rcy, rz0, rz1, rR, rr;
    br_init(&rcx); br_init(&rcy); br_init(&rz0); br_init(&rz1); br_init(&rR); br_init(&rr);
    br_set_i64(&rcx, cx, 1); br_set_i64(&rcy, cy, 1);
    br_set_i64(&rz0, z0, 1); br_set_i64(&rz1, z1, 1);
    br_set_i64(&rR, R, 1); br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_make_rounded_cyl_z_rat(out, rcx, rcy, rz0, rz1, rR, rr);
    br_clear(&rcx); br_clear(&rcy); br_clear(&rz0); br_clear(&rz1); br_clear(&rR); br_clear(&rr);
    return rc;
}

/* ============================================================================
 * 5. Exact Primitive Recognizers & General Dilation A (+) B_r
 * ============================================================================ */

static bool mink_detect_axis_box_rat(const BrepShell *sh,
                                     BrepBigRat *x0, BrepBigRat *y0, BrepBigRat *z0,
                                     BrepBigRat *x1, BrepBigRat *y1, BrepBigRat *z1) {
    if (!sh || sh->nf.deg != 1u || sh->n_sheets != 1u || sh->n_faces < 6u || sh->n_gverts < 8u) return false;
    if (!mink_shell_is_all_planar(sh)) return false;

    BrepBigRat bmin[3], bmax[3], v[3];
    for (int c = 0; c < 3; c++) { br_init(&bmin[c]); br_init(&bmax[c]); br_init(&v[c]); }
    for (u32 i = 0; i < sh->n_gverts; i++) {
        if (!sh->gverts[i].x.is_nf || !sh->gverts[i].y.is_nf || !sh->gverts[i].z.is_nf) {
            for (int c = 0; c < 3; c++) { br_clear(&bmin[c]); br_clear(&bmax[c]); br_clear(&v[c]); }
            return false;
        }
        mink_nfe_to_rat(&v[0], &sh->gverts[i].x.val);
        mink_nfe_to_rat(&v[1], &sh->gverts[i].y.val);
        mink_nfe_to_rat(&v[2], &sh->gverts[i].z.val);
        for (int c = 0; c < 3; c++) {
            if (i == 0u || br_cmp(&v[c], &bmin[c]) < 0) br_copy(&bmin[c], &v[c]);
            if (i == 0u || br_cmp(&v[c], &bmax[c]) > 0) br_copy(&bmax[c], &v[c]);
        }
    }

    bool seen[6] = {false};
    bool ok = true;
    BrepBigRat coord; br_init(&coord);
    for (u32 fi = 0; fi < sh->n_faces && ok; fi++) {
        const BrepSurf *s = &sh->surfs[sh->faces[fi].surf_id];
        BrepVec3Nf n; mink_v3_init(&n, 1u);
        mink_face_outward_normal_nf(&n, sh, fi);
        int nz = (!nfe_is_zero(&n.x)) + (!nfe_is_zero(&n.y)) + (!nfe_is_zero(&n.z));
        if (nz != 1) { ok = false; }
        else if (!nfe_is_zero(&n.x)) {
            bool pos = (nfe_sgn(&sh->nf, &n.x) > 0);
            mink_nfe_to_rat(&coord, &s->origin.x);
            if (br_cmp(&coord, pos ? &bmax[0] : &bmin[0]) != 0) ok = false;
            else seen[pos ? 1 : 0] = true;
        } else if (!nfe_is_zero(&n.y)) {
            bool pos = (nfe_sgn(&sh->nf, &n.y) > 0);
            mink_nfe_to_rat(&coord, &s->origin.y);
            if (br_cmp(&coord, pos ? &bmax[1] : &bmin[1]) != 0) ok = false;
            else seen[pos ? 3 : 2] = true;
        } else {
            bool pos = (nfe_sgn(&sh->nf, &n.z) > 0);
            mink_nfe_to_rat(&coord, &s->origin.z);
            if (br_cmp(&coord, pos ? &bmax[2] : &bmin[2]) != 0) ok = false;
            else seen[pos ? 5 : 4] = true;
        }
        mink_v3_clear(&n);
    }
    br_clear(&coord);
    for (int k = 0; k < 6; k++) if (!seen[k]) ok = false;
    if (ok) {
        br_copy(x0, &bmin[0]); br_copy(y0, &bmin[1]); br_copy(z0, &bmin[2]);
        br_copy(x1, &bmax[0]); br_copy(y1, &bmax[1]); br_copy(z1, &bmax[2]);
    }
    for (int c = 0; c < 3; c++) { br_clear(&bmin[c]); br_clear(&bmax[c]); br_clear(&v[c]); }
    return ok;
}

static bool mink_detect_rounded_box_rat(const BrepShell *sh,
                                        BrepBigRat *x0, BrepBigRat *y0, BrepBigRat *z0,
                                        BrepBigRat *x1, BrepBigRat *y1, BrepBigRat *z1,
                                        BrepBigRat *r_out) {
    if (!sh || sh->nf.deg != 1u || sh->n_sheets != 1u || sh->n_faces != 26u) return false;
    u32 n_pl = 0u, n_cy = 0u, n_sp = 0u;
    BrepBigRat rad, tmp; br_init(&rad); br_init(&tmp);
    bool has_rad = false, ok = true;
    BrepBigRat bmin[3], bmax[3];
    for (int c = 0; c < 3; c++) { br_init(&bmin[c]); br_init(&bmax[c]); }
    bool has_pl[6] = {false};

    for (u32 fi = 0; fi < sh->n_faces && ok; fi++) {
        const BrepFace *f = &sh->faces[fi];
        const BrepSurf *s = &sh->surfs[f->surf_id];
        if (f->orient * s->orient <= 0) { ok = false; break; }
        if (s->kind == BREP_SURF_PLANE) {
            n_pl++;
            int nz = (!nfe_is_zero(&s->axis.x)) + (!nfe_is_zero(&s->axis.y)) + (!nfe_is_zero(&s->axis.z));
            if (nz != 1) { ok = false; break; }
            if (!nfe_is_zero(&s->axis.x)) {
                bool pos = nfe_sgn(&sh->nf, &s->axis.x) > 0;
                mink_nfe_to_rat(pos ? &bmax[0] : &bmin[0], &s->origin.x);
                has_pl[pos ? 1 : 0] = true;
            } else if (!nfe_is_zero(&s->axis.y)) {
                bool pos = nfe_sgn(&sh->nf, &s->axis.y) > 0;
                mink_nfe_to_rat(pos ? &bmax[1] : &bmin[1], &s->origin.y);
                has_pl[pos ? 3 : 2] = true;
            } else {
                bool pos = nfe_sgn(&sh->nf, &s->axis.z) > 0;
                mink_nfe_to_rat(pos ? &bmax[2] : &bmin[2], &s->origin.z);
                has_pl[pos ? 5 : 4] = true;
            }
        } else if (s->kind == BREP_SURF_CYLINDER || s->kind == BREP_SURF_SPHERE) {
            if (s->kind == BREP_SURF_CYLINDER) n_cy++; else n_sp++;
            mink_nfe_to_rat(&tmp, &s->r_major);
            if (!has_rad) { br_copy(&rad, &tmp); has_rad = true; }
            else if (br_cmp(&rad, &tmp) != 0) ok = false;
        } else {
            ok = false;
        }
    }
    for (int k = 0; k < 6; k++) if (!has_pl[k]) ok = false;
    if (ok && n_pl == 6u && n_cy == 12u && n_sp == 8u && has_rad && rad.num.sign > 0) {
        br_add(x0, &bmin[0], &rad); br_sub(x1, &bmax[0], &rad);
        br_add(y0, &bmin[1], &rad); br_sub(y1, &bmax[1], &rad);
        br_add(z0, &bmin[2], &rad); br_sub(z1, &bmax[2], &rad);
        br_copy(r_out, &rad);
        BrepBigRat dx, dy, dz; br_init(&dx); br_init(&dy); br_init(&dz);
        br_sub(&dx, x1, x0); br_sub(&dy, y1, y0); br_sub(&dz, z1, z0);
        if (dx.num.sign <= 0 || dy.num.sign <= 0 || dz.num.sign <= 0) ok = false;
        br_clear(&dx); br_clear(&dy); br_clear(&dz);
    } else {
        ok = false;
    }
    br_clear(&rad); br_clear(&tmp);
    for (int c = 0; c < 3; c++) { br_clear(&bmin[c]); br_clear(&bmax[c]); }
    return ok;
}

static bool mink_detect_sphere_rat(const BrepShell *sh, BrepBigRat c_out[3], BrepBigRat *R_out) {
    if (!sh || sh->nf.deg != 1u || sh->n_sheets != 1u || sh->n_faces == 0u) return false;
    const BrepSurf *s0 = &sh->surfs[sh->faces[0].surf_id];
    if (s0->kind != BREP_SURF_SPHERE) return false;
    for (u32 fi = 1u; fi < sh->n_faces; fi++) {
        const BrepSurf *s = &sh->surfs[sh->faces[fi].surf_id];
        if (s->kind != BREP_SURF_SPHERE) return false;
        if (!mink_v3_equal(&sh->nf, &s->origin, &s0->origin)) return false;
        BrepNfElem diff; nfe_init(&diff, 1u);
        nfe_sub(&diff, &sh->nf, &s->r_major, &s0->r_major);
        bool eq = nfe_is_zero(&diff);
        nfe_clear(&diff);
        if (!eq) return false;
    }
    return mink_nfe_to_rat(&c_out[0], &s0->origin.x) &&
           mink_nfe_to_rat(&c_out[1], &s0->origin.y) &&
           mink_nfe_to_rat(&c_out[2], &s0->origin.z) &&
           mink_nfe_to_rat(R_out, &s0->r_major);
}

static bool mink_detect_cyl_z_rat(const BrepShell *sh,
                                  BrepBigRat *cx, BrepBigRat *cy,
                                  BrepBigRat *z0, BrepBigRat *z1, BrepBigRat *R) {
    if (!sh || sh->nf.deg != 1u || sh->n_sheets != 1u || sh->n_faces != 6u) return false;
    const BrepSurf *c0 = NULL;
    u32 n_cyl = 0u, n_pl = 0u;
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepSurf *s = &sh->surfs[sh->faces[fi].surf_id];
        if (s->kind == BREP_SURF_CYLINDER) {
            if (!nfe_is_zero(&s->axis.x) || !nfe_is_zero(&s->axis.y) || nfe_sgn(&sh->nf, &s->axis.z) <= 0) return false;
            if (!c0) c0 = s;
            else {
                BrepNfElem d1, d2, d3; nfe_init(&d1, 1u); nfe_init(&d2, 1u); nfe_init(&d3, 1u);
                nfe_sub(&d1, &sh->nf, &s->origin.x, &c0->origin.x);
                nfe_sub(&d2, &sh->nf, &s->origin.y, &c0->origin.y);
                nfe_sub(&d3, &sh->nf, &s->r_major, &c0->r_major);
                bool ok = nfe_is_zero(&d1) && nfe_is_zero(&d2) && nfe_is_zero(&d3);
                nfe_clear(&d1); nfe_clear(&d2); nfe_clear(&d3);
                if (!ok) return false;
            }
            n_cyl++;
        } else if (s->kind == BREP_SURF_PLANE) {
            if (!nfe_is_zero(&s->axis.x) || !nfe_is_zero(&s->axis.y)) return false;
            n_pl++;
        } else {
            return false;
        }
    }
    if (!c0 || n_cyl != 4u || n_pl != 2u) return false;
    return mink_nfe_to_rat(cx, &c0->origin.x) &&
           mink_nfe_to_rat(cy, &c0->origin.y) &&
           mink_nfe_to_rat(z0, &c0->z0) &&
           mink_nfe_to_rat(z1, &c0->z1) &&
           mink_nfe_to_rat(R, &c0->r_major);
}

/* Recognize a single-sheet convex Z-extruded rational polygon prism (top +Z, bottom -Z, all side walls vertical). */
static bool mink_detect_convex_prism_z_rat(const BrepShell *sh,
                                           BrepBigRat **xs_out, BrepBigRat **ys_out, u32 *n_out,
                                           BrepBigRat *z0_out, BrepBigRat *z1_out) {
    if (!sh || sh->nf.deg != 1u || sh->n_sheets != 1u || sh->n_faces < 5u) return false;
    if (!mink_shell_is_all_planar(sh)) return false;
    u32 top_fi = UINT32_MAX, bot_fi = UINT32_MAX;
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        BrepVec3Nf n; mink_v3_init(&n, 1u);
        mink_face_outward_normal_nf(&n, sh, fi);
        bool z_only = nfe_is_zero(&n.x) && nfe_is_zero(&n.y) && !nfe_is_zero(&n.z);
        bool vert = nfe_is_zero(&n.z);
        if (z_only) {
            if (nfe_sgn(&sh->nf, &n.z) > 0) {
                if (top_fi != UINT32_MAX) { mink_v3_clear(&n); return false; }
                top_fi = fi;
            } else {
                if (bot_fi != UINT32_MAX) { mink_v3_clear(&n); return false; }
                bot_fi = fi;
            }
        } else if (!vert) {
            mink_v3_clear(&n);
            return false;
        }
        mink_v3_clear(&n);
    }
    if (top_fi == UINT32_MAX || bot_fi == UINT32_MAX) return false;
    if (sh->faces[top_fi].n_loops != 1u || sh->faces[bot_fi].n_loops != 1u) return false;

    /* Walk 3D half-edge cycle of top face to extract ordered CCW polygon vertices */
    u32 start_he = UINT32_MAX;
    for (u32 h = 0; h < sh->n_hes; h++) {
        if (sh->hes[h].face_id == top_fi && sh->hes[h].loop_idx == 0u) { start_he = h; break; }
    }
    if (start_he == UINT32_MAX) return false;

    u32 cap = 16u, nv = 0u;
    u32 *gvs = (u32 *)mink_xcalloc(cap, sizeof(u32));
    u32 cur = start_he, guard = 0u;
    do {
        if (nv == cap) { cap *= 2u; gvs = (u32 *)mink_xrealloc(gvs, (size_t)cap * sizeof(u32)); }
        gvs[nv++] = sh->hes[cur].src_geom_vert;
        cur = sh->hes[cur].next_he;
    } while (cur != start_he && guard++ <= sh->n_hes);

    if (nv < 3u || cur != start_he) { free(gvs); return false; }

    /* Extract z0 from bottom face origin and z1 from top face vertex */
    mink_nfe_to_rat(z0_out, &sh->surfs[sh->faces[bot_fi].surf_id].origin.z);
    mink_nfe_to_rat(z1_out, &sh->surfs[sh->faces[top_fi].surf_id].origin.z);

    /* Deduplicate collinear vertices along top polygon loop (in case imprinted vertices exist!) */
    BrepBigRat *xs_raw = (BrepBigRat *)mink_xcalloc(nv, sizeof(BrepBigRat));
    BrepBigRat *ys_raw = (BrepBigRat *)mink_xcalloc(nv, sizeof(BrepBigRat));
    for (u32 i = 0; i < nv; i++) {
        br_init(&xs_raw[i]); br_init(&ys_raw[i]);
        if (!sh->gverts[gvs[i]].x.is_nf || !sh->gverts[gvs[i]].y.is_nf) {
            for (u32 j = 0; j <= i; j++) { br_clear(&xs_raw[j]); br_clear(&ys_raw[j]); }
            free(xs_raw); free(ys_raw); free(gvs);
            return false;
        }
        mink_nfe_to_rat(&xs_raw[i], &sh->gverts[gvs[i]].x.val);
        mink_nfe_to_rat(&ys_raw[i], &sh->gverts[gvs[i]].y.val);
    }
    free(gvs);

    BrepBigRat *xs = (BrepBigRat *)mink_xcalloc(nv, sizeof(BrepBigRat));
    BrepBigRat *ys = (BrepBigRat *)mink_xcalloc(nv, sizeof(BrepBigRat));
    u32 nc = 0u;
    for (u32 i = 0; i < nv; i++) {
        u32 ip = (i + nv - 1u) % nv, in = (i + 1u) % nv;
        BrepBigRat dx0, dy0, dx1, dy1, p1, p2, cr;
        br_init(&dx0); br_init(&dy0); br_init(&dx1); br_init(&dy1);
        br_init(&p1); br_init(&p2); br_init(&cr);
        br_sub(&dx0, &xs_raw[i], &xs_raw[ip]); br_sub(&dy0, &ys_raw[i], &ys_raw[ip]);
        br_sub(&dx1, &xs_raw[in], &xs_raw[i]); br_sub(&dy1, &ys_raw[in], &ys_raw[i]);
        br_mul(&p1, &dx0, &dy1); br_mul(&p2, &dy0, &dx1); br_sub(&cr, &p1, &p2);
        bool keep = (cr.num.sign != 0);
        br_clear(&dx0); br_clear(&dy0); br_clear(&dx1); br_clear(&dy1);
        br_clear(&p1); br_clear(&p2); br_clear(&cr);
        if (keep) {
            br_init(&xs[nc]); br_copy(&xs[nc], &xs_raw[i]);
            br_init(&ys[nc]); br_copy(&ys[nc], &ys_raw[i]);
            nc++;
        }
    }
    for (u32 i = 0; i < nv; i++) { br_clear(&xs_raw[i]); br_clear(&ys_raw[i]); }
    free(xs_raw); free(ys_raw);
    if (nc < 3u) {
        for (u32 i = 0; i < nc; i++) { br_clear(&xs[i]); br_clear(&ys[i]); }
        free(xs); free(ys);
        return false;
    }
    *xs_out = xs; *ys_out = ys; *n_out = nc;
    return true;
}

/* Dilate a SINGLE convex polyhedron/primitive by B_r. */
static u64 mink_dilate_single_convex_rat(BrepShell *out, const BrepShell *sh, BrepBigRat r) {
    BrepBigRat x0, y0, z0, x1, y1, z1;
    br_init(&x0); br_init(&y0); br_init(&z0);
    br_init(&x1); br_init(&y1); br_init(&z1);
    if (mink_detect_axis_box_rat(sh, &x0, &y0, &z0, &x1, &y1, &z1)) {
        u64 rc = brep_minkowski_make_rounded_box_rat(out, x0, y0, z0, x1, y1, z1, r);
        br_clear(&x0); br_clear(&y0); br_clear(&z0); br_clear(&x1); br_clear(&y1); br_clear(&z1);
        return rc;
    }
    br_clear(&x0); br_clear(&y0); br_clear(&z0); br_clear(&x1); br_clear(&y1); br_clear(&z1);

    BrepBigRat sc[3], sR;
    for (int c = 0; c < 3; c++) br_init(&sc[c]);
    br_init(&sR);
    if (mink_detect_sphere_rat(sh, sc, &sR)) {
        BrepBigRat nr; br_init(&nr); br_add(&nr, &sR, &r);
        BrepNfElem cx, cy, cz, rn;
        nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&cz, 1u); nfe_init(&rn, 1u);
        nfe_set_rat(&cx, 1u, &sc[0]); nfe_set_rat(&cy, 1u, &sc[1]);
        nfe_set_rat(&cz, 1u, &sc[2]); nfe_set_rat(&rn, 1u, &nr);
        u64 rc = brep_make_sphere_nf(out, BREP_NF_Q, cx, cy, cz, rn);
        nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&rn);
        br_clear(&nr); br_clear(&sR);
        for (int c = 0; c < 3; c++) br_clear(&sc[c]);
        if (rc != BREP_OK) brep_shell_free(out);
        return rc;
    }
    br_clear(&sR);
    for (int c = 0; c < 3; c++) br_clear(&sc[c]);

    BrepBigRat ccx, ccy, cz0, cz1, cR;
    br_init(&ccx); br_init(&ccy); br_init(&cz0); br_init(&cz1); br_init(&cR);
    if (mink_detect_cyl_z_rat(sh, &ccx, &ccy, &cz0, &cz1, &cR)) {
        u64 rc = brep_minkowski_make_rounded_cyl_z_rat(out, ccx, ccy, cz0, cz1, cR, r);
        br_clear(&ccx); br_clear(&ccy); br_clear(&cz0); br_clear(&cz1); br_clear(&cR);
        return rc;
    }
    br_clear(&ccx); br_clear(&ccy); br_clear(&cz0); br_clear(&cz1); br_clear(&cR);

    BrepBigRat *pxs = NULL, *pys = NULL, pz0, pz1;
    u32 npv = 0u;
    br_init(&pz0); br_init(&pz1);
    if (mink_detect_convex_prism_z_rat(sh, &pxs, &pys, &npv, &pz0, &pz1)) {
        u64 rc = brep_minkowski_make_rounded_prism_z_rat(out, pxs, pys, npv, pz0, pz1, r);
        for (u32 i = 0; i < npv; i++) { br_clear(&pxs[i]); br_clear(&pys[i]); }
        free(pxs); free(pys);
        br_clear(&pz0); br_clear(&pz1);
        return rc;
    }
    br_clear(&pz0); br_clear(&pz1);
    return BREP_ERR_UNSUPPORTED;
}

u64 brep_minkowski_dilate_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                              BrepBigRat r, BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || r.num.sign <= 0) return BREP_ERR_DEGENERATE;

    /* Fast path: single analytical primitive (box, sphere, Z-cylinder, convex Z-prism) */
    u64 fast_rc = mink_dilate_single_convex_rat(out, sh, r);
    if (fast_rc == BREP_OK) {
        if (rep) rep->n_convex_parts = 1u;
        return mink_verify_or_free(ctx, out, rep);
    }

    /* Non-convex polyhedron: exact convex decomposition + per-piece analytical dilation + certified union */
    BrepShell *parts = NULL;
    u32 n_parts = 0u;
    u64 rc = brep_minkowski_decompose_convex(ctx, sh, &parts, &n_parts);
    if (rc != BREP_OK || n_parts == 0u) {
        brep_minkowski_free_parts(parts, n_parts);
        return rc ? rc : BREP_ERR_UNSUPPORTED;
    }
    if (rep) rep->n_convex_parts = n_parts;

    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    bool have_acc = false;
    for (u32 i = 0; i < n_parts && rc == BREP_OK; i++) {
        BrepShell dil_i;
        rc = mink_dilate_single_convex_rat(&dil_i, &parts[i], r);
        if (rc != BREP_OK) break;
        if (!have_acc) {
            acc = dil_i;
            have_acc = true;
        } else {
            BrepShell next_acc;
            rc = mink_certified_boolean(ctx, &next_acc, &acc, &dil_i, BREP_OP_UNION, rep);
            brep_shell_free(&acc);
            brep_shell_free(&dil_i);
            have_acc = (rc == BREP_OK);
            if (rc == BREP_OK) acc = next_acc;
        }
    }
    brep_minkowski_free_parts(parts, n_parts);
    if (rc != BREP_OK || !have_acc) {
        if (have_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_dilate_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                              i64 r_num, i64 r_den, BrepMinkowskiReport *rep) {
    if (r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat rr; br_init(&rr); br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_dilate_rat(ctx, out, sh, rr, rep);
    br_clear(&rr);
    return rc;
}
