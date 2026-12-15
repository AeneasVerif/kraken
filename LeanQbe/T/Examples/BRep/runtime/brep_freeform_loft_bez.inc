/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_freeform_loft_bez.inc — Op 4 (`GroupLoft`: multi-section ruled BrepShell
 * & smooth C^2 rational Bezier lofts) and Op 5 (`EntityBezier2D`: mixed
 * Line+Arc+Bezier2D freeform & Boolean-ready BrepShell extrusions).
 * Included directly inside `brep_freeform.c`.
 */

/* ============================================================================
 * 4. Op 4a & 4b: `brep_loft_profiles_shell` & `brep_loft_profiles_smooth`
 * ============================================================================ */

static void ff_wp_map_2d(const BrepFfWorkplane *wp, double u, double v, double out3[3]) {
    for (int c = 0; c < 3; c++) out3[c] = wp->origin[c] + u * wp->u_vec[c] + v * wp->v_vec[c];
}

/* Resample a closed 2D polygon by arc length into exactly M vertices (preserving corners when M is a multiple!). */
static void ff_resample_poly2d(const double (*in)[2], u32 n_in, u32 M, double (*out)[2]) {
    if (n_in == M) { memcpy(out, in, (size_t)M * sizeof(double[2])); return; }
    if (M > n_in && (M % n_in) == 0u) {
        u32 sub = M / n_in;
        u32 w = 0u;
        for (u32 i = 0; i < n_in; i++) {
            u32 j = (i + 1u) % n_in;
            for (u32 s = 0; s < sub; s++) {
                double t = (double)s / (double)sub;
                out[w][0] = in[i][0] + t * (in[j][0] - in[i][0]);
                out[w][1] = in[i][1] + t * (in[j][1] - in[i][1]);
                w++;
            }
        }
        return;
    }
    double *cum = (double *)ff_xcalloc(n_in + 1u, sizeof(double));
    for (u32 i = 0; i < n_in; i++) {
        u32 j = (i + 1u) % n_in;
        cum[i + 1u] = cum[i] + hypot(in[j][0] - in[i][0], in[j][1] - in[i][1]);
    }
    double perim = cum[n_in];
    for (u32 k = 0; k < M; k++) {
        double target = perim * ((double)k / (double)M);
        u32 e = 0u;
        while (e + 1u < n_in && cum[e + 1u] < target) e++;
        double seg_l = cum[e + 1u] - cum[e];
        double f = (seg_l > 1e-15) ? ((target - cum[e]) / seg_l) : 0.0;
        u32 en = (e + 1u) % n_in;
        out[k][0] = in[e][0] + f * (in[en][0] - in[e][0]);
        out[k][1] = in[e][1] + f * (in[en][1] - in[e][1]);
    }
    free(cum);
}

static bool ff_quad_coplanar_q(const BrepBigRat q[4][3]) {
    BrepNumField nf; nf_init_field(&nf, BREP_NF_Q);
    BrepVec3Nf a, b, c, d, e1, e2, e3, cr;
    ff_v3_init(&a, 1u); ff_v3_init(&b, 1u); ff_v3_init(&c, 1u); ff_v3_init(&d, 1u);
    ff_v3_init(&e1, 1u); ff_v3_init(&e2, 1u); ff_v3_init(&e3, 1u); ff_v3_init(&cr, 1u);
    ff_v3_set_rat3(&a, 1u, q[0]); ff_v3_set_rat3(&b, 1u, q[1]);
    ff_v3_set_rat3(&c, 1u, q[2]); ff_v3_set_rat3(&d, 1u, q[3]);
    ff_v3_sub(&e1, &nf, &b, &a); ff_v3_sub(&e2, &nf, &c, &a); ff_v3_sub(&e3, &nf, &d, &a);
    ff_v3_cross(&cr, &nf, &e1, &e2);
    BrepNfElem det; nfe_init(&det, 1u);
    ff_v3_dot(&det, &nf, &cr, &e3);
    bool cop = nfe_is_zero(&det);
    nfe_clear(&det);
    ff_v3_clear(&a); ff_v3_clear(&b); ff_v3_clear(&c); ff_v3_clear(&d);
    ff_v3_clear(&e1); ff_v3_clear(&e2); ff_v3_clear(&e3); ff_v3_clear(&cr);
    nf_clear_field(&nf);
    return cop;
}

u64 brep_loft_profiles_shell(BrepCtx *ctx,
                             BrepShell *out,
                             const BrepLoftSection *sections,
                             u32 n_sections,
                             u32 circle_segs,
                             BrepFfReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!ctx || !out || !sections || n_sections < 2u) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid loft args"); }
        return BREP_ERR_DEGENERATE;
    }
    for (u32 s = 0; s < n_sections; s++) {
        if (!ff_wp_valid(&sections[s].wp) || !ff_loop_valid(&sections[s].profile)) {
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid section %u workplane or profile", s); }
            return BREP_ERR_DEGENERATE;
        }
    }
    if (circle_segs < 8u) circle_segs = 16u;

    /* Preserve exact non-collinear vertices per section (zero artificial T-junctions on flat sides!) */
    double (**sec3)[3] = (double (**)[3])ff_xcalloc(n_sections, sizeof(double (*)[3]));
    u32 *sec_n = (u32 *)ff_xcalloc(n_sections, sizeof(u32));
    double (*cents)[3] = (double (*)[3])ff_xcalloc(n_sections, sizeof(double[3]));
    for (u32 s = 0; s < n_sections; s++) {
        double (*raw2)[2] = NULL;
        u32 rn = 0u;
        if (!ff_sample_loop_to_poly2d(&sections[s].profile, circle_segs, &raw2, &rn)) {
            for (u32 k = 0; k < s; k++) free(sec3[k]);
            free(sec3); free(sec_n); free(cents);
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "section %u sampling failed", s); }
            return BREP_ERR_DEGENERATE;
        }
        sec3[s] = (double (*)[3])ff_xcalloc(rn, sizeof(double[3]));
        sec_n[s] = rn;
        for (u32 k = 0; k < rn; k++) {
            ff_wp_map_2d(&sections[s].wp, raw2[k][0], raw2[k][1], sec3[s][k]);
            for (int c = 0; c < 3; c++) cents[s][c] += sec3[s][k][c] / (double)rn;
        }
        free(raw2);
    }

    /* P1-8: Validate strict monotonic progression along loft axis & per-section normal consistency! */
    double ldir[3] = {
        cents[n_sections - 1u][0] - cents[0][0],
        cents[n_sections - 1u][1] - cents[0][1],
        cents[n_sections - 1u][2] - cents[0][2]
    };
    double ldir_u[3];
    if (!ff_unit3(ldir, ldir_u)) {
        for (u32 s = 0; s < n_sections; s++) free(sec3[s]);
        free(sec3); free(sec_n); free(cents);
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "degenerate zero-length loft span"); }
        return BREP_ERR_DEGENERATE;
    }
    bool mono_ok = true;
    for (u32 s = 1u; s < n_sections; s++) {
        double step[3] = { cents[s][0] - cents[s - 1u][0], cents[s][1] - cents[s - 1u][1], cents[s][2] - cents[s - 1u][2] };
        if (ff_dot3(step, ldir_u) <= 1e-5) { mono_ok = false; break; }
    }
    /* All section workplane normals must agree in sign with section 0 (no flipped/folded sections!) */
    double sgn0 = ff_dot3(sections[0].wp.normal, ldir_u);
    if (fabs(sgn0) <= 1e-3) mono_ok = false;
    for (u32 s = 1u; s < n_sections && mono_ok; s++) {
        double sgns = ff_dot3(sections[s].wp.normal, ldir_u);
        if (sgns * sgn0 <= 1e-6) mono_ok = false;
    }
    free(cents);
    if (!mono_ok) {
        for (u32 s = 0; s < n_sections; s++) free(sec3[s]);
        free(sec3); free(sec_n);
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "non-monotonic or inverted loft section orientation"); }
        return BREP_ERR_DEGENERATE;
    }
    if (sgn0 < 0.0) {
        for (u32 s = 0; s < n_sections; s++) {
            u32 m = sec_n[s];
            for (u32 k = 0; k < m / 2u; k++) {
                double t[3]; memcpy(t, sec3[s][k], 24); memcpy(sec3[s][k], sec3[s][m - 1u - k], 24); memcpy(sec3[s][m - 1u - k], t, 24);
            }
        }
    }

    /* Optimal cyclic alignment between consecutive sections to minimize twist */
    for (u32 s = 1u; s < n_sections; s++) {
        u32 na = sec_n[s - 1u], nb = sec_n[s];
        u32 best_sh = 0u;
        double best_cost = 1e300;
        for (u32 sh = 0; sh < nb; sh++) {
            double cost = 0.0;
            u32 nchk = (na > nb) ? na : nb;
            for (u32 k = 0; k < nchk; k++) {
                u32 ia = (k * na) / nchk;
                u32 ib = ((k * nb) / nchk + sh) % nb;
                double d = ff_dist3(sec3[s - 1u][ia], sec3[s][ib]);
                cost += d * d;
            }
            if (cost < best_cost) { best_cost = cost; best_sh = sh; }
        }
        if (best_sh > 0u) {
            double (*rot)[3] = (double (*)[3])ff_xcalloc(nb, sizeof(double[3]));
            for (u32 k = 0; k < nb; k++) memcpy(rot[k], sec3[s][(k + best_sh) % nb], 24);
            free(sec3[s]); sec3[s] = rot;
        }
    }

    /* Snap every section's exact non-collinear vertices to compact Q^3 */
    BrepBigRat (**Q)[3] = (BrepBigRat (**)[3])ff_xcalloc(n_sections, sizeof(BrepBigRat (*)[3]));
    for (u32 s = 0; s < n_sections; s++) {
        Q[s] = (BrepBigRat (*)[3])ff_xcalloc(sec_n[s], sizeof(BrepBigRat[3]));
        for (u32 k = 0; k < sec_n[s]; k++) {
            for (int c = 0; c < 3; c++) { br_init(&Q[s][k][c]); ff_br_snap(&Q[s][k][c], sec3[s][k][c], 1024LL); }
        }
        free(sec3[s]);
    }
    free(sec3);

    BrepShell raw;
    brep_shell_init(&raw, BREP_NF_Q);
    bool ok = true;
    for (u32 s = 0; s + 1u < n_sections && ok; s++) {
        u32 na = sec_n[s], nb = sec_n[s + 1u];
        if (na == nb) {
            for (u32 k = 0; k < na && ok; k++) {
                u32 kn = (k + 1u) % na;
                BrepBigRat q[4][3];
                for (int c = 0; c < 3; c++) {
                    br_init(&q[0][c]); br_copy(&q[0][c], &Q[s][k][c]);
                    br_init(&q[1][c]); br_copy(&q[1][c], &Q[s][kn][c]);
                    br_init(&q[2][c]); br_copy(&q[2][c], &Q[s + 1u][kn][c]);
                    br_init(&q[3][c]); br_copy(&q[3][c], &Q[s + 1u][k][c]);
                }
                if (ff_quad_coplanar_q(q)) {
                    ok &= ff_raw_add_planar_poly_q(&raw, q, 4u);
                } else {
                    BrepBigRat t1[3][3], t2[3][3];
                    for (int c = 0; c < 3; c++) {
                        br_init(&t1[0][c]); br_copy(&t1[0][c], &q[0][c]);
                        br_init(&t1[1][c]); br_copy(&t1[1][c], &q[1][c]);
                        br_init(&t1[2][c]); br_copy(&t1[2][c], &q[2][c]);
                        br_init(&t2[0][c]); br_copy(&t2[0][c], &q[0][c]);
                        br_init(&t2[1][c]); br_copy(&t2[1][c], &q[2][c]);
                        br_init(&t2[2][c]); br_copy(&t2[2][c], &q[3][c]);
                    }
                    ok &= ff_raw_add_planar_poly_q(&raw, t1, 3u);
                    ok &= ff_raw_add_planar_poly_q(&raw, t2, 3u);
                    for (int i = 0; i < 3; i++) for (int c = 0; c < 3; c++) { br_clear(&t1[i][c]); br_clear(&t2[i][c]); }
                }
                for (int i = 0; i < 4; i++) for (int c = 0; c < 3; c++) br_clear(&q[i][c]);
            }
        } else {
            /* Proportional advancing-front transition triangulation (zero T-junctions & zero collinear cap edges!) */
            u32 ia = 0u, ib = 0u;
            while ((ia < na || ib < nb) && ok) {
                bool adv_a = false;
                if (ia == na) adv_a = false;
                else if (ib == nb) adv_a = true;
                else adv_a = (((double)ia + 0.5) / (double)na <= ((double)ib + 0.5) / (double)nb);
                BrepBigRat tri[3][3];
                if (adv_a) {
                    u32 a0 = ia % na, a1 = (ia + 1u) % na, b0 = ib % nb;
                    for (int c = 0; c < 3; c++) {
                        br_init(&tri[0][c]); br_copy(&tri[0][c], &Q[s][a0][c]);
                        br_init(&tri[1][c]); br_copy(&tri[1][c], &Q[s][a1][c]);
                        br_init(&tri[2][c]); br_copy(&tri[2][c], &Q[s + 1u][b0][c]);
                    }
                    ia++;
                } else {
                    u32 a0 = ia % na, b0 = ib % nb, b1 = (ib + 1u) % nb;
                    for (int c = 0; c < 3; c++) {
                        br_init(&tri[0][c]); br_copy(&tri[0][c], &Q[s][a0][c]);
                        br_init(&tri[1][c]); br_copy(&tri[1][c], &Q[s + 1u][b1][c]);
                        br_init(&tri[2][c]); br_copy(&tri[2][c], &Q[s + 1u][b0][c]);
                    }
                    ib++;
                }
                ok &= ff_raw_add_planar_poly_q(&raw, tri, 3u);
                for (int i = 0; i < 3; i++) for (int c = 0; c < 3; c++) br_clear(&tri[i][c]);
            }
        }
    }

    /* Bottom cap (reversed -> outward -N) & Top cap (CCW -> outward +N) */
    u32 n0 = sec_n[0], nl = sec_n[n_sections - 1u];
    BrepBigRat (*cap0)[3] = (BrepBigRat (*)[3])ff_xcalloc(n0, sizeof(BrepBigRat[3]));
    for (u32 k = 0; k < n0; k++)
        for (int c = 0; c < 3; c++) { br_init(&cap0[k][c]); br_copy(&cap0[k][c], &Q[0][n0 - 1u - k][c]); }
    ok &= ff_raw_add_planar_poly_q(&raw, cap0, n0);
    for (u32 k = 0; k < n0; k++) for (int c = 0; c < 3; c++) br_clear(&cap0[k][c]);
    free(cap0);

    ok &= ff_raw_add_planar_poly_q(&raw, Q[n_sections - 1u], nl);

    for (u32 s = 0; s < n_sections; s++) {
        for (u32 k = 0; k < sec_n[s]; k++) for (int c = 0; c < 3; c++) br_clear(&Q[s][k][c]);
        free(Q[s]);
    }
    free(Q); free(sec_n);

    if (!ok) { brep_shell_free(&raw); return BREP_ERR_DEGENERATE; }
    u64 rc = ff_raw_finalize_certified(out, &raw);
    if (rc != BREP_OK) return rc;
    u64 vrc = ff_verify_shell_into_report(ctx, out, 0u, rep);
    if (vrc != BREP_OK) brep_shell_free(out);
    return vrc;
}

/* Smooth multi-section C^2 / Hermite rational Bezier loft (exact 8-seg circles + polygonal profiles!) */
u64 brep_loft_profiles_smooth(BrepCtx *ctx,
                              BrepFreeformSolid *out,
                              const BrepLoftSection *sections,
                              u32 n_sections,
                              BrepFfReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!out || !sections || n_sections < 2u) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid smooth loft args"); }
        return BREP_ERR_DEGENERATE;
    }
    /* P1-6 / P1-8: Strict per-section validation (rejects negative/NaN circle_radius, open loops, non-finite wps!) */
    for (u32 s = 0; s < n_sections; s++) {
        if (!ff_wp_valid(&sections[s].wp) || !ff_loop_valid(&sections[s].profile)) {
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid section %u profile or workplane", s); }
            return BREP_ERR_DEGENERATE;
        }
    }
    brep_freeform_solid_init(out, BREP_NF_Q);
    const BrepNumField *nf = &out->nf;

    const u32 M = 8u;
    bool has_circle = false;
    u32 first_circ = UINT32_MAX;
    for (u32 s = 0; s < n_sections; s++) {
        if (sections[s].profile.is_circle) { has_circle = true; if (first_circ == UINT32_MAX) first_circ = s; }
    }
    static const i64 w_circ[2][3] = { {4, 4, 5}, {5, 6, 8} };

    BrepFfRatCurve3 *wires = (BrepFfRatCurve3 *)ff_xcalloc((size_t)n_sections * M, sizeof(BrepFfRatCurve3));
    double (*w_pts3)[8][3] = (double (*)[8][3])ff_xcalloc(n_sections, sizeof(double[8][3]));
    double (*cents)[3] = (double (*)[3])ff_xcalloc(n_sections, sizeof(double[3]));
    BrepVec3Nf O_q, U_q, V_q, t1, t2;
    ff_v3_init(&O_q, 1u); ff_v3_init(&U_q, 1u); ff_v3_init(&V_q, 1u);
    ff_v3_init(&t1, 1u); ff_v3_init(&t2, 1u);
    BrepBigRat r1_2; br_init(&r1_2); br_set_i64(&r1_2, 1, 2);

    bool build_ok = true;
    for (u32 s = 0; s < n_sections && build_ok; s++) {
        ff_v3_set_snap(&O_q, 1u, sections[s].wp.origin, 10000LL);
        ff_v3_set_snap(&U_q, 1u, sections[s].wp.u_vec, 10000LL);
        ff_v3_set_snap(&V_q, 1u, sections[s].wp.v_vec, 10000LL);

        if (sections[s].profile.is_circle) {
            FfRatSeg2D c8[8];
            ff_make_circle_8seg_2d(sections[s].profile.circle_center[0],
                                   sections[s].profile.circle_center[1],
                                   sections[s].profile.circle_radius, false, c8);
            for (u32 k = 0; k < M; k++) {
                BrepFfRatCurve3 *wc = &wires[(size_t)s * M + k];
                ff_rcurve_init(wc, 1u, 2); wc->is_rational = true;
                for (int i = 0; i <= 2; i++) {
                    ff_v3_scale_rat(&t1, nf, &U_q, &c8[k].u[i]);
                    ff_v3_scale_rat(&t2, nf, &V_q, &c8[k].v[i]);
                    ff_v3_add(&wc->ctrl[i], nf, &t1, &t2);
                    ff_v3_add(&wc->ctrl[i], nf, &O_q, &wc->ctrl[i]);
                    br_copy(&wc->w[i], &c8[k].w[i]);
                }
                ff_v3_to_dbl(nf, &wc->ctrl[0], w_pts3[s][k]);
                for (int c = 0; c < 3; c++) cents[s][c] += w_pts3[s][k][c] / (double)M;
                ff_rseg2_clear(&c8[k]);
            }
        } else {
            double (*raw2)[2] = NULL;
            u32 rn = 0u;
            if (!ff_sample_loop_to_poly2d(&sections[s].profile, M, &raw2, &rn)) { build_ok = false; break; }
            double p8[8][2];
            ff_resample_poly2d(raw2, rn, M, p8);
            free(raw2);
            BrepVec3Nf pts3[8];
            for (u32 k = 0; k < M; k++) {
                ff_v3_init(&pts3[k], 1u);
                BrepBigRat uq, vq; br_init(&uq); br_init(&vq);
                ff_br_snap(&uq, p8[k][0], 10000LL); ff_br_snap(&vq, p8[k][1], 10000LL);
                ff_v3_scale_rat(&t1, nf, &U_q, &uq);
                ff_v3_scale_rat(&t2, nf, &V_q, &vq);
                ff_v3_add(&pts3[k], nf, &t1, &t2);
                ff_v3_add(&pts3[k], nf, &O_q, &pts3[k]);
                ff_v3_to_dbl(nf, &pts3[k], w_pts3[s][k]);
                for (int c = 0; c < 3; c++) cents[s][c] += w_pts3[s][k][c] / (double)M;
                br_clear(&uq); br_clear(&vq);
            }
            for (u32 k = 0; k < M; k++) {
                u32 kn = (k + 1u) % M;
                BrepFfRatCurve3 *wc = &wires[(size_t)s * M + k];
                ff_rcurve_init(wc, 1u, 2);
                wc->is_rational = has_circle;
                ff_v3_copy(&wc->ctrl[0], &pts3[k]);
                ff_v3_lerp_rat(&wc->ctrl[1], nf, &pts3[k], &pts3[kn], &r1_2);
                ff_v3_copy(&wc->ctrl[2], &pts3[kn]);
                for (int i = 0; i <= 2; i++) {
                    br_set_i64(&wc->w[i], has_circle ? w_circ[k & 1u][i] : 1, 1);
                }
            }
            for (u32 k = 0; k < M; k++) ff_v3_clear(&pts3[k]);
        }
    }
    ff_v3_clear(&O_q); ff_v3_clear(&U_q); ff_v3_clear(&V_q);
    ff_v3_clear(&t1); ff_v3_clear(&t2); br_clear(&r1_2);

    /* P1-8: Validate strict monotonic section progression & positive workplane normal alignment! */
    if (build_ok) {
        double ldir[3] = {
            cents[n_sections - 1u][0] - cents[0][0],
            cents[n_sections - 1u][1] - cents[0][1],
            cents[n_sections - 1u][2] - cents[0][2]
        };
        double ldir_u[3];
        if (!ff_unit3(ldir, ldir_u)) build_ok = false;
        for (u32 s = 1u; s < n_sections && build_ok; s++) {
            double step[3] = { cents[s][0] - cents[s - 1u][0], cents[s][1] - cents[s - 1u][1], cents[s][2] - cents[s - 1u][2] };
            if (ff_dot3(step, ldir_u) <= 1e-5) build_ok = false;
        }
        for (u32 s = 0; s < n_sections && build_ok; s++) {
            if (ff_dot3(sections[s].wp.normal, ldir_u) <= 1e-3) build_ok = false;
        }
    }

    /* P1-8: Cyclic start-index alignment across all sections (eliminates 135-deg twist on (-10,-10) square->circle!).
     * Step 1: If section 0 is polygonal and a circle section exists, align section 0 to the circle's k=0 axis.
     * Step 2: Align each section s=1..n-1 to section s-1 (circle sections rotate by even steps 0,2,4,6 to keep exact weights!). */
    if (build_ok) {
        if (first_circ != UINT32_MAX && first_circ > 0u && !sections[0].profile.is_circle) {
            u32 best_sh = 0u;
            double best_cost = 1e300;
            for (u32 sh = 0; sh < M; sh++) {
                double cost = 0.0;
                for (u32 k = 0; k < M; k++) {
                    double d = ff_dist3(w_pts3[0][(k + sh) % M], w_pts3[first_circ][k]);
                    cost += d * d;
                }
                if (cost < best_cost) { best_cost = cost; best_sh = sh; }
            }
            if (best_sh > 0u) {
                BrepFfRatCurve3 rot_w[8];
                double rot_p[8][3];
                for (u32 k = 0; k < M; k++) {
                    ff_rcurve_copy(&rot_w[k], &wires[(k + best_sh) % M], 1u);
                    for (int i = 0; i <= 2; i++) br_set_i64(&rot_w[k].w[i], w_circ[k & 1u][i], 1);
                    memcpy(rot_p[k], w_pts3[0][(k + best_sh) % M], 24);
                }
                for (u32 k = 0; k < M; k++) {
                    ff_rcurve_clear(&wires[k]);
                    wires[k] = rot_w[k];
                    memcpy(w_pts3[0][k], rot_p[k], 24);
                }
            }
        }
        for (u32 s = 1u; s < n_sections; s++) {
            u32 step_sh = sections[s].profile.is_circle ? 2u : 1u;
            u32 best_sh = 0u;
            double best_cost = 1e300;
            for (u32 sh = 0; sh < M; sh += step_sh) {
                double cost = 0.0;
                for (u32 k = 0; k < M; k++) {
                    double d = ff_dist3(w_pts3[s - 1u][k], w_pts3[s][(k + sh) % M]);
                    cost += d * d;
                }
                if (cost < best_cost) { best_cost = cost; best_sh = sh; }
            }
            if (best_sh > 0u) {
                BrepFfRatCurve3 rot_w[8];
                double rot_p[8][3];
                for (u32 k = 0; k < M; k++) {
                    ff_rcurve_copy(&rot_w[k], &wires[(size_t)s * M + ((k + best_sh) % M)], 1u);
                    if (!sections[s].profile.is_circle) {
                        for (int i = 0; i <= 2; i++) br_set_i64(&rot_w[k].w[i], has_circle ? w_circ[k & 1u][i] : 1, 1);
                    }
                    memcpy(rot_p[k], w_pts3[s][(k + best_sh) % M], 24);
                }
                for (u32 k = 0; k < M; k++) {
                    ff_rcurve_clear(&wires[(size_t)s * M + k]);
                    wires[(size_t)s * M + k] = rot_w[k];
                    memcpy(w_pts3[s][k], rot_p[k], 24);
                }
            }
        }
    }
    free(w_pts3); free(cents);

    if (!build_ok) {
        for (u32 i = 0; i < n_sections * M; i++) ff_rcurve_clear(&wires[i]);
        free(wires); brep_freeform_solid_free(out);
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid, non-monotonic, or inverted smooth loft sections"); }
        return BREP_ERR_DEGENERATE;
    }

    /* Compute natural C^2 cubic spline tangents T[s] across s = 0..n_sections-1 for each (k, i) */
    u32 n_tiers = n_sections - 1u;
    BrepFfPatch *tiers = (BrepFfPatch *)ff_xcalloc((size_t)n_tiers * M, sizeof(BrepFfPatch));
    BrepVec3Nf *T = (BrepVec3Nf *)ff_xcalloc(n_sections, sizeof(BrepVec3Nf));
    for (u32 s = 0; s < n_sections; s++) ff_v3_init(&T[s], 1u);
    BrepBigRat r1_2q, r3_2q, r1_3q;
    br_init(&r1_2q); br_init(&r3_2q); br_init(&r1_3q);
    br_set_i64(&r1_2q, 1, 2); br_set_i64(&r3_2q, 3, 2); br_set_i64(&r1_3q, 1, 3);
    BrepVec3Nf ta, tb; ff_v3_init(&ta, 1u); ff_v3_init(&tb, 1u);

    for (u32 k = 0; k < M; k++) {
        for (u32 t = 0; t < n_tiers; t++) {
            BrepFfPatch *p = &tiers[(size_t)t * M + k];
            ff_patch_init(p, 1u, BREP_FF_PATCH_BEZIER);
            p->deg_u = 2;
            p->deg_v = (n_sections == 2u) ? 1 : 3;
            p->is_rational = has_circle;
        }
        for (int i = 0; i <= 2; i++) {
            const BrepBigRat *wi = &wires[k].w[i];
            if (n_sections == 2u) {
                BrepFfPatch *p = &tiers[k];
                ff_v3_copy(&p->ctrl[i][0], &wires[k].ctrl[i]);
                ff_v3_copy(&p->ctrl[i][1], &wires[M + k].ctrl[i]);
                br_copy(&p->w[i][0], wi); br_copy(&p->w[i][1], wi);
            } else {
                /* Exact natural C^2 spline for n_sections == 3; Catmull-Rom / natural C^1 for n > 3 */
                if (n_sections == 3u) {
                    const BrepVec3Nf *A = &wires[0u * M + k].ctrl[i];
                    const BrepVec3Nf *B = &wires[1u * M + k].ctrl[i];
                    const BrepVec3Nf *C = &wires[2u * M + k].ctrl[i];
                    ff_v3_sub(&ta, nf, C, A); ff_v3_scale_rat(&T[1], nf, &ta, &r1_2q);
                    ff_v3_sub(&ta, nf, B, A); ff_v3_scale_rat(&ta, nf, &ta, &r3_2q);
                    ff_v3_scale_rat(&tb, nf, &T[1], &r1_2q); ff_v3_sub(&T[0], nf, &ta, &tb);
                    ff_v3_sub(&ta, nf, C, B); ff_v3_scale_rat(&ta, nf, &ta, &r3_2q);
                    ff_v3_scale_rat(&tb, nf, &T[1], &r1_2q); ff_v3_sub(&T[2], nf, &ta, &tb);
                } else {
                    for (u32 s = 0; s < n_sections; s++) {
                        if (s == 0u) {
                            ff_v3_sub(&T[0], nf, &wires[1u * M + k].ctrl[i], &wires[0u * M + k].ctrl[i]);
                        } else if (s + 1u == n_sections) {
                            ff_v3_sub(&T[s], nf, &wires[s * M + k].ctrl[i], &wires[(s - 1u) * M + k].ctrl[i]);
                        } else {
                            ff_v3_sub(&ta, nf, &wires[(s + 1u) * M + k].ctrl[i], &wires[(s - 1u) * M + k].ctrl[i]);
                            ff_v3_scale_rat(&T[s], nf, &ta, &r1_2q);
                        }
                    }
                }
                for (u32 t = 0; t < n_tiers; t++) {
                    BrepFfPatch *p = &tiers[(size_t)t * M + k];
                    const BrepVec3Nf *P0 = &wires[(size_t)t * M + k].ctrl[i];
                    const BrepVec3Nf *P1 = &wires[(size_t)(t + 1u) * M + k].ctrl[i];
                    ff_v3_copy(&p->ctrl[i][0], P0);
                    ff_v3_scale_rat(&ta, nf, &T[t], &r1_3q); ff_v3_add(&p->ctrl[i][1], nf, P0, &ta);
                    ff_v3_scale_rat(&tb, nf, &T[t + 1u], &r1_3q); ff_v3_sub(&p->ctrl[i][2], nf, P1, &tb);
                    ff_v3_copy(&p->ctrl[i][3], P1);
                    for (int j = 0; j <= 3; j++) br_copy(&p->w[i][j], wi);
                }
            }
        }
    }
    for (u32 s = 0; s < n_sections; s++) ff_v3_clear(&T[s]);
    free(T); ff_v3_clear(&ta); ff_v3_clear(&tb);
    br_clear(&r1_2q); br_clear(&r3_2q); br_clear(&r1_3q);

    /* Register canonical vertices & shared GeomCurves */
    u32 *v_w = (u32 *)ff_xcalloc((size_t)n_sections * M, sizeof(u32));
    for (u32 s = 0; s < n_sections; s++) {
        for (u32 k = 0; k < M; k++) v_w[(size_t)s * M + k] = ff_solid_add_vert(out, &wires[(size_t)s * M + k].ctrl[0]);
    }
    const u32 NU = 14u, NV = (n_sections == 2u) ? 4u : 10u;
    u32 *c_w = (u32 *)ff_xcalloc((size_t)n_sections * M, sizeof(u32));
    u32 *c_v = (u32 *)ff_xcalloc((size_t)n_tiers * M, sizeof(u32));
    for (u32 s = 0; s < n_sections; s++) {
        for (u32 k = 0; k < M; k++) {
            u32 kn = (k + 1u) % M;
            BrepFfRatCurve3 iso;
            const BrepFfPatch *sp = (s < n_tiers) ? &tiers[(size_t)s * M + k] : &tiers[(size_t)(s - 1u) * M + k];
            ff_extract_patch_iso(sp, 1u, (s < n_tiers) ? 0 : 2, &iso);
            c_w[(size_t)s * M + k] = ff_solid_add_rat_curve(out, v_w[(size_t)s * M + k], v_w[(size_t)s * M + kn], &iso, NU);
            ff_rcurve_clear(&iso);
        }
    }
    for (u32 t = 0; t < n_tiers; t++) {
        for (u32 k = 0; k < M; k++) {
            BrepFfRatCurve3 iso;
            ff_extract_patch_iso(&tiers[(size_t)t * M + k], 1u, 3, &iso);
            c_v[(size_t)t * M + k] = ff_solid_add_rat_curve(out, v_w[(size_t)t * M + k], v_w[(size_t)(t + 1u) * M + k], &iso, NV);
            ff_rcurve_clear(&iso);
        }
    }

    const bool rect_r[4] = { false, false, true, true };
    for (u32 t = 0; t < n_tiers; t++) {
        for (u32 k = 0; k < M; k++) {
            u32 kn = (k + 1u) % M;
            u32 cids[4] = { c_w[(size_t)t * M + k], c_v[(size_t)t * M + kn], c_w[(size_t)(t + 1u) * M + k], c_v[(size_t)t * M + k] };
            ff_solid_add_rect_bezier_face(out, &tiers[(size_t)t * M + k], cids, rect_r, NU, NV);
            ff_patch_clear(&tiers[(size_t)t * M + k]);
        }
    }
    free(tiers);

    /* Bottom & Top planar caps */
    u32 cap_c[8]; bool cap_r[8];
    {
        BrepFfPatch pl; ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_snap(&pl.origin, 1u, sections[0].wp.origin, 10000LL);
        ff_v3_set_snap(&pl.e1, 1u, sections[0].wp.v_vec, 10000LL);
        ff_v3_set_snap(&pl.e2, 1u, sections[0].wp.u_vec, 10000LL);
        double neg_n[3] = { -sections[0].wp.normal[0], -sections[0].wp.normal[1], -sections[0].wp.normal[2] };
        ff_v3_set_snap(&pl.axis, 1u, neg_n, 10000LL);
        for (u32 s = 0; s < M; s++) { cap_c[s] = c_w[M - 1u - s]; cap_r[s] = true; }
        BrepFfFaceLoop lp = { false, M, cap_c, cap_r };
        ff_solid_add_planar_face(out, &pl, 1u, &lp); ff_patch_clear(&pl);
    }
    {
        const BrepFfWorkplane *wp_top = &sections[n_sections - 1u].wp;
        BrepFfPatch pl; ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_snap(&pl.origin, 1u, wp_top->origin, 10000LL);
        ff_v3_set_snap(&pl.e1, 1u, wp_top->u_vec, 10000LL);
        ff_v3_set_snap(&pl.e2, 1u, wp_top->v_vec, 10000LL);
        ff_v3_set_snap(&pl.axis, 1u, wp_top->normal, 10000LL);
        for (u32 s = 0; s < M; s++) { cap_c[s] = c_w[(size_t)(n_sections - 1u) * M + s]; cap_r[s] = false; }
        BrepFfFaceLoop lp = { false, M, cap_c, cap_r };
        ff_solid_add_planar_face(out, &pl, 1u, &lp); ff_patch_clear(&pl);
    }
    u64 vrc = brep_freeform_solid_verify_x64(ctx, out, rep);
    if (vrc != BREP_OK) {
        free(v_w); free(c_w); free(c_v);
        for (u32 i = 0; i < n_sections * M; i++) ff_rcurve_clear(&wires[i]);
        free(wires);
        brep_freeform_solid_free(out);
        return vrc;
    }

#ifdef BREP_LINK_VERIFIED_X64_CERTS
    /* Live verified x86-64 leanqbe_brep_bezier_check_c1_join on actual interior C^2 loft seams! */
    if (n_tiers >= 2u) {
        for (u32 t = 1u; t < n_tiers; t++) {
            for (u32 k = 0; k < M; k++) {
                const BrepFfRatCurve3 *ca = &out->curves[c_v[(size_t)(t - 1u) * M + k]].exact_curve;
                const BrepFfRatCurve3 *cb = &out->curves[c_v[(size_t)t * M + k]].exact_curve;
                if (ca->deg != 3 || cb->deg != 3) continue;
                /* Shift both curves by integer join point floor(ca.ctrl[3]) so coords fit <= 16384! */
                double jp[3]; ff_v3_to_dbl(nf, &ca->ctrl[3], jp);
                i64 jo[3] = { (i64)llround(jp[0]), (i64)llround(jp[1]), (i64)llround(jp[2]) };
                BrepX64RatCtrlPt xa[4], xb[4];
                i64 sa = 1, sb = 1;
                int ra = ff_rat_ctrl_net_to_x64(nf, ca->ctrl, ca->w, 4u, jo, 16384LL, 16384LL, xa, &sa);
                int rb = ff_rat_ctrl_net_to_x64(nf, cb->ctrl, cb->w, 4u, jo, 16384LL, 16384LL, xb, &sb);
                if (ra == 1 && rb == 1) {
                    /* Match coordinate scale between xa and xb cleanly via lcm */
                    i64 g = ff_gcd_i64(sa, sb);
                    i64 fa = sb / g, fb = sa / g;
                    bool fits = true;
                    for (int i = 0; i < 4; i++) {
                        __int128 ax = (__int128)xa[i].wx * fa, ay = (__int128)xa[i].wy * fa, az = (__int128)xa[i].wz * fa;
                        __int128 bx = (__int128)xb[i].wx * fb, by = (__int128)xb[i].wy * fb, bz = (__int128)xb[i].wz * fb;
                        if (ax < -16384 || ax > 16384 || ay < -16384 || ay > 16384 || az < -16384 || az > 16384 ||
                            bx < -16384 || bx > 16384 || by < -16384 || by > 16384 || bz < -16384 || bz > 16384) {
                            fits = false; break;
                        }
                        xa[i].wx = (i64)ax; xa[i].wy = (i64)ay; xa[i].wz = (i64)az;
                        xb[i].wx = (i64)bx; xb[i].wy = (i64)by; xb[i].wz = (i64)bz;
                    }
                    if (fits) {
                        if (leanqbe_brep_bezier_check_c1_join(xa, xb) != BREP_BEZIER_OK) {
                            free(v_w); free(c_w); free(c_v);
                            for (u32 i = 0; i < n_sections * M; i++) ff_rcurve_clear(&wires[i]);
                            free(wires);
                            brep_freeform_solid_free(out);
                            if (rep) { rep->status = BREP_ERR_CERT_FAIL; rep->bezier_cert_ok = false; }
                            return BREP_ERR_CERT_FAIL;
                        }
                        if (rep) rep->n_bezier_checks++;
                    }
                }
            }
        }
    }
#endif
    free(v_w); free(c_w); free(c_v);
    for (u32 i = 0; i < n_sections * M; i++) ff_rcurve_clear(&wires[i]);
    free(wires);
    return BREP_OK;
}

/* ============================================================================
 * 5. Op 5a & 5b: `brep_extrude_bezier2d_freeform` & `brep_extrude_bezier2d_shell`
 * ============================================================================ */

u64 brep_extrude_bezier2d_freeform(BrepCtx *ctx,
                                   BrepFreeformSolid *out,
                                   const BrepFfWorkplane *wp,
                                   const double tbot[3],
                                   const double ttop[3],
                                   const BrepFfLoop2D *loops,
                                   u32 n_loops,
                                   BrepFfReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!out || !ff_wp_valid(wp) || !ff_vec3_finite(tbot) || !ff_vec3_finite(ttop) ||
        !loops || n_loops == 0u) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid bezier2d freeform args"); }
        return BREP_ERR_DEGENERATE;
    }
    for (u32 l = 0; l < n_loops; l++) {
        if (!ff_loop_valid(&loops[l])) {
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid or open loop %u", l); }
            return BREP_ERR_DEGENERATE;
        }
    }
    double dvec[3] = { ttop[0] - tbot[0], ttop[1] - tbot[1], ttop[2] - tbot[2] };
    if (ff_dot3(dvec, wp->normal) <= 1e-8) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "extrusion direction not aligned with workplane normal"); }
        return BREP_ERR_DEGENERATE;
    }

    brep_freeform_solid_init(out, BREP_NF_Q);
    const BrepNumField *nf = &out->nf;

    BrepVec3Nf O_bot, O_top, U_q, V_q, N_q, negN_q, t1, t2;
    ff_v3_init(&O_bot, 1u); ff_v3_init(&O_top, 1u); ff_v3_init(&U_q, 1u); ff_v3_init(&V_q, 1u);
    ff_v3_init(&N_q, 1u); ff_v3_init(&negN_q, 1u); ff_v3_init(&t1, 1u); ff_v3_init(&t2, 1u);
    double ob_d[3], ot_d[3], nn_d[3];
    for (int c = 0; c < 3; c++) {
        ob_d[c] = wp->origin[c] + tbot[c];
        ot_d[c] = wp->origin[c] + ttop[c];
        nn_d[c] = -wp->normal[c];
    }
    ff_v3_set_snap(&O_bot, 1u, ob_d, 10000LL);
    ff_v3_set_snap(&O_top, 1u, ot_d, 10000LL);
    ff_v3_set_snap(&U_q, 1u, wp->u_vec, 10000LL);
    ff_v3_set_snap(&V_q, 1u, wp->v_vec, 10000LL);
    ff_v3_set_snap(&N_q, 1u, wp->normal, 10000LL);
    ff_v3_set_snap(&negN_q, 1u, nn_d, 10000LL);

    BrepFfFaceLoop *bot_lps = (BrepFfFaceLoop *)ff_xcalloc(n_loops, sizeof(BrepFfFaceLoop));
    BrepFfFaceLoop *top_lps = (BrepFfFaceLoop *)ff_xcalloc(n_loops, sizeof(BrepFfFaceLoop));
    bool ok = true;

    for (u32 l = 0; l < n_loops && ok; l++) {
        FfRatSeg2D *segs = NULL;
        u32 ns = 0u;
        if (!ff_loop_to_rat_segs2d(&loops[l], &segs, &ns)) { ok = false; break; }

        u32 *vb = (u32 *)ff_xcalloc(ns, sizeof(u32));
        u32 *vt = (u32 *)ff_xcalloc(ns, sizeof(u32));
        u32 *cb = (u32 *)ff_xcalloc(ns, sizeof(u32));
        u32 *ct = (u32 *)ff_xcalloc(ns, sizeof(u32));
        u32 *cv = (u32 *)ff_xcalloc(ns, sizeof(u32));

        BrepVec3Nf pt; ff_v3_init(&pt, 1u);
        for (u32 k = 0; k < ns; k++) {
            ff_v3_scale_rat(&t1, nf, &U_q, &segs[k].u[0]);
            ff_v3_scale_rat(&t2, nf, &V_q, &segs[k].v[0]);
            ff_v3_add(&pt, nf, &t1, &t2);
            BrepVec3Nf pb, pt_top; ff_v3_init(&pb, 1u); ff_v3_init(&pt_top, 1u);
            ff_v3_add(&pb, nf, &O_bot, &pt);
            ff_v3_add(&pt_top, nf, &O_top, &pt);
            vb[k] = ff_solid_add_vert(out, &pb);
            vt[k] = ff_solid_add_vert(out, &pt_top);
            cv[k] = ff_solid_add_line_curve(out, vb[k], vt[k]);
            ff_v3_clear(&pb); ff_v3_clear(&pt_top);
        }

        const bool rect_r[4] = { false, false, true, true };
        for (u32 k = 0; k < ns; k++) {
            u32 kn = (k + 1u) % ns;
            if (segs[k].deg == 1) {
                cb[k] = ff_solid_add_line_curve(out, vb[k], vb[kn]);
                ct[k] = ff_solid_add_line_curve(out, vt[k], vt[kn]);
                /* Planar side face! Outward normal = (p1-p0) x dvec */
                BrepFfPatch pl; ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
                BrepVec3Nf e1, e2; ff_v3_init(&e1, 1u); ff_v3_init(&e2, 1u);
                ff_v3_copy(&pl.origin, &out->verts[vb[k]].exact);
                ff_v3_sub(&e1, nf, &out->verts[vb[kn]].exact, &out->verts[vb[k]].exact);
                ff_v3_sub(&e2, nf, &out->verts[vt[k]].exact,  &out->verts[vb[k]].exact);
                ff_v3_copy(&pl.e1, &e1); ff_v3_copy(&pl.e2, &e2);
                ff_v3_cross(&pl.axis, nf, &e1, &e2);
                u32 cs[4] = { cb[k], cv[kn], ct[k], cv[k] };
                BrepFfFaceLoop flp = { false, 4u, cs, (bool *)rect_r };
                ff_solid_add_planar_face(out, &pl, 1u, &flp);
                ff_v3_clear(&e1); ff_v3_clear(&e2); ff_patch_clear(&pl);
            } else {
                /* Exact deg-(2,1) rational arc OR deg-(3,1) cubic Bezier ruled side face! */
                BrepFfPatch pat; ff_patch_init(&pat, 1u, BREP_FF_PATCH_BEZIER);
                pat.deg_u = segs[k].deg; pat.deg_v = 1;
                pat.is_rational = (segs[k].deg == 2);
                for (int i = 0; i <= segs[k].deg; i++) {
                    ff_v3_scale_rat(&t1, nf, &U_q, &segs[k].u[i]);
                    ff_v3_scale_rat(&t2, nf, &V_q, &segs[k].v[i]);
                    ff_v3_add(&pt, nf, &t1, &t2);
                    ff_v3_add(&pat.ctrl[i][0], nf, &O_bot, &pt);
                    ff_v3_add(&pat.ctrl[i][1], nf, &O_top, &pt);
                    br_copy(&pat.w[i][0], &segs[k].w[i]);
                    br_copy(&pat.w[i][1], &segs[k].w[i]);
                }
                u32 nsub = (segs[k].deg == 3) ? 16u : 12u;
                BrepFfRatCurve3 iso;
                ff_extract_patch_iso(&pat, 1u, 0, &iso); cb[k] = ff_solid_add_rat_curve(out, vb[k], vb[kn], &iso, nsub); ff_rcurve_clear(&iso);
                ff_extract_patch_iso(&pat, 1u, 2, &iso); ct[k] = ff_solid_add_rat_curve(out, vt[k], vt[kn], &iso, nsub); ff_rcurve_clear(&iso);
                u32 cs[4] = { cb[k], cv[kn], ct[k], cv[k] };
                ff_solid_add_rect_bezier_face(out, &pat, cs, rect_r, nsub, 1u);
                ff_patch_clear(&pat);
            }
        }
        ff_v3_clear(&pt);

        bot_lps[l].is_hole = loops[l].is_hole; bot_lps[l].n_curves = ns;
        bot_lps[l].curve_ids = (u32 *)ff_xcalloc(ns, sizeof(u32));
        bot_lps[l].reversed  = (bool *)ff_xcalloc(ns, sizeof(bool));
        top_lps[l].is_hole = loops[l].is_hole; top_lps[l].n_curves = ns;
        top_lps[l].curve_ids = (u32 *)ff_xcalloc(ns, sizeof(u32));
        top_lps[l].reversed  = (bool *)ff_xcalloc(ns, sizeof(bool));
        for (u32 k = 0; k < ns; k++) {
            bot_lps[l].curve_ids[k] = cb[ns - 1u - k]; bot_lps[l].reversed[k] = true;
            top_lps[l].curve_ids[k] = ct[k];           top_lps[l].reversed[k] = false;
        }
        free(vb); free(vt); free(cb); free(ct); free(cv);
        for (u32 k = 0; k < ns; k++) ff_rseg2_clear(&segs[k]);
        free(segs);
    }

    if (ok) {
        BrepFfPatch pbot, ptop;
        ff_patch_init(&pbot, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_copy(&pbot.origin, &O_bot); ff_v3_copy(&pbot.e1, &V_q); ff_v3_copy(&pbot.e2, &U_q); ff_v3_copy(&pbot.axis, &negN_q);
        ff_solid_add_planar_face(out, &pbot, n_loops, bot_lps);
        ff_patch_clear(&pbot);

        ff_patch_init(&ptop, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_copy(&ptop.origin, &O_top); ff_v3_copy(&ptop.e1, &U_q); ff_v3_copy(&ptop.e2, &V_q); ff_v3_copy(&ptop.axis, &N_q);
        ff_solid_add_planar_face(out, &ptop, n_loops, top_lps);
        ff_patch_clear(&ptop);
    }
    for (u32 l = 0; l < n_loops; l++) {
        free(bot_lps[l].curve_ids); free(bot_lps[l].reversed);
        free(top_lps[l].curve_ids); free(top_lps[l].reversed);
    }
    free(bot_lps); free(top_lps);
    ff_v3_clear(&O_bot); ff_v3_clear(&O_top); ff_v3_clear(&U_q); ff_v3_clear(&V_q);
    ff_v3_clear(&N_q); ff_v3_clear(&negN_q); ff_v3_clear(&t1); ff_v3_clear(&t2);

    if (!ok) { brep_freeform_solid_free(out); return BREP_ERR_DEGENERATE; }
    u64 vrc = brep_freeform_solid_verify_x64(ctx, out, rep);
    if (vrc != BREP_OK) brep_freeform_solid_free(out);
    return vrc;
}

u64 brep_extrude_bezier2d_shell(BrepCtx *ctx,
                                BrepShell *out,
                                const BrepFfWorkplane *wp,
                                const double tbot[3],
                                const double ttop[3],
                                const BrepFfLoop2D *loops,
                                u32 n_loops,
                                u32 bezier_subdivs,
                                BrepFfReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!ctx || !out || !ff_wp_valid(wp) || !ff_vec3_finite(tbot) || !ff_vec3_finite(ttop) ||
        !loops || n_loops == 0u) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid bezier2d shell args"); }
        return BREP_ERR_DEGENERATE;
    }
    /* P0-4 / P1-6 / P1-7: Validate EVERY loop before touching loops[l].segs! */
    for (u32 l = 0; l < n_loops; l++) {
        if (!ff_loop_valid(&loops[l])) {
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid, NULL-segs, or open loop %u", l); }
            return BREP_ERR_DEGENERATE;
        }
    }
    if (bezier_subdivs < 4u) bezier_subdivs = 8u;

    BrepProfLoop2D *plps = (BrepProfLoop2D *)ff_xcalloc(n_loops, sizeof(BrepProfLoop2D));
    BrepProfSeg2D **owned_segs = (BrepProfSeg2D **)ff_xcalloc(n_loops, sizeof(BrepProfSeg2D *));
    u32 *owned_n = (u32 *)ff_xcalloc(n_loops, sizeof(u32));
    bool ok = true;

    for (u32 l = 0; l < n_loops && ok; l++) {
        if (loops[l].is_circle) {
            brep_prof_loop_init(&plps[l], BREP_PROF_LOOP_CIRCLE, loops[l].is_hole);
            ff_br_snap(&plps[l].cu, loops[l].circle_center[0], 100000LL);
            ff_br_snap(&plps[l].cv, loops[l].circle_center[1], 100000LL);
            ff_br_snap(&plps[l].radius, loops[l].circle_radius, 100000LL);
            plps[l].circle_face_entity = loops[l].circle_face_entity;
            continue;
        }
        u32 total = 0u;
        for (u32 i = 0; i < loops[l].n_segs; i++) {
            total += (loops[l].segs[i].kind == BREP_FF_SEG_BEZIER2D) ? bezier_subdivs : 1u;
        }
        BrepProfSeg2D *segs = (BrepProfSeg2D *)ff_xcalloc(total, sizeof(BrepProfSeg2D));
        for (u32 k = 0; k < total; k++) brep_prof_seg_init(&segs[k]);
        u32 w = 0u;
        for (u32 i = 0; i < loops[l].n_segs && ok; i++) {
            const BrepFfSeg2D *s = &loops[l].segs[i];
            if (s->kind == BREP_FF_SEG_LINE) {
                BrepBigRat u0, v0, u1, v1;
                br_init(&u0); br_init(&v0); br_init(&u1); br_init(&v1);
                ff_br_snap(&u0, s->p0[0], 100000LL); ff_br_snap(&v0, s->p0[1], 100000LL);
                ff_br_snap(&u1, s->p1[0], 100000LL); ff_br_snap(&v1, s->p1[1], 100000LL);
                brep_prof_seg_set_line_rat(&segs[w++], &u0, &v0, &u1, &v1, s->face_entity);
                br_clear(&u0); br_clear(&v0); br_clear(&u1); br_clear(&v1);
            } else if (s->kind == BREP_FF_SEG_ARC) {
                ok &= brep_prof_snap_arc_f64(&segs[w++], s->p0[0], s->p0[1], s->p1[0], s->p1[1],
                                             s->center[0], s->center[1], s->ccw, s->face_entity, 1000000LL, 1e-9);
            } else {
                /* Subdivide cubic Bezier via exact de Casteljau into bezier_subdivs compact rational chords */
                for (u32 k = 0; k < bezier_subdivs; k++) {
                    double q0[2], q1[2];
                    ff_eval_cubic2d(s->p0, s->c1, s->c2, s->p1, (double)k / (double)bezier_subdivs, q0);
                    ff_eval_cubic2d(s->p0, s->c1, s->c2, s->p1, (double)(k + 1u) / (double)bezier_subdivs, q1);
                    BrepBigRat u0, v0, u1, v1;
                    br_init(&u0); br_init(&v0); br_init(&u1); br_init(&v1);
                    ff_br_snap(&u0, q0[0], 512LL); ff_br_snap(&v0, q0[1], 512LL);
                    ff_br_snap(&u1, q1[0], 512LL); ff_br_snap(&v1, q1[1], 512LL);
                    brep_prof_seg_set_line_rat(&segs[w++], &u0, &v0, &u1, &v1, s->face_entity);
                    br_clear(&u0); br_clear(&v0); br_clear(&u1); br_clear(&v1);
                }
            }
        }
        if (ok) ok &= brep_prof_sew_loop_segments(segs, w);
        brep_prof_loop_init(&plps[l], BREP_PROF_LOOP_SEGMENTS, loops[l].is_hole);
        plps[l].n_segs = w;
        plps[l].segs = segs;
        owned_segs[l] = segs;
        owned_n[l] = total;
    }

    BrepBigRat o[3], uq[3], vq[3], nq[3], tb[3], tt[3];
    for (int c = 0; c < 3; c++) {
        br_init(&o[c]); br_init(&uq[c]); br_init(&vq[c]); br_init(&nq[c]); br_init(&tb[c]); br_init(&tt[c]);
        ff_br_snap(&o[c], wp->origin[c], 100000LL);
        ff_br_snap(&uq[c], wp->u_vec[c], 100000LL);
        ff_br_snap(&vq[c], wp->v_vec[c], 100000LL);
        ff_br_snap(&nq[c], wp->normal[c], 100000LL);
        ff_br_snap(&tb[c], tbot[c], 100000LL);
        ff_br_snap(&tt[c], ttop[c], 100000LL);
    }

    u64 rc = ok ? brep_make_extrude_profile_rat(out, o, uq, vq, nq, tb, tt, plps, n_loops, 1ULL, 2ULL, 0u, 1u)
                : BREP_ERR_DEGENERATE;

    for (int c = 0; c < 3; c++) {
        br_clear(&o[c]); br_clear(&uq[c]); br_clear(&vq[c]); br_clear(&nq[c]); br_clear(&tb[c]); br_clear(&tt[c]);
    }
    for (u32 l = 0; l < n_loops; l++) {
        brep_prof_loop_clear(&plps[l]);
        if (owned_segs[l]) {
            for (u32 k = 0; k < owned_n[l]; k++) brep_prof_seg_clear(&owned_segs[l][k]);
            free(owned_segs[l]);
        }
    }
    free(plps); free(owned_segs); free(owned_n);

    if (rc != BREP_OK) { brep_shell_free(out); return rc; }
    u64 vrc = ff_verify_shell_into_report(ctx, out, 0u, rep);
    if (vrc != BREP_OK) brep_shell_free(out);
    return vrc;
}
