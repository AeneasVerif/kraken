/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_freeform_r01.inc — Track-6 R01 Unequal-Radius 3-Edge Setback Bicubic
 * (3,3) Vertex Blend & Variable-Radius Rolling-Ball Canal Fillet.
 * Included directly inside `brep_freeform.c`.
 */

/* ============================================================================
 * 5. Op 2c: Track-6 Exact Pure-Q R01 Unequal-Radius Setback Bicubic (3,3) G^1
 *    Vertex Blend & Variable-Radius Rolling-Ball Canal Fillet -> BrepFreeformSolid
 * ============================================================================ */

static void ff_make_split_quarter_arc_cubic(const BrepNumField *nf,
                                            const BrepVec3Nf *C,
                                            const BrepVec3Nf *re1,
                                            const BrepVec3Nf *re2,
                                            BrepFfRatCurve3 *sub0_out,
                                            BrepFfRatCurve3 *sub1_out) {
    u32 d = nf->deg;
    BrepBigRat r3_5, r4_5, r1_2, r1_3;
    br_init(&r3_5); br_init(&r4_5); br_init(&r1_2); br_init(&r1_3);
    br_set_i64(&r3_5, 3, 5); br_set_i64(&r4_5, 4, 5);
    br_set_i64(&r1_2, 1, 2); br_set_i64(&r1_3, 1, 3);

    BrepVec3Nf A, B, M, Q01, Q11, t1, t2;
    ff_v3_init(&A, d); ff_v3_init(&B, d); ff_v3_init(&M, d);
    ff_v3_init(&Q01, d); ff_v3_init(&Q11, d); ff_v3_init(&t1, d); ff_v3_init(&t2, d);
    ff_v3_add(&A, nf, C, re1);
    ff_v3_add(&B, nf, C, re2);
    ff_v3_scale_rat(&t1, nf, re1, &r3_5); ff_v3_scale_rat(&t2, nf, re2, &r4_5);
    ff_v3_add(&M, nf, &t1, &t2); ff_v3_add(&M, nf, C, &M);
    ff_v3_scale_rat(&t2, nf, re2, &r1_2); ff_v3_add(&Q01, nf, re1, &t2); ff_v3_add(&Q01, nf, C, &Q01);
    ff_v3_scale_rat(&t1, nf, re1, &r1_3); ff_v3_add(&Q11, nf, &t1, re2); ff_v3_add(&Q11, nf, C, &Q11);

    BrepFfRatCurve3 q0, q1;
    ff_rcurve_init(&q0, d, 2); q0.is_rational = true;
    ff_v3_copy(&q0.ctrl[0], &A); ff_v3_copy(&q0.ctrl[1], &Q01); ff_v3_copy(&q0.ctrl[2], &M);
    br_set_i64(&q0.w[0], 4, 1); br_set_i64(&q0.w[1], 4, 1); br_set_i64(&q0.w[2], 5, 1);

    ff_rcurve_init(&q1, d, 2); q1.is_rational = true;
    ff_v3_copy(&q1.ctrl[0], &M); ff_v3_copy(&q1.ctrl[1], &Q11); ff_v3_copy(&q1.ctrl[2], &B);
    br_set_i64(&q1.w[0], 5, 1); br_set_i64(&q1.w[1], 6, 1); br_set_i64(&q1.w[2], 8, 1);

    ff_elevate_quad_to_cubic(nf, &q0, sub0_out);
    ff_elevate_quad_to_cubic(nf, &q1, sub1_out);

    ff_rcurve_clear(&q0); ff_rcurve_clear(&q1);
    ff_v3_clear(&A); ff_v3_clear(&B); ff_v3_clear(&M);
    ff_v3_clear(&Q01); ff_v3_clear(&Q11); ff_v3_clear(&t1); ff_v3_clear(&t2);
    br_clear(&r3_5); br_clear(&r4_5); br_clear(&r1_2); br_clear(&r1_3);
}

static void ff_reverse_rcurve(const BrepFfRatCurve3 *src, BrepFfRatCurve3 *dst, u32 deg_nf) {
    ff_rcurve_init(dst, deg_nf, src->deg);
    dst->is_rational = src->is_rational;
    for (int k = 0; k <= src->deg; k++) {
        ff_v3_copy(&dst->ctrl[k], &src->ctrl[src->deg - k]);
        br_copy(&dst->w[k], &src->w[src->deg - k]);
    }
}

u64 brep_fillet_r01_setback_box(BrepCtx *ctx,
                                BrepFreeformSolid *out,
                                const double box_min[3],
                                const double box_max[3],
                                double rx_d,
                                double ry_d,
                                double rz_d,
                                double setback_d,
                                BrepFfReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!out || !ff_vec3_finite(box_min) || !ff_vec3_finite(box_max) ||
        !isfinite(rx_d) || !isfinite(ry_d) || !isfinite(rz_d) || !isfinite(setback_d)) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "non-finite R01 parameters"); }
        return BREP_ERR_DEGENERATE;
    }
    brep_freeform_solid_init(out, BREP_NF_Q);
    double rmax = fmax(rx_d, fmax(ry_d, rz_d));
    if (rx_d <= 1e-6 || ry_d <= 1e-6 || rz_d <= 1e-6 || setback_d <= rmax + 1e-4) {
        brep_freeform_solid_free(out);
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "setback must exceed max(rx,ry,rz)"); }
        return BREP_ERR_DEGENERATE;
    }
    for (int c = 0; c < 3; c++) {
        if (box_max[c] - box_min[c] <= setback_d + 1e-4) {
            brep_freeform_solid_free(out);
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "setback exceeds box extent"); }
            return BREP_ERR_DEGENERATE;
        }
    }

    const BrepNumField *nf = &out->nf;
    BrepBigRat x0, y0, z0, x1, y1, z1, rx, ry, rz, S, xs, ys, zs, zero;
    br_init(&x0); br_init(&y0); br_init(&z0); br_init(&x1); br_init(&y1); br_init(&z1);
    br_init(&rx); br_init(&ry); br_init(&rz); br_init(&S);
    br_init(&xs); br_init(&ys); br_init(&zs); br_init(&zero);
    br_set_i64(&zero, 0, 1);
    ff_br_snap(&x0, box_min[0], 1000LL); ff_br_snap(&y0, box_min[1], 1000LL); ff_br_snap(&z0, box_min[2], 1000LL);
    ff_br_snap(&x1, box_max[0], 1000LL); ff_br_snap(&y1, box_max[1], 1000LL); ff_br_snap(&z1, box_max[2], 1000LL);
    ff_br_snap(&rx, rx_d, 1000LL); ff_br_snap(&ry, ry_d, 1000LL); ff_br_snap(&rz, rz_d, 1000LL);
    ff_br_snap(&S, setback_d, 1000LL);
    br_sub(&xs, &x1, &S); br_sub(&ys, &y1, &S); br_sub(&zs, &z1, &S);

    BrepBigRat y1_rx, z1_rx, x1_ry, z1_ry, x1_rz, y1_rz;
    br_init(&y1_rx); br_init(&z1_rx); br_init(&x1_ry); br_init(&z1_ry); br_init(&x1_rz); br_init(&y1_rz);
    br_sub(&y1_rx, &y1, &rx); br_sub(&z1_rx, &z1, &rx);
    br_sub(&x1_ry, &x1, &ry); br_sub(&z1_ry, &z1, &ry);
    br_sub(&x1_rz, &x1, &rz); br_sub(&y1_rz, &y1, &rz);

    /* Split quarter arcs at setback planes & far faces */
    BrepFfRatCurve3 ax_s0, ax_s1, ax_f0, ax_f1, ay_s0, ay_s1, ay_f0, ay_f1, az_s0, az_s1, az_f0, az_f1;
    BrepVec3Nf C, e1, e2; ff_v3_init(&C, 1u); ff_v3_init(&e1, 1u); ff_v3_init(&e2, 1u);

    ff_v3_set_q3(&C, 1u, &xs, &y1_rx, &z1_rx); ff_v3_set_q3(&e1, 1u, &zero, &rx, &zero); ff_v3_set_q3(&e2, 1u, &zero, &zero, &rx);
    ff_make_split_quarter_arc_cubic(nf, &C, &e1, &e2, &ax_s0, &ax_s1);
    ff_v3_set_q3(&C, 1u, &x0, &y1_rx, &z1_rx);
    ff_make_split_quarter_arc_cubic(nf, &C, &e1, &e2, &ax_f0, &ax_f1);

    ff_v3_set_q3(&C, 1u, &x1_ry, &ys, &z1_ry); ff_v3_set_q3(&e1, 1u, &zero, &zero, &ry); ff_v3_set_q3(&e2, 1u, &ry, &zero, &zero);
    ff_make_split_quarter_arc_cubic(nf, &C, &e1, &e2, &ay_s0, &ay_s1);
    ff_v3_set_q3(&C, 1u, &x1_ry, &y0, &z1_ry);
    ff_make_split_quarter_arc_cubic(nf, &C, &e1, &e2, &ay_f0, &ay_f1);

    ff_v3_set_q3(&C, 1u, &x1_rz, &y1_rz, &zs); ff_v3_set_q3(&e1, 1u, &rz, &zero, &zero); ff_v3_set_q3(&e2, 1u, &zero, &rz, &zero);
    ff_make_split_quarter_arc_cubic(nf, &C, &e1, &e2, &az_s0, &az_s1);
    ff_v3_set_q3(&C, 1u, &x1_rz, &y1_rz, &z0);
    ff_make_split_quarter_arc_cubic(nf, &C, &e1, &e2, &az_f0, &az_f1);
    ff_v3_clear(&C); ff_v3_clear(&e1); ff_v3_clear(&e2);

    /* Central recessed vertex Pc = (x1 - r_rec, y1 - r_rec, z1 - r_rec) with r_rec = S / 3 */
    BrepBigRat r3, r_rec, r1_4, r1_2, r1_6, tau, lam, r4_5;
    br_init(&r3); br_init(&r_rec); br_init(&r1_4); br_init(&r1_2); br_init(&r1_6);
    br_init(&tau); br_init(&lam); br_init(&r4_5);
    br_set_i64(&r3, 3, 1); br_div(&r_rec, &S, &r3);
    br_set_i64(&r1_4, 1, 4); br_set_i64(&r1_2, 1, 2); br_set_i64(&r1_6, 1, 6);
    br_set_i64(&r4_5, 4, 5);
    /* tau = S / 10, lam = S / 5 */
    BrepBigRat r10, r5; br_init(&r10); br_init(&r5); br_set_i64(&r10, 10, 1); br_set_i64(&r5, 5, 1);
    br_div(&tau, &S, &r10); br_div(&lam, &S, &r5);
    br_clear(&r10); br_clear(&r5);

    BrepVec3Nf Pc; ff_v3_init(&Pc, 1u);
    BrepBigRat pcx, pcy, pcz; br_init(&pcx); br_init(&pcy); br_init(&pcz);
    br_sub(&pcx, &x1, &r_rec); br_sub(&pcy, &y1, &r_rec); br_sub(&pcz, &z1, &r_rec);
    ff_v3_set_q3(&Pc, 1u, &pcx, &pcy, &pcz);
    br_clear(&pcx); br_clear(&pcy); br_clear(&pcz);

    const i64 dsp[6][3] = { {-2,1,1}, {-1,-1,2}, {1,-2,1}, {2,-1,-1}, {1,1,-2}, {-1,2,-1} };
    BrepVec3Nf d_spoke[6];
    for (int s = 0; s < 6; s++) { ff_v3_init(&d_spoke[s], 1u); ff_v3_set_i64(&d_spoke[s], 1u, dsp[s][0], dsp[s][1], dsp[s][2]); }

    /* Setback planar midpoints Nz (on z=z1), Nx (on x=x1), Ny (on y=y1):
     * exact de Casteljau midpoint (1/4)*P_a + (1/2)*Corner + (1/4)*P_b */
    BrepVec3Nf Nz, Nx, Ny, c_z, c_x, c_y, t_a, t_b;
    ff_v3_init(&Nz, 1u); ff_v3_init(&Nx, 1u); ff_v3_init(&Ny, 1u);
    ff_v3_init(&c_z, 1u); ff_v3_init(&c_x, 1u); ff_v3_init(&c_y, 1u);
    ff_v3_init(&t_a, 1u); ff_v3_init(&t_b, 1u);
    ff_v3_set_q3(&c_z, 1u, &x1_ry, &y1_rx, &z1);
    ff_v3_set_q3(&c_x, 1u, &x1, &y1_rz, &z1_ry);
    ff_v3_set_q3(&c_y, 1u, &x1_rz, &y1, &z1_rx);

    /* Nz = 1/4*(ax_s1.ctrl[3] + ay_s0.ctrl[0]) + 1/2*c_z */
    ff_v3_add(&t_a, nf, &ax_s1.ctrl[3], &ay_s0.ctrl[0]); ff_v3_scale_rat(&t_a, nf, &t_a, &r1_4);
    ff_v3_scale_rat(&t_b, nf, &c_z, &r1_2); ff_v3_add(&Nz, nf, &t_a, &t_b);

    ff_v3_add(&t_a, nf, &ay_s1.ctrl[3], &az_s0.ctrl[0]); ff_v3_scale_rat(&t_a, nf, &t_a, &r1_4);
    ff_v3_scale_rat(&t_b, nf, &c_x, &r1_2); ff_v3_add(&Nx, nf, &t_a, &t_b);

    ff_v3_add(&t_a, nf, &az_s1.ctrl[3], &ax_s0.ctrl[0]); ff_v3_scale_rat(&t_a, nf, &t_a, &r1_4);
    ff_v3_scale_rat(&t_b, nf, &c_y, &r1_2); ff_v3_add(&Ny, nf, &t_a, &t_b);

    /* Spoke control points spoke_cp[6][4] */
    BrepVec3Nf spoke_cp[6][4], spoke_end[6], spoke_p2[6];
    for (int s = 0; s < 6; s++) {
        ff_v3_init(&spoke_end[s], 1u); ff_v3_init(&spoke_p2[s], 1u);
        for (int i = 0; i < 4; i++) ff_v3_init(&spoke_cp[s][i], 1u);
    }
    ff_v3_copy(&spoke_end[0], &ax_s1.ctrl[0]);
    ff_v3_copy(&spoke_end[1], &Nz);
    ff_v3_copy(&spoke_end[2], &ay_s1.ctrl[0]);
    ff_v3_copy(&spoke_end[3], &Nx);
    ff_v3_copy(&spoke_end[4], &az_s1.ctrl[0]);
    ff_v3_copy(&spoke_end[5], &Ny);

    BrepVec3Nf ax_x, ax_y, ax_z, p_off;
    ff_v3_init(&ax_x, 1u); ff_v3_set_i64(&ax_x, 1u, 1, 0, 0);
    ff_v3_init(&ax_y, 1u); ff_v3_set_i64(&ax_y, 1u, 0, 1, 0);
    ff_v3_init(&ax_z, 1u); ff_v3_set_i64(&ax_z, 1u, 0, 0, 1);
    ff_v3_init(&p_off, 1u);

    ff_v3_scale_rat(&p_off, nf, &ax_x, &lam); ff_v3_add(&spoke_p2[0], nf, &spoke_end[0], &p_off);
    ff_v3_set_q3(&p_off, 1u, &lam, &lam, &zero); ff_v3_add(&spoke_p2[1], nf, &Nz, &p_off);
    ff_v3_scale_rat(&p_off, nf, &ax_y, &lam); ff_v3_add(&spoke_p2[2], nf, &spoke_end[2], &p_off);
    ff_v3_set_q3(&p_off, 1u, &zero, &lam, &lam); ff_v3_add(&spoke_p2[3], nf, &Nx, &p_off);
    ff_v3_scale_rat(&p_off, nf, &ax_z, &lam); ff_v3_add(&spoke_p2[4], nf, &spoke_end[4], &p_off);
    ff_v3_set_q3(&p_off, 1u, &lam, &zero, &lam); ff_v3_add(&spoke_p2[5], nf, &Ny, &p_off);

    for (int s = 0; s < 6; s++) {
        ff_v3_copy(&spoke_cp[s][0], &Pc);
        ff_v3_scale_rat(&p_off, nf, &d_spoke[s], &tau);
        ff_v3_add(&spoke_cp[s][1], nf, &Pc, &p_off);
        ff_v3_copy(&spoke_cp[s][2], &spoke_p2[s]);
        ff_v3_copy(&spoke_cp[s][3], &spoke_end[s]);
    }

    /* Setback planar tangents at Nz, Nx, Ny: +-(P_b - P_a) / 6 */
    BrepVec3Nf tz_to_xz, tz_to_yz, tx_to_yx, tx_to_zx, ty_to_zy, ty_to_xy;
    ff_v3_init(&tz_to_xz, 1u); ff_v3_init(&tz_to_yz, 1u);
    ff_v3_init(&tx_to_yx, 1u); ff_v3_init(&tx_to_zx, 1u);
    ff_v3_init(&ty_to_zy, 1u); ff_v3_init(&ty_to_xy, 1u);
    ff_v3_sub(&t_a, nf, &ay_s0.ctrl[0], &ax_s1.ctrl[3]); ff_v3_scale_rat(&tz_to_yz, nf, &t_a, &r1_6);
    ff_v3_sub(&t_a, nf, &ax_s1.ctrl[3], &ay_s0.ctrl[0]); ff_v3_scale_rat(&tz_to_xz, nf, &t_a, &r1_6);
    ff_v3_sub(&t_a, nf, &az_s0.ctrl[0], &ay_s1.ctrl[3]); ff_v3_scale_rat(&tx_to_zx, nf, &t_a, &r1_6);
    ff_v3_sub(&t_a, nf, &ay_s1.ctrl[3], &az_s0.ctrl[0]); ff_v3_scale_rat(&tx_to_yx, nf, &t_a, &r1_6);
    ff_v3_sub(&t_a, nf, &ax_s0.ctrl[0], &az_s1.ctrl[3]); ff_v3_scale_rat(&ty_to_xy, nf, &t_a, &r1_6);
    ff_v3_sub(&t_a, nf, &az_s1.ctrl[3], &ax_s0.ctrl[0]); ff_v3_scale_rat(&ty_to_zy, nf, &t_a, &r1_6);

    /* Build 6 bicubic (3,3) setback patches */
    BrepFfPatch sec[6];
    const BrepFfRatCurve3 *even_arcs[3] = { &ax_s1, &ay_s1, &az_s1 };
    const BrepFfRatCurve3 *odd_arcs[3]  = { &ay_s0, &az_s0, &ax_s0 };
    const BrepVec3Nf *even_axes[3] = { &ax_x, &ax_y, &ax_z };
    const BrepVec3Nf *odd_axes[3]  = { &ax_y, &ax_z, &ax_x };
    const BrepVec3Nf *even_tans[3] = { &tz_to_xz, &tx_to_yx, &ty_to_zy };
    const BrepVec3Nf *odd_tans[3]  = { &tz_to_yz, &tx_to_zx, &ty_to_xy };
    BrepBigRat r15, tau45; br_init(&r15); br_init(&tau45);
    br_set_i64(&r15, 15, 1); br_mul(&tau45, &tau, &r4_5);

    for (int a = 0; a < 3; a++) {
        /* Even sector k = 2*a */
        int sp_m = 2 * a, sp_n = 2 * a + 1;
        BrepFfPatch *pe = &sec[2 * a];
        ff_patch_init(pe, 1u, BREP_FF_PATCH_BEZIER);
        pe->deg_u = 3; pe->deg_v = 3; pe->is_rational = true;
        for (int j = 0; j <= 3; j++) {
            br_copy(&pe->w[0][j], &r15); br_copy(&pe->w[1][j], &r15);
            br_copy(&pe->w[2][j], &even_arcs[a]->w[j]); br_copy(&pe->w[3][j], &even_arcs[a]->w[j]);
            ff_v3_copy(&pe->ctrl[0][j], &spoke_cp[sp_n][j]);
            ff_v3_copy(&pe->ctrl[3][j], &even_arcs[a]->ctrl[j]);
            ff_v3_scale_rat(&p_off, nf, even_axes[a], &lam);
            ff_v3_add(&pe->ctrl[2][j], nf, &pe->ctrl[3][j], &p_off);
        }
        for (int i = 0; i <= 3; i++) ff_v3_copy(&pe->ctrl[i][0], &spoke_cp[sp_m][i]);
        ff_v3_add(&pe->ctrl[1][3], nf, &pe->ctrl[0][3], even_tans[a]);
        ff_v3_add(&pe->ctrl[1][2], nf, &pe->ctrl[0][2], even_tans[a]);
        ff_v3_add(&t_a, nf, &d_spoke[sp_m], &d_spoke[sp_n]);
        ff_v3_scale_rat(&p_off, nf, &t_a, &tau45);
        ff_v3_add(&pe->ctrl[1][1], nf, &Pc, &p_off);

        /* Odd sector k = 2*a + 1 */
        int sp_mn = (2 * a + 2) % 6;
        BrepFfRatCurve3 arev;
        ff_reverse_rcurve(odd_arcs[a], &arev, 1u);
        BrepFfPatch *po = &sec[2 * a + 1];
        ff_patch_init(po, 1u, BREP_FF_PATCH_BEZIER);
        po->deg_u = 3; po->deg_v = 3; po->is_rational = true;
        for (int i = 0; i <= 3; i++) {
            br_copy(&po->w[i][0], &r15); br_copy(&po->w[i][1], &r15);
            br_copy(&po->w[i][2], &arev.w[i]); br_copy(&po->w[i][3], &arev.w[i]);
            ff_v3_copy(&po->ctrl[i][0], &spoke_cp[sp_n][i]);
            ff_v3_copy(&po->ctrl[i][3], &arev.ctrl[i]);
            ff_v3_scale_rat(&p_off, nf, odd_axes[a], &lam);
            ff_v3_add(&po->ctrl[i][2], nf, &po->ctrl[i][3], &p_off);
        }
        for (int j = 0; j <= 3; j++) ff_v3_copy(&po->ctrl[0][j], &spoke_cp[sp_mn][j]);
        ff_v3_add(&po->ctrl[3][1], nf, &po->ctrl[3][0], odd_tans[a]);
        ff_v3_add(&po->ctrl[2][1], nf, &po->ctrl[2][0], odd_tans[a]);
        ff_v3_add(&t_a, nf, &d_spoke[sp_n], &d_spoke[sp_mn]);
        ff_v3_scale_rat(&p_off, nf, &t_a, &tau45);
        ff_v3_add(&po->ctrl[1][1], nf, &Pc, &p_off);
        ff_rcurve_clear(&arev);
    }
    br_clear(&r15); br_clear(&tau45);

    /* Register canonical vertices & shared GeomCurves */
    u32 v_pc  = ff_solid_add_vert(out, &Pc);
    u32 v_mx  = ff_solid_add_vert(out, &ax_s1.ctrl[0]), v_pxz = ff_solid_add_vert(out, &ax_s1.ctrl[3]);
    u32 v_nz  = ff_solid_add_vert(out, &Nz),            v_pyz = ff_solid_add_vert(out, &ay_s0.ctrl[0]);
    u32 v_my  = ff_solid_add_vert(out, &ay_s1.ctrl[0]), v_pyx = ff_solid_add_vert(out, &ay_s1.ctrl[3]);
    u32 v_nx  = ff_solid_add_vert(out, &Nx),            v_pzx = ff_solid_add_vert(out, &az_s0.ctrl[0]);
    u32 v_mz  = ff_solid_add_vert(out, &az_s1.ctrl[0]), v_pzy = ff_solid_add_vert(out, &az_s1.ctrl[3]);
    u32 v_ny  = ff_solid_add_vert(out, &Ny),            v_pxy = ff_solid_add_vert(out, &ax_s0.ctrl[0]);

    u32 v_fxy = ff_solid_add_vert(out, &ax_f0.ctrl[0]), v_fmx = ff_solid_add_vert(out, &ax_f0.ctrl[3]), v_fxz = ff_solid_add_vert(out, &ax_f1.ctrl[3]);
    u32 v_fyz = ff_solid_add_vert(out, &ay_f0.ctrl[0]), v_fmy = ff_solid_add_vert(out, &ay_f0.ctrl[3]), v_fyx = ff_solid_add_vert(out, &ay_f1.ctrl[3]);
    u32 v_fzx = ff_solid_add_vert(out, &az_f0.ctrl[0]), v_fmz = ff_solid_add_vert(out, &az_f0.ctrl[3]), v_fzy = ff_solid_add_vert(out, &az_f1.ctrl[3]);

    BrepVec3Nf tv; ff_v3_init(&tv, 1u);
    ff_v3_set_q3(&tv, 1u, &x0, &y0, &z0); u32 v_000 = ff_solid_add_vert(out, &tv);
    ff_v3_set_q3(&tv, 1u, &x1, &y0, &z0); u32 v_100 = ff_solid_add_vert(out, &tv);
    ff_v3_set_q3(&tv, 1u, &x0, &y1, &z0); u32 v_010 = ff_solid_add_vert(out, &tv);
    ff_v3_set_q3(&tv, 1u, &x0, &y0, &z1); u32 v_001 = ff_solid_add_vert(out, &tv);
    ff_v3_clear(&tv);

    const u32 NSEG = 12u;
    u32 c_sp[6];
    u32 v_sp_end[6] = { v_mx, v_nz, v_my, v_nx, v_mz, v_ny };
    for (int s = 0; s < 6; s++) {
        BrepFfRatCurve3 sc; ff_rcurve_init(&sc, 1u, 3);
        for (int i = 0; i <= 3; i++) ff_v3_copy(&sc.ctrl[i], &spoke_cp[s][i]);
        c_sp[s] = ff_solid_add_rat_curve(out, v_pc, v_sp_end[s], &sc, NSEG);
        ff_rcurve_clear(&sc);
    }

    u32 c_ax_s0 = ff_solid_add_rat_curve(out, v_pxy, v_mx,  &ax_s0, NSEG);
    u32 c_ax_s1 = ff_solid_add_rat_curve(out, v_mx,  v_pxz, &ax_s1, NSEG);
    u32 c_ay_s0 = ff_solid_add_rat_curve(out, v_pyz, v_my,  &ay_s0, NSEG);
    u32 c_ay_s1 = ff_solid_add_rat_curve(out, v_my,  v_pyx, &ay_s1, NSEG);
    u32 c_az_s0 = ff_solid_add_rat_curve(out, v_pzx, v_mz,  &az_s0, NSEG);
    u32 c_az_s1 = ff_solid_add_rat_curve(out, v_mz,  v_pzy, &az_s1, NSEG);

    BrepFfRatCurve3 iso;
    ff_extract_patch_iso(&sec[0], 1u, 2, &iso); u32 c_sz0 = ff_solid_add_rat_curve(out, v_nz, v_pxz, &iso, NSEG); ff_rcurve_clear(&iso);
    ff_extract_patch_iso(&sec[1], 1u, 1, &iso); u32 c_sz1 = ff_solid_add_rat_curve(out, v_nz, v_pyz, &iso, NSEG); ff_rcurve_clear(&iso);
    ff_extract_patch_iso(&sec[2], 1u, 2, &iso); u32 c_sx0 = ff_solid_add_rat_curve(out, v_nx, v_pyx, &iso, NSEG); ff_rcurve_clear(&iso);
    ff_extract_patch_iso(&sec[3], 1u, 1, &iso); u32 c_sx1 = ff_solid_add_rat_curve(out, v_nx, v_pzx, &iso, NSEG); ff_rcurve_clear(&iso);
    ff_extract_patch_iso(&sec[4], 1u, 2, &iso); u32 c_sy0 = ff_solid_add_rat_curve(out, v_ny, v_pzy, &iso, NSEG); ff_rcurve_clear(&iso);
    ff_extract_patch_iso(&sec[5], 1u, 1, &iso); u32 c_sy1 = ff_solid_add_rat_curve(out, v_ny, v_pxy, &iso, NSEG); ff_rcurve_clear(&iso);

    u32 c_ax_f0 = ff_solid_add_rat_curve(out, v_fxy, v_fmx, &ax_f0, NSEG);
    u32 c_ax_f1 = ff_solid_add_rat_curve(out, v_fmx, v_fxz, &ax_f1, NSEG);
    u32 c_ay_f0 = ff_solid_add_rat_curve(out, v_fyz, v_fmy, &ay_f0, NSEG);
    u32 c_ay_f1 = ff_solid_add_rat_curve(out, v_fmy, v_fyx, &ay_f1, NSEG);
    u32 c_az_f0 = ff_solid_add_rat_curve(out, v_fzx, v_fmz, &az_f0, NSEG);
    u32 c_az_f1 = ff_solid_add_rat_curve(out, v_fmz, v_fzy, &az_f1, NSEG);

    u32 c_lx_y = ff_solid_add_line_curve(out, v_fxy, v_pxy);
    u32 c_lx_m = ff_solid_add_line_curve(out, v_fmx, v_mx);
    u32 c_lx_z = ff_solid_add_line_curve(out, v_fxz, v_pxz);
    u32 c_ly_z = ff_solid_add_line_curve(out, v_fyz, v_pyz);
    u32 c_ly_m = ff_solid_add_line_curve(out, v_fmy, v_my);
    u32 c_ly_x = ff_solid_add_line_curve(out, v_fyx, v_pyx);
    u32 c_lz_x = ff_solid_add_line_curve(out, v_fzx, v_pzx);
    u32 c_lz_m = ff_solid_add_line_curve(out, v_fmz, v_mz);
    u32 c_lz_y = ff_solid_add_line_curve(out, v_fzy, v_pzy);

    u32 c_x_00 = ff_solid_add_line_curve(out, v_000, v_100);
    u32 c_x_01 = ff_solid_add_line_curve(out, v_001, v_fyz);
    u32 c_x_10 = ff_solid_add_line_curve(out, v_010, v_fzy);
    u32 c_y_00 = ff_solid_add_line_curve(out, v_000, v_010);
    u32 c_y_01 = ff_solid_add_line_curve(out, v_001, v_fxz);
    u32 c_y_10 = ff_solid_add_line_curve(out, v_100, v_fzx);
    u32 c_z_00 = ff_solid_add_line_curve(out, v_000, v_001);
    u32 c_z_10 = ff_solid_add_line_curve(out, v_100, v_fyx);
    u32 c_z_01 = ff_solid_add_line_curve(out, v_010, v_fxy);

    /* Emit 6 bicubic setback corner faces */
    const u32 sec_c[6][4] = {
        { c_sp[0], c_ax_s1, c_sz0,   c_sp[1] },
        { c_sp[1], c_sz1,   c_ay_s0, c_sp[2] },
        { c_sp[2], c_ay_s1, c_sx0,   c_sp[3] },
        { c_sp[3], c_sx1,   c_az_s0, c_sp[4] },
        { c_sp[4], c_az_s1, c_sy0,   c_sp[5] },
        { c_sp[5], c_sy1,   c_ax_s0, c_sp[0] }
    };
    const bool sec_r[6][4] = {
        { false, false, true,  true },
        { false, false, false, true },
        { false, false, true,  true },
        { false, false, false, true },
        { false, false, true,  true },
        { false, false, false, true }
    };
    for (int k = 0; k < 6; k++) {
        ff_solid_add_rect_bezier_face(out, &sec[k], sec_c[k], sec_r[k], NSEG, NSEG);
        ff_patch_clear(&sec[k]);
    }

    /* Emit 6 cylindrical edge-fillet strips (deg 3x1) */
    const BrepFfRatCurve3 *cfar[6] = { &ax_f0, &ax_f1, &ay_f0, &ay_f1, &az_f0, &az_f1 };
    const BrepFfRatCurve3 *cset[6] = { &ax_s0, &ax_s1, &ay_s0, &ay_s1, &az_s0, &az_s1 };
    const u32 cyl_c[6][4] = {
        { c_ax_f0, c_lx_m, c_ax_s0, c_lx_y },
        { c_ax_f1, c_lx_z, c_ax_s1, c_lx_m },
        { c_ay_f0, c_ly_m, c_ay_s0, c_ly_z },
        { c_ay_f1, c_ly_x, c_ay_s1, c_ly_m },
        { c_az_f0, c_lz_m, c_az_s0, c_lz_x },
        { c_az_f1, c_lz_y, c_az_s1, c_lz_m }
    };
    const bool cyl_r[4] = { false, false, true, true };
    for (int k = 0; k < 6; k++) {
        BrepFfPatch cp; ff_patch_init(&cp, 1u, BREP_FF_PATCH_BEZIER);
        cp.deg_u = 3; cp.deg_v = 1; cp.is_rational = true;
        for (int i = 0; i <= 3; i++) {
            ff_v3_copy(&cp.ctrl[i][0], &cfar[k]->ctrl[i]); br_copy(&cp.w[i][0], &cfar[k]->w[i]);
            ff_v3_copy(&cp.ctrl[i][1], &cset[k]->ctrl[i]); br_copy(&cp.w[i][1], &cset[k]->w[i]);
        }
        ff_solid_add_rect_bezier_face(out, &cp, cyl_c[k], cyl_r, NSEG, 1u);
        ff_patch_clear(&cp);
    }

    /* Emit 6 planar box faces */
    BrepFfPatch pl;
    /* +Z face (z = z1) */
    {
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &x0, &y0, &z1);
        ff_v3_set_i64(&pl.e1, 1u, 1, 0, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 1, 0); ff_v3_set_i64(&pl.axis, 1u, 0, 0, 1);
        u32 cs[6] = { c_x_01, c_ly_z, c_sz1, c_sz0, c_lx_z, c_y_01 };
        bool rs[6] = { false, false, true, false, true, true };
        BrepFfFaceLoop lp = { false, 6u, cs, rs };
        ff_solid_add_planar_face(out, &pl, 1u, &lp);
        ff_patch_clear(&pl);
    }
    /* +X face (x = x1) */
    {
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &x1, &y0, &z0);
        ff_v3_set_i64(&pl.e1, 1u, 0, 1, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 0, 1); ff_v3_set_i64(&pl.axis, 1u, 1, 0, 0);
        u32 cs[6] = { c_y_10, c_lz_x, c_sx1, c_sx0, c_ly_x, c_z_10 };
        bool rs[6] = { false, false, true, false, true, true };
        BrepFfFaceLoop lp = { false, 6u, cs, rs };
        ff_solid_add_planar_face(out, &pl, 1u, &lp);
        ff_patch_clear(&pl);
    }
    /* +Y face (y = y1) */
    {
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &x1, &y1, &z0);
        ff_v3_set_i64(&pl.e1, 1u, -1, 0, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 0, 1); ff_v3_set_i64(&pl.axis, 1u, 0, 1, 0);
        u32 cs[6] = { c_x_10, c_lz_y, c_sy0, c_sy1, c_lx_y, c_z_01 };
        bool rs[6] = { true, true, true, false, true, true };
        /* Note: verify loop orientation CCW wrt +Y: v_fzy -> v_010 (-X, c_x_10 rev=true), v_010 -> v_fxy (+Z, c_z_01 rev=false),
         * v_fxy -> v_pxy (+X, c_lx_y rev=false), v_pxy -> v_ny (c_sy1 rev=true), v_ny -> v_pzy (c_sy0 rev=false), v_pzy -> v_fzy (c_lz_y rev=true)! */
        u32 cy_s[6] = { c_x_10, c_z_01, c_lx_y, c_sy1, c_sy0, c_lz_y };
        bool ry_s[6] = { true, false, false, true, false, true };
        (void)cs; (void)rs;
        BrepFfFaceLoop lp = { false, 6u, cy_s, ry_s };
        ff_solid_add_planar_face(out, &pl, 1u, &lp);
        ff_patch_clear(&pl);
    }
    /* -Z face (z = z0) */
    {
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &x0, &y0, &z0);
        ff_v3_set_i64(&pl.e1, 1u, 0, 1, 0); ff_v3_set_i64(&pl.e2, 1u, 1, 0, 0); ff_v3_set_i64(&pl.axis, 1u, 0, 0, -1);
        u32 cs[6] = { c_y_00, c_x_10, c_az_f1, c_az_f0, c_y_10, c_x_00 };
        bool rs[6] = { false, false, true, true, true, true };
        BrepFfFaceLoop lp = { false, 6u, cs, rs };
        ff_solid_add_planar_face(out, &pl, 1u, &lp);
        ff_patch_clear(&pl);
    }
    /* -X face (x = x0) */
    {
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &x0, &y1, &z0);
        ff_v3_set_i64(&pl.e1, 1u, 0, -1, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 0, 1); ff_v3_set_i64(&pl.axis, 1u, -1, 0, 0);
        u32 cs[6] = { c_y_00, c_z_00, c_y_01, c_ax_f1, c_ax_f0, c_z_01 };
        bool rs[6] = { true, false, false, true, true, true };
        BrepFfFaceLoop lp = { false, 6u, cs, rs };
        ff_solid_add_planar_face(out, &pl, 1u, &lp);
        ff_patch_clear(&pl);
    }
    /* -Y face (y = y0) */
    {
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &x0, &y0, &z0);
        ff_v3_set_i64(&pl.e1, 1u, 1, 0, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 0, 1); ff_v3_set_i64(&pl.axis, 1u, 0, -1, 0);
        u32 cs[6] = { c_x_00, c_z_10, c_ay_f1, c_ay_f0, c_x_01, c_z_00 };
        bool rs[6] = { false, false, true, true, true, true };
        BrepFfFaceLoop lp = { false, 6u, cs, rs };
        ff_solid_add_planar_face(out, &pl, 1u, &lp);
        ff_patch_clear(&pl);
    }

    /* Cleanup temporaries */
    ff_rcurve_clear(&ax_s0); ff_rcurve_clear(&ax_s1); ff_rcurve_clear(&ax_f0); ff_rcurve_clear(&ax_f1);
    ff_rcurve_clear(&ay_s0); ff_rcurve_clear(&ay_s1); ff_rcurve_clear(&ay_f0); ff_rcurve_clear(&ay_f1);
    ff_rcurve_clear(&az_s0); ff_rcurve_clear(&az_s1); ff_rcurve_clear(&az_f0); ff_rcurve_clear(&az_f1);
    ff_v3_clear(&Pc); ff_v3_clear(&Nz); ff_v3_clear(&Nx); ff_v3_clear(&Ny);
    ff_v3_clear(&c_z); ff_v3_clear(&c_x); ff_v3_clear(&c_y); ff_v3_clear(&t_a); ff_v3_clear(&t_b);
    ff_v3_clear(&ax_x); ff_v3_clear(&ax_y); ff_v3_clear(&ax_z); ff_v3_clear(&p_off);
    ff_v3_clear(&tz_to_xz); ff_v3_clear(&tz_to_yz); ff_v3_clear(&tx_to_yx); ff_v3_clear(&tx_to_zx);
    ff_v3_clear(&ty_to_zy); ff_v3_clear(&ty_to_xy);
    for (int s = 0; s < 6; s++) {
        ff_v3_clear(&d_spoke[s]); ff_v3_clear(&spoke_end[s]); ff_v3_clear(&spoke_p2[s]);
        for (int i = 0; i < 4; i++) ff_v3_clear(&spoke_cp[s][i]);
    }
    br_clear(&x0); br_clear(&y0); br_clear(&z0); br_clear(&x1); br_clear(&y1); br_clear(&z1);
    br_clear(&rx); br_clear(&ry); br_clear(&rz); br_clear(&S);
    br_clear(&xs); br_clear(&ys); br_clear(&zs); br_clear(&zero);
    br_clear(&y1_rx); br_clear(&z1_rx); br_clear(&x1_ry); br_clear(&z1_ry); br_clear(&x1_rz); br_clear(&y1_rz);
    br_clear(&r3); br_clear(&r_rec); br_clear(&r1_4); br_clear(&r1_2); br_clear(&r1_6);
    br_clear(&tau); br_clear(&lam); br_clear(&r4_5);

    u64 vrc = brep_freeform_solid_verify_x64(ctx, out, rep);
    if (vrc != BREP_OK) brep_freeform_solid_free(out);
    return vrc;
}

u64 brep_fillet_variable_canal_box(BrepCtx *ctx,
                                   BrepFreeformSolid *out,
                                   const double box_min[3],
                                   const double box_max[3],
                                   double r0_d,
                                   double r1_d,
                                   double r_opp_d,
                                   BrepFfReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!out || !ff_vec3_finite(box_min) || !ff_vec3_finite(box_max) ||
        !isfinite(r0_d) || !isfinite(r1_d) || !isfinite(r_opp_d)) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "non-finite canal fillet parameters"); }
        return BREP_ERR_DEGENERATE;
    }
    brep_freeform_solid_init(out, BREP_NF_Q);
    double dx = box_max[0] - box_min[0], dy = box_max[1] - box_min[1], dz = box_max[2] - box_min[2];
    if (dx <= 1e-4 || dy <= 1e-4 || dz <= 1e-4 || r0_d <= 1e-6 || r1_d <= 1e-6 || r_opp_d <= 1e-6 ||
        fmax(r0_d, r1_d) + r_opp_d >= dx - 1e-4 || fmax(r0_d, r1_d) >= dy - 1e-4 || r_opp_d >= dy - 1e-4) {
        brep_freeform_solid_free(out);
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid canal fillet extents"); }
        return BREP_ERR_DEGENERATE;
    }

    BrepBigRat X0, X1, Y0, Y1, Z0, Z1, r0, r1, rnw, dZ, dr, alpha, a2, w1, w2, r1q, r2q;
    br_init(&X0); br_init(&X1); br_init(&Y0); br_init(&Y1); br_init(&Z0); br_init(&Z1);
    br_init(&r0); br_init(&r1); br_init(&rnw); br_init(&dZ); br_init(&dr);
    br_init(&alpha); br_init(&a2); br_init(&w1); br_init(&w2); br_init(&r1q); br_init(&r2q);
    ff_br_snap(&X0, box_min[0], 1000LL); ff_br_snap(&Y0, box_min[1], 1000LL); ff_br_snap(&Z0, box_min[2], 1000LL);
    ff_br_snap(&X1, box_max[0], 1000LL); ff_br_snap(&Y1, box_max[1], 1000LL); ff_br_snap(&Z1, box_max[2], 1000LL);
    ff_br_snap(&r0, r0_d, 1000LL); ff_br_snap(&r1, r1_d, 1000LL); ff_br_snap(&rnw, r_opp_d, 1000LL);
    br_set_i64(&r1q, 1, 1); br_set_i64(&r2q, 2, 1);
    br_sub(&dZ, &Z1, &Z0); br_sub(&dr, &r1, &r0); br_div(&alpha, &dr, &dZ);
    br_mul(&a2, &alpha, &alpha); br_add(&w1, &r1q, &a2); br_mul(&w2, &r2q, &w1);

    BrepFfPatch p_ne, p_nw;
    ff_patch_init(&p_ne, 1u, BREP_FF_PATCH_BEZIER);
    p_ne.deg_u = 2; p_ne.deg_v = 1; p_ne.is_rational = true;
    ff_patch_init(&p_nw, 1u, BREP_FF_PATCH_BEZIER);
    p_nw.deg_u = 2; p_nw.deg_v = 1; p_nw.is_rational = true;

    const BrepBigRat *zs[2] = { &Z0, &Z1 };
    const BrepBigRat *rs[2] = { &r0, &r1 };
    const BrepBigRat *wne[3] = { &r1q, &w1, &w2 };
    const BrepBigRat *wnw[3] = { &r1q, &r1q, &r2q };
    BrepBigRat t1, t2; br_init(&t1); br_init(&t2);
    for (int j = 0; j < 2; j++) {
        br_sub(&t1, &Y1, rs[j]); br_sub(&t2, &X1, rs[j]);
        ff_v3_set_q3(&p_ne.ctrl[0][j], 1u, &X1, &t1, zs[j]);
        ff_v3_set_q3(&p_ne.ctrl[1][j], 1u, &X1, &Y1, zs[j]);
        ff_v3_set_q3(&p_ne.ctrl[2][j], 1u, &t2, &Y1, zs[j]);
        br_add(&t1, &X0, &rnw); br_sub(&t2, &Y1, &rnw);
        ff_v3_set_q3(&p_nw.ctrl[0][j], 1u, &t1, &Y1, zs[j]);
        ff_v3_set_q3(&p_nw.ctrl[1][j], 1u, &X0, &Y1, zs[j]);
        ff_v3_set_q3(&p_nw.ctrl[2][j], 1u, &X0, &t2, zs[j]);
        for (int i = 0; i < 3; i++) {
            br_copy(&p_ne.w[i][j], wne[i]);
            br_copy(&p_nw.w[i][j], wnw[i]);
        }
    }
    br_clear(&t1); br_clear(&t2);

    BrepVec3Nf tv; ff_v3_init(&tv, 1u);
    ff_v3_set_q3(&tv, 1u, &X0, &Y0, &Z0); u32 v_sw0 = ff_solid_add_vert(out, &tv);
    ff_v3_set_q3(&tv, 1u, &X1, &Y0, &Z0); u32 v_se0 = ff_solid_add_vert(out, &tv);
    u32 v_ne0x = ff_solid_add_vert(out, &p_ne.ctrl[0][0]);
    u32 v_ne0y = ff_solid_add_vert(out, &p_ne.ctrl[2][0]);
    u32 v_nw0y = ff_solid_add_vert(out, &p_nw.ctrl[0][0]);
    u32 v_nw0x = ff_solid_add_vert(out, &p_nw.ctrl[2][0]);

    ff_v3_set_q3(&tv, 1u, &X0, &Y0, &Z1); u32 v_sw1 = ff_solid_add_vert(out, &tv);
    ff_v3_set_q3(&tv, 1u, &X1, &Y0, &Z1); u32 v_se1 = ff_solid_add_vert(out, &tv);
    u32 v_ne1x = ff_solid_add_vert(out, &p_ne.ctrl[0][1]);
    u32 v_ne1y = ff_solid_add_vert(out, &p_ne.ctrl[2][1]);
    u32 v_nw1y = ff_solid_add_vert(out, &p_nw.ctrl[0][1]);
    u32 v_nw1x = ff_solid_add_vert(out, &p_nw.ctrl[2][1]);
    ff_v3_clear(&tv);

    BrepFfRatCurve3 iso;
    u32 c_b_s = ff_solid_add_line_curve(out, v_sw0, v_se0);
    u32 c_b_e = ff_solid_add_line_curve(out, v_se0, v_ne0x);
    ff_extract_patch_iso(&p_ne, 1u, 0, &iso); u32 c_b_ne = ff_solid_add_rat_curve(out, v_ne0x, v_ne0y, &iso, 20u); ff_rcurve_clear(&iso);
    u32 c_b_n = ff_solid_add_line_curve(out, v_ne0y, v_nw0y);
    ff_extract_patch_iso(&p_nw, 1u, 0, &iso); u32 c_b_nw = ff_solid_add_rat_curve(out, v_nw0y, v_nw0x, &iso, 20u); ff_rcurve_clear(&iso);
    u32 c_b_w = ff_solid_add_line_curve(out, v_nw0x, v_sw0);

    u32 c_t_s = ff_solid_add_line_curve(out, v_sw1, v_se1);
    u32 c_t_e = ff_solid_add_line_curve(out, v_se1, v_ne1x);
    ff_extract_patch_iso(&p_ne, 1u, 2, &iso); u32 c_t_ne = ff_solid_add_rat_curve(out, v_ne1x, v_ne1y, &iso, 20u); ff_rcurve_clear(&iso);
    u32 c_t_n = ff_solid_add_line_curve(out, v_ne1y, v_nw1y);
    ff_extract_patch_iso(&p_nw, 1u, 2, &iso); u32 c_t_nw = ff_solid_add_rat_curve(out, v_nw1y, v_nw1x, &iso, 20u); ff_rcurve_clear(&iso);
    u32 c_t_w = ff_solid_add_line_curve(out, v_nw1x, v_sw1);

    u32 c_v_sw  = ff_solid_add_line_curve(out, v_sw0,  v_sw1);
    u32 c_v_se  = ff_solid_add_line_curve(out, v_se0,  v_se1);
    u32 c_v_nex = ff_solid_add_line_curve(out, v_ne0x, v_ne1x);
    u32 c_v_ney = ff_solid_add_line_curve(out, v_ne0y, v_ne1y);
    u32 c_v_nwy = ff_solid_add_line_curve(out, v_nw0y, v_nw1y);
    u32 c_v_nwx = ff_solid_add_line_curve(out, v_nw0x, v_nw1x);

    const bool rect_r[4] = { false, false, true, true };
    u32 ne_c[4] = { c_b_ne, c_v_ney, c_t_ne, c_v_nex };
    u32 nw_c[4] = { c_b_nw, c_v_nwx, c_t_nw, c_v_nwy };
    ff_solid_add_rect_bezier_face(out, &p_ne, ne_c, rect_r, 20u, 1u);
    ff_solid_add_rect_bezier_face(out, &p_nw, nw_c, rect_r, 20u, 1u);
    ff_patch_clear(&p_ne); ff_patch_clear(&p_nw);

    BrepFfPatch pl;
    { /* Bottom -Z */
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &X0, &Y0, &Z0);
        ff_v3_set_i64(&pl.e1, 1u, 0, 1, 0); ff_v3_set_i64(&pl.e2, 1u, 1, 0, 0); ff_v3_set_i64(&pl.axis, 1u, 0, 0, -1);
        u32 cs[6] = { c_b_w, c_b_nw, c_b_n, c_b_ne, c_b_e, c_b_s };
        bool rs[6] = { true, true, true, true, true, true };
        BrepFfFaceLoop lp = { false, 6u, cs, rs };
        ff_solid_add_planar_face(out, &pl, 1u, &lp); ff_patch_clear(&pl);
    }
    { /* Top +Z */
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &X0, &Y0, &Z1);
        ff_v3_set_i64(&pl.e1, 1u, 1, 0, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 1, 0); ff_v3_set_i64(&pl.axis, 1u, 0, 0, 1);
        u32 cs[6] = { c_t_s, c_t_e, c_t_ne, c_t_n, c_t_nw, c_t_w };
        bool rs[6] = { false, false, false, false, false, false };
        BrepFfFaceLoop lp = { false, 6u, cs, rs };
        ff_solid_add_planar_face(out, &pl, 1u, &lp); ff_patch_clear(&pl);
    }
    { /* -Y */
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &X0, &Y0, &Z0);
        ff_v3_set_i64(&pl.e1, 1u, 1, 0, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 0, 1); ff_v3_set_i64(&pl.axis, 1u, 0, -1, 0);
        u32 cs[4] = { c_b_s, c_v_se, c_t_s, c_v_sw };
        BrepFfFaceLoop lp = { false, 4u, cs, (bool *)rect_r };
        ff_solid_add_planar_face(out, &pl, 1u, &lp); ff_patch_clear(&pl);
    }
    { /* +X */
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &X1, &Y0, &Z0);
        ff_v3_set_i64(&pl.e1, 1u, 0, 1, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 0, 1); ff_v3_set_i64(&pl.axis, 1u, 1, 0, 0);
        u32 cs[4] = { c_b_e, c_v_nex, c_t_e, c_v_se };
        BrepFfFaceLoop lp = { false, 4u, cs, (bool *)rect_r };
        ff_solid_add_planar_face(out, &pl, 1u, &lp); ff_patch_clear(&pl);
    }
    { /* +Y */
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &X1, &Y1, &Z0);
        ff_v3_set_i64(&pl.e1, 1u, -1, 0, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 0, 1); ff_v3_set_i64(&pl.axis, 1u, 0, 1, 0);
        u32 cs[4] = { c_b_n, c_v_nwy, c_t_n, c_v_ney };
        BrepFfFaceLoop lp = { false, 4u, cs, (bool *)rect_r };
        ff_solid_add_planar_face(out, &pl, 1u, &lp); ff_patch_clear(&pl);
    }
    { /* -X */
        ff_patch_init(&pl, 1u, BREP_FF_PATCH_PLANAR);
        ff_v3_set_q3(&pl.origin, 1u, &X0, &Y1, &Z0);
        ff_v3_set_i64(&pl.e1, 1u, 0, -1, 0); ff_v3_set_i64(&pl.e2, 1u, 0, 0, 1); ff_v3_set_i64(&pl.axis, 1u, -1, 0, 0);
        u32 cs[4] = { c_b_w, c_v_sw, c_t_w, c_v_nwx };
        BrepFfFaceLoop lp = { false, 4u, cs, (bool *)rect_r };
        ff_solid_add_planar_face(out, &pl, 1u, &lp); ff_patch_clear(&pl);
    }

    br_clear(&X0); br_clear(&X1); br_clear(&Y0); br_clear(&Y1); br_clear(&Z0); br_clear(&Z1);
    br_clear(&r0); br_clear(&r1); br_clear(&rnw); br_clear(&dZ); br_clear(&dr);
    br_clear(&alpha); br_clear(&a2); br_clear(&w1); br_clear(&w2); br_clear(&r1q); br_clear(&r2q);

    u64 vrc = brep_freeform_solid_verify_x64(ctx, out, rep);
    if (vrc != BREP_OK) brep_freeform_solid_free(out);
    return vrc;
}
