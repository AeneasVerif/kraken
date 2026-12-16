/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Wave 2 Core: Exact Minkowski Erosion A (-) B_r, Morphological Opening
 * (Convex Rounding), Morphological Closing (Concave Filleting), Combined
 * Round+Fillet, Thin-Wall Shelling (Closed / Open-Face / Pierced Port),
 * and Exact Ball-Mill Polyline Sweeps & Swept Cuts.
 */

/* ============================================================================
 * 1. Exact Rational Bounding Box & Notch Helpers
 * ============================================================================ */

static bool mink_shell_bbox_rat(const BrepShell *sh, BrepBigRat bmin[3], BrepBigRat bmax[3]) {
    if (!sh || sh->nf.deg != 1u || sh->n_gverts == 0u) return false;
    BrepBigRat v[3];
    for (int c = 0; c < 3; c++) br_init(&v[c]);
    for (u32 i = 0; i < sh->n_gverts; i++) {
        if (!sh->gverts[i].x.is_nf || !sh->gverts[i].y.is_nf || !sh->gverts[i].z.is_nf) {
            for (int c = 0; c < 3; c++) br_clear(&v[c]);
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
    for (int c = 0; c < 3; c++) br_clear(&v[c]);
    return true;
}

/* Build eroded inner box for closed erosion or open-face shelling.
 * Strictly validates that the inner box intersects the original box interior:
 * - CLOSED:       2*r < span on all 3 axes (lo[c] < hi[c])
 * - OPEN_POS_*:   r < full_span on open axis (lo[a] < bmax[a]) and 2*r < span on other 2 axes
 * - OPEN_NEG_*:   r < full_span on open axis (hi[a] > bmin[a]) and 2*r < span on other 2 axes */
static bool mink_make_shrunk_box_rat(BrepShell *out,
                                     const BrepBigRat bmin[3], const BrepBigRat bmax[3],
                                     const BrepBigRat *r, BrepMinkShellOpenFace open_face) {
    memset(out, 0, sizeof(*out));
    BrepBigRat lo[3], hi[3], span;
    br_init(&span);
    for (int c = 0; c < 3; c++) {
        br_init(&lo[c]); br_init(&hi[c]);
        br_add(&lo[c], &bmin[c], r);
        br_sub(&hi[c], &bmax[c], r);
    }

    bool ok = true;
    int open_axis = -1;
    bool open_pos = false;
    switch (open_face) {
        case BREP_MINK_SHELL_CLOSED:     break;
        case BREP_MINK_SHELL_OPEN_POS_Z: open_axis = 2; open_pos = true;  break;
        case BREP_MINK_SHELL_OPEN_NEG_Z: open_axis = 2; open_pos = false; break;
        case BREP_MINK_SHELL_OPEN_POS_X: open_axis = 0; open_pos = true;  break;
        case BREP_MINK_SHELL_OPEN_NEG_X: open_axis = 0; open_pos = false; break;
        case BREP_MINK_SHELL_OPEN_POS_Y: open_axis = 1; open_pos = true;  break;
        case BREP_MINK_SHELL_OPEN_NEG_Y: open_axis = 1; open_pos = false; break;
        default: ok = false; break;
    }

    if (ok && open_axis >= 0) {
        if (open_pos) {
            /* Must strictly penetrate original box: bmin[a] + r < bmax[a] */
            if (br_cmp(&lo[open_axis], &bmax[open_axis]) >= 0) ok = false;
            br_add(&hi[open_axis], &bmax[open_axis], r);
        } else {
            /* Must strictly penetrate original box: bmax[a] - r > bmin[a] */
            if (br_cmp(&hi[open_axis], &bmin[open_axis]) <= 0) ok = false;
            br_sub(&lo[open_axis], &bmin[open_axis], r);
        }
    }

    for (int c = 0; c < 3 && ok; c++) {
        br_sub(&span, &hi[c], &lo[c]);
        if (span.num.sign <= 0) ok = false;
    }
    u64 rc = ok ? brep_make_box_rat(out, lo[0], lo[1], lo[2], hi[0], hi[1], hi[2]) : BREP_ERR_DEGENERATE;
    if (rc != BREP_OK) brep_shell_free(out);
    for (int c = 0; c < 3; c++) { br_clear(&lo[c]); br_clear(&hi[c]); }
    br_clear(&span);
    return (rc == BREP_OK);
}

/* Extend an axis-aligned notch box N_i outward by margin M on every face touching d(B_outer). */
static void mink_extend_notch_box_rat(BrepBigRat nlo[3], BrepBigRat nhi[3],
                                      const BrepBigRat blo[3], const BrepBigRat bhi[3],
                                      const BrepBigRat *margin) {
    for (int c = 0; c < 3; c++) {
        if (br_cmp(&nlo[c], &blo[c]) == 0) br_sub(&nlo[c], &nlo[c], margin);
        if (br_cmp(&nhi[c], &bhi[c]) == 0) br_add(&nhi[c], &nhi[c], margin);
    }
}

/* ============================================================================
 * 2. Exact Minkowski Erosion A (-) B_r (Duality + Analytical Fast Paths)
 * ============================================================================ */

static u64 mink_erode_core_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                               BrepBigRat r, BrepMinkShellOpenFace open_face,
                               BrepMinkowskiReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || r.num.sign <= 0) return BREP_ERR_DEGENERATE;

    /* Fast Path 1: Axis-aligned box */
    BrepBigRat bx0, by0, bz0, bx1, by1, bz1;
    br_init(&bx0); br_init(&by0); br_init(&bz0);
    br_init(&bx1); br_init(&by1); br_init(&bz1);
    if (mink_detect_axis_box_rat(sh, &bx0, &by0, &bz0, &bx1, &by1, &bz1)) {
        BrepBigRat blo[3] = { bx0, by0, bz0 };
        BrepBigRat bhi[3] = { bx1, by1, bz1 };
        u64 vrc = BREP_ERR_DEGENERATE;
        bool ok = false;
        if (minkp_live_erode_box_rat(ctx, out, blo, bhi, &r, open_face, &vrc)) {
            ok = (vrc == BREP_OK);
        } else {
            ok = mink_make_shrunk_box_rat(out, blo, bhi, &r, open_face);
        }
        br_clear(&bx0); br_clear(&by0); br_clear(&bz0);
        br_clear(&bx1); br_clear(&by1); br_clear(&bz1);
        if (rep) rep->n_convex_parts = 1u;
        return ok ? BREP_OK : BREP_ERR_DEGENERATE;
    }

    /* Fast Path 2: Rounded box K (+) B_{r0} -> exact cancellation (K (+) B_{r0}) (-) B_r! */
    BrepBigRat r0; br_init(&r0);
    if (mink_detect_rounded_box_rat(sh, &bx0, &by0, &bz0, &bx1, &by1, &bz1, &r0)) {
        BrepBigRat olo[3], ohi[3], two, two_r, span;
        br_init(&two); br_init(&two_r); br_init(&span);
        br_set_i64(&two, 2, 1);
        br_mul(&two_r, &two, &r);
        BrepBigRat clo[3] = { bx0, by0, bz0 }, chi[3] = { bx1, by1, bz1 };
        for (int c = 0; c < 3; c++) {
            br_init(&olo[c]); br_init(&ohi[c]);
            br_sub(&olo[c], &clo[c], &r0);
            br_add(&ohi[c], &chi[c], &r0);
        }

        int open_axis = -1;
        bool open_pos = false;
        bool bounds_ok = true;
        switch (open_face) {
            case BREP_MINK_SHELL_CLOSED:     break;
            case BREP_MINK_SHELL_OPEN_POS_Z: open_axis = 2; open_pos = true;  break;
            case BREP_MINK_SHELL_OPEN_NEG_Z: open_axis = 2; open_pos = false; break;
            case BREP_MINK_SHELL_OPEN_POS_X: open_axis = 0; open_pos = true;  break;
            case BREP_MINK_SHELL_OPEN_NEG_X: open_axis = 0; open_pos = false; break;
            case BREP_MINK_SHELL_OPEN_POS_Y: open_axis = 1; open_pos = true;  break;
            case BREP_MINK_SHELL_OPEN_NEG_Y: open_axis = 1; open_pos = false; break;
            default: bounds_ok = false; break;
        }
        /* Strictly validate r < full outer span on open axis and 2*r < outer span on closed axes */
        for (int c = 0; c < 3 && bounds_ok; c++) {
            br_sub(&span, &ohi[c], &olo[c]);
            if (c == open_axis) {
                if (br_cmp(&r, &span) >= 0) bounds_ok = false;
            } else {
                if (br_cmp(&two_r, &span) >= 0) bounds_ok = false;
            }
        }
        for (int c = 0; c < 3; c++) { br_clear(&olo[c]); br_clear(&ohi[c]); }
        br_clear(&two); br_clear(&two_r); br_clear(&span);

        u64 rc = BREP_ERR_DEGENERATE;
        if (bounds_ok) {
            BrepBigRat r_rem; br_init(&r_rem);
            br_sub(&r_rem, &r0, &r);
            if (open_axis >= 0) {
                BrepBigRat ext; br_init(&ext); br_add(&ext, &r0, &r);
                if (open_axis == 2 && open_pos)  br_add(&bz1, &bz1, &ext);
                if (open_axis == 2 && !open_pos) br_sub(&bz0, &bz0, &ext);
                if (open_axis == 0 && open_pos)  br_add(&bx1, &bx1, &ext);
                if (open_axis == 0 && !open_pos) br_sub(&bx0, &bx0, &ext);
                if (open_axis == 1 && open_pos)  br_add(&by1, &by1, &ext);
                if (open_axis == 1 && !open_pos) br_sub(&by0, &by0, &ext);
                br_clear(&ext);
            }
            if (r_rem.num.sign > 0) {
                rc = brep_minkowski_make_rounded_box_rat(out, bx0, by0, bz0, bx1, by1, bz1, r_rem);
            } else if (r_rem.num.sign == 0) {
                rc = brep_make_box_rat(out, bx0, by0, bz0, bx1, by1, bz1);
                if (rc != BREP_OK) brep_shell_free(out);
            } else {
                BrepBigRat excess; br_init(&excess); mink_br_neg(&excess, &r_rem);
                BrepBigRat nlo[3] = { bx0, by0, bz0 }, nhi[3] = { bx1, by1, bz1 };
                rc = mink_make_shrunk_box_rat(out, nlo, nhi, &excess, BREP_MINK_SHELL_CLOSED)
                     ? BREP_OK : BREP_ERR_DEGENERATE;
                br_clear(&excess);
            }
            br_clear(&r_rem);
        }
        br_clear(&r0);
        br_clear(&bx0); br_clear(&by0); br_clear(&bz0);
        br_clear(&bx1); br_clear(&by1); br_clear(&bz1);
        if (rep) rep->n_convex_parts = 1u;
        return rc;
    }
    br_clear(&r0);
    br_clear(&bx0); br_clear(&by0); br_clear(&bz0);
    br_clear(&bx1); br_clear(&by1); br_clear(&bz1);

    /* Fast Path 3: Sphere */
    BrepBigRat sc[3], sR;
    for (int c = 0; c < 3; c++) br_init(&sc[c]);
    br_init(&sR);
    if (mink_detect_sphere_rat(sh, sc, &sR)) {
        u64 rc = (open_face == BREP_MINK_SHELL_CLOSED) ? BREP_ERR_DEGENERATE : BREP_ERR_UNSUPPORTED;
        if (open_face == BREP_MINK_SHELL_CLOSED) {
            BrepBigRat nr; br_init(&nr); br_sub(&nr, &sR, &r);
            if (nr.num.sign > 0) {
                BrepNfElem cx, cy, cz, rn;
                nfe_init(&cx, 1u); nfe_init(&cy, 1u); nfe_init(&cz, 1u); nfe_init(&rn, 1u);
                nfe_set_rat(&cx, 1u, &sc[0]); nfe_set_rat(&cy, 1u, &sc[1]);
                nfe_set_rat(&cz, 1u, &sc[2]); nfe_set_rat(&rn, 1u, &nr);
                rc = brep_make_sphere_nf(out, BREP_NF_Q, cx, cy, cz, rn);
                nfe_clear(&cx); nfe_clear(&cy); nfe_clear(&cz); nfe_clear(&rn);
                if (rc != BREP_OK) brep_shell_free(out);
            }
            br_clear(&nr);
        }
        br_clear(&sR);
        for (int c = 0; c < 3; c++) br_clear(&sc[c]);
        if (rep) rep->n_convex_parts = 1u;
        return rc;
    }
    br_clear(&sR);
    for (int c = 0; c < 3; c++) br_clear(&sc[c]);

    /* Fast Path 4: Z-Cylinder (supports CLOSED, OPEN_POS_Z, OPEN_NEG_Z; rejects X/Y open faces) */
    BrepBigRat ccx, ccy, cz0, cz1, cR;
    br_init(&ccx); br_init(&ccy); br_init(&cz0); br_init(&cz1); br_init(&cR);
    if (mink_detect_cyl_z_rat(sh, &ccx, &ccy, &cz0, &cz1, &cR)) {
        if (open_face != BREP_MINK_SHELL_CLOSED &&
            open_face != BREP_MINK_SHELL_OPEN_POS_Z &&
            open_face != BREP_MINK_SHELL_OPEN_NEG_Z) {
            br_clear(&ccx); br_clear(&ccy); br_clear(&cz0); br_clear(&cz1); br_clear(&cR);
            return BREP_ERR_UNSUPPORTED;
        }
        BrepBigRat nR, nz0, nz1, ndz;
        br_init(&nR); br_init(&nz0); br_init(&nz1); br_init(&ndz);
        br_sub(&nR, &cR, &r);
        br_add(&nz0, &cz0, &r);
        br_sub(&nz1, &cz1, &r);
        bool z_ok = true;
        if (open_face == BREP_MINK_SHELL_OPEN_POS_Z) {
            if (br_cmp(&nz0, &cz1) >= 0) z_ok = false; /* r >= full height */
            br_add(&nz1, &cz1, &r);
        } else if (open_face == BREP_MINK_SHELL_OPEN_NEG_Z) {
            if (br_cmp(&nz1, &cz0) <= 0) z_ok = false; /* r >= full height */
            br_sub(&nz0, &cz0, &r);
        }
        br_sub(&ndz, &nz1, &nz0);
        u64 rc = BREP_ERR_DEGENERATE;
        if (z_ok && nR.num.sign > 0 && ndz.num.sign > 0) {
            BrepNumField qnf; nf_init_field(&qnf, BREP_NF_Q);
            BrepNfElem ecx, ecy, ez0, ez1, er;
            nfe_init(&ecx, 1u); nfe_init(&ecy, 1u); nfe_init(&ez0, 1u); nfe_init(&ez1, 1u); nfe_init(&er, 1u);
            nfe_set_rat(&ecx, 1u, &ccx); nfe_set_rat(&ecy, 1u, &ccy);
            nfe_set_rat(&ez0, 1u, &nz0); nfe_set_rat(&ez1, 1u, &nz1); nfe_set_rat(&er, 1u, &nR);
            rc = brep_make_cyl_z_nf_elem(out, &qnf, &ecx, &ecy, &ez0, &ez1, &er);
            nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1); nfe_clear(&er);
            nf_clear_field(&qnf);
            if (rc != BREP_OK) brep_shell_free(out);
        }
        br_clear(&nR); br_clear(&nz0); br_clear(&nz1); br_clear(&ndz);
        br_clear(&ccx); br_clear(&ccy); br_clear(&cz0); br_clear(&cz1); br_clear(&cR);
        if (rep) rep->n_convex_parts = 1u;
        return rc;
    }
    br_clear(&ccx); br_clear(&ccy); br_clear(&cz0); br_clear(&cz1); br_clear(&cR);

    /* General Exact Duality: A (-) B_r = B_in \ union_i (N_i (+) B_r), where N = B_outer \ A */
    if (!mink_shell_is_all_planar(sh)) return BREP_ERR_UNSUPPORTED;

    BrepBigRat blo[3], bhi[3];
    for (int c = 0; c < 3; c++) { br_init(&blo[c]); br_init(&bhi[c]); }
    if (!mink_shell_bbox_rat(sh, blo, bhi)) {
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return BREP_ERR_UNSUPPORTED;
    }

    BrepShell b_outer, b_in;
    memset(&b_outer, 0, sizeof(b_outer));
    u64 rc = brep_make_box_rat(&b_outer, blo[0], blo[1], blo[2], bhi[0], bhi[1], bhi[2]);
    if (rc != BREP_OK) {
        brep_shell_free(&b_outer);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc;
    }
    if (!mink_make_shrunk_box_rat(&b_in, blo, bhi, &r, open_face)) {
        brep_shell_free(&b_outer);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return BREP_ERR_DEGENERATE;
    }

    /* Complement inside bounding box: N = B_outer \ A */
    BrepShell notch;
    rc = mink_certified_boolean(ctx, &notch, &b_outer, sh, BREP_OP_DIFFERENCE, rep);
    brep_shell_free(&b_outer);
    if (rc != BREP_OK) {
        brep_shell_free(&b_in);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc;
    }
    if (notch.n_faces == 0u) {
        brep_shell_free(&notch);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        *out = b_in;
        if (rep) rep->n_convex_parts = 1u;
        return BREP_OK;
    }

    BrepShell *nparts = NULL;
    u32 n_nparts = 0u;
    rc = brep_minkowski_decompose_convex(ctx, &notch, &nparts, &n_nparts);
    brep_shell_free(&notch);
    if (rc != BREP_OK) {
        brep_shell_free(&b_in);
        brep_minkowski_free_parts(nparts, n_nparts);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc;
    }
    if (rep) rep->n_convex_parts = n_nparts;

    /* Margin for extending exterior-touching notch faces when open_face is active */
    BrepBigRat three, margin;
    br_init(&three); br_init(&margin);
    br_set_i64(&three, 3, 1);
    br_mul(&margin, &three, &r);

    /* De Morgan iterative subtraction: acc = ((b_in \ (N_0 (+) B_r)) \ (N_1 (+) B_r)) ... */
    BrepShell acc = b_in;
    bool have_acc = true;
    for (u32 i = 0; i < n_nparts && rc == BREP_OK; i++) {
        BrepShell dil_i;
        memset(&dil_i, 0, sizeof(dil_i));
        BrepBigRat nlo[3], nhi[3];
        for (int c = 0; c < 3; c++) { br_init(&nlo[c]); br_init(&nhi[c]); }
        bool is_box = mink_detect_axis_box_rat(&nparts[i], &nlo[0], &nlo[1], &nlo[2], &nhi[0], &nhi[1], &nhi[2]);
        if (is_box && open_face != BREP_MINK_SHELL_CLOSED) {
            mink_extend_notch_box_rat(nlo, nhi, blo, bhi, &margin);
            rc = brep_minkowski_make_rounded_box_rat(&dil_i, nlo[0], nlo[1], nlo[2], nhi[0], nhi[1], nhi[2], r);
        } else {
            rc = mink_dilate_single_convex_rat(&dil_i, &nparts[i], r);
        }
        for (int c = 0; c < 3; c++) { br_clear(&nlo[c]); br_clear(&nhi[c]); }
        if (rc != BREP_OK) break;

        BrepShell next_acc;
        rc = mink_certified_boolean(ctx, &next_acc, &acc, &dil_i, BREP_OP_DIFFERENCE, rep);
        brep_shell_free(&acc);
        brep_shell_free(&dil_i);
        have_acc = (rc == BREP_OK);
        if (rc == BREP_OK) acc = next_acc;
    }

    br_clear(&three); br_clear(&margin);
    brep_minkowski_free_parts(nparts, n_nparts);
    for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }

    if (rc != BREP_OK || !have_acc) {
        if (have_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    if (acc.n_faces == 0u) { brep_shell_free(&acc); return BREP_ERR_DEGENERATE; }
    *out = acc;
    return BREP_OK;
}

u64 brep_minkowski_erode_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             BrepBigRat r, BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    u64 rc = mink_erode_core_rat(ctx, out, sh, r, BREP_MINK_SHELL_CLOSED, rep);
    if (rc != BREP_OK) return rc;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_erode_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             i64 r_num, i64 r_den, BrepMinkowskiReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat rr; br_init(&rr); br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_erode_rat(ctx, out, sh, rr, rep);
    br_clear(&rr);
    return rc;
}

/* ============================================================================
 * 3. Morphological Opening (A (-) B_r) (+) B_r (Convex Rounding!)
 * ============================================================================ */

/* Expand an axis-aligned sub-box P_i inside A toward outer bounds of A so maximal
 * overlapping boxes eliminate artificial internal seams along BSP cut planes. */
static void mink_maximize_box_in_shell(BrepCtx *ctx, const BrepShell *sh,
                                       const BrepBigRat blo[3], const BrepBigRat bhi[3],
                                       BrepBigRat lo[3], BrepBigRat hi[3]) {
    for (int c = 0; c < 3; c++) {
        for (int side = 0; side < 2; side++) {
            BrepBigRat *target = (side == 0) ? &lo[c] : &hi[c];
            const BrepBigRat *bound = (side == 0) ? &blo[c] : &bhi[c];
            if (br_cmp(target, bound) == 0) continue;
            BrepBigRat saved; br_init(&saved); br_copy(&saved, target);
            br_copy(target, bound);
            BrepShell cand, diff;
            memset(&cand, 0, sizeof(cand));
            memset(&diff, 0, sizeof(diff));
            if (brep_make_box_rat(&cand, lo[0], lo[1], lo[2], hi[0], hi[1], hi[2]) == BREP_OK) {
                BrepBoolWitness w; brep_witness_init(&w);
                u64 rc = brep_boolean_exec(ctx, &diff, &w, &cand, sh, BREP_OP_DIFFERENCE);
                brep_witness_free(&w);
                brep_shell_free(&cand);
                bool fits = (rc == BREP_OK && diff.n_faces == 0u);
                brep_shell_free(&diff);
                if (!fits) br_copy(target, &saved);
            } else {
                brep_shell_free(&cand);
                br_copy(target, &saved);
            }
            br_clear(&saved);
        }
    }
}

u64 brep_minkowski_open_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                            BrepBigRat r, BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || r.num.sign <= 0) return BREP_ERR_DEGENERATE;

    /* Fast Path 1: Box -> exact outer-preserving rounded box (A (-) B_r) (+) B_r */
    BrepBigRat bx0, by0, bz0, bx1, by1, bz1;
    br_init(&bx0); br_init(&by0); br_init(&bz0);
    br_init(&bx1); br_init(&by1); br_init(&bz1);
    if (mink_detect_axis_box_rat(sh, &bx0, &by0, &bz0, &bx1, &by1, &bz1)) {
        BrepBigRat ix0, iy0, iz0, ix1, iy1, iz1;
        br_init(&ix0); br_init(&iy0); br_init(&iz0);
        br_init(&ix1); br_init(&iy1); br_init(&iz1);
        br_add(&ix0, &bx0, &r); br_sub(&ix1, &bx1, &r);
        br_add(&iy0, &by0, &r); br_sub(&iy1, &by1, &r);
        br_add(&iz0, &bz0, &r); br_sub(&iz1, &bz1, &r);
        u64 rc = brep_minkowski_make_rounded_box_rat(out, ix0, iy0, iz0, ix1, iy1, iz1, r);
        br_clear(&ix0); br_clear(&iy0); br_clear(&iz0);
        br_clear(&ix1); br_clear(&iy1); br_clear(&iz1);
        br_clear(&bx0); br_clear(&by0); br_clear(&bz0);
        br_clear(&bx1); br_clear(&by1); br_clear(&bz1);
        if (rep) rep->n_convex_parts = 1u;
        return (rc == BREP_OK) ? mink_verify_or_free(ctx, out, rep) : rc;
    }
    br_clear(&bx0); br_clear(&by0); br_clear(&bz0);
    br_clear(&bx1); br_clear(&by1); br_clear(&bz1);

    /* Fast Path 2: Z-Cylinder -> exact outer-preserving toroidal-rim rounded cylinder */
    BrepBigRat ccx, ccy, cz0, cz1, cR;
    br_init(&ccx); br_init(&ccy); br_init(&cz0); br_init(&cz1); br_init(&cR);
    if (mink_detect_cyl_z_rat(sh, &ccx, &ccy, &cz0, &cz1, &cR)) {
        BrepBigRat nR, nz0, nz1;
        br_init(&nR); br_init(&nz0); br_init(&nz1);
        br_sub(&nR, &cR, &r);
        br_add(&nz0, &cz0, &r);
        br_sub(&nz1, &cz1, &r);
        u64 rc = brep_minkowski_make_rounded_cyl_z_rat(out, ccx, ccy, nz0, nz1, nR, r);
        br_clear(&nR); br_clear(&nz0); br_clear(&nz1);
        br_clear(&ccx); br_clear(&ccy); br_clear(&cz0); br_clear(&cz1); br_clear(&cR);
        if (rep) rep->n_convex_parts = 1u;
        return (rc == BREP_OK) ? mink_verify_or_free(ctx, out, rep) : rc;
    }
    br_clear(&ccx); br_clear(&ccy); br_clear(&cz0); br_clear(&cz1); br_clear(&cR);

    /* Fast Path 3: Sphere of radius > r is invariant under opening */
    BrepBigRat sc[3], sR;
    for (int c = 0; c < 3; c++) br_init(&sc[c]);
    br_init(&sR);
    if (mink_detect_sphere_rat(sh, sc, &sR)) {
        bool ok = (br_cmp(&sR, &r) > 0);
        br_clear(&sR);
        for (int c = 0; c < 3; c++) br_clear(&sc[c]);
        if (!ok) return BREP_ERR_DEGENERATE;
        u64 rc = mink_shell_clone(out, sh);
        if (rep) rep->n_convex_parts = 1u;
        return (rc == BREP_OK) ? mink_verify_or_free(ctx, out, rep) : rc;
    }
    br_clear(&sR);
    for (int c = 0; c < 3; c++) br_clear(&sc[c]);

    /* Non-convex rectilinear polyhedron opening: maximal-box cover opening
     * union_i Open(P_i^max, r) (matches exact (A (-) B_r) (+) B_r everywhere except
     * sub-r^3 horn-torus corner pinches at re-entrant top/bottom vertices, which are
     * OCCT-invalid degenerate surfaces). Fails closed on non-box BSP pieces or
     * if any part cannot accommodate radius r (never drops parts or creates 2r gaps!). */
    if (!mink_shell_is_all_planar(sh)) return BREP_ERR_UNSUPPORTED;
    BrepBigRat blo[3], bhi[3];
    for (int c = 0; c < 3; c++) { br_init(&blo[c]); br_init(&bhi[c]); }
    if (!mink_shell_bbox_rat(sh, blo, bhi)) {
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return BREP_ERR_UNSUPPORTED;
    }

    BrepShell *parts = NULL;
    u32 n_parts = 0u;
    u64 rc = brep_minkowski_decompose_convex(ctx, sh, &parts, &n_parts);
    if (rc != BREP_OK || n_parts == 0u) {
        brep_minkowski_free_parts(parts, n_parts);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc ? rc : BREP_ERR_DEGENERATE;
    }
    if (rep) rep->n_convex_parts = n_parts;

    /* Single non-box convex polyhedron (e.g. convex prism): exact erode -> dilate */
    if (n_parts == 1u) {
        BrepShell er;
        rc = mink_erode_core_rat(ctx, &er, &parts[0], r, BREP_MINK_SHELL_CLOSED, rep);
        brep_minkowski_free_parts(parts, n_parts);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        if (rc != BREP_OK) return rc;
        rc = brep_minkowski_dilate_rat(ctx, out, &er, r, rep);
        brep_shell_free(&er);
        return rc;
    }

    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    bool have_acc = false;
    for (u32 i = 0; i < n_parts && rc == BREP_OK; i++) {
        BrepBigRat lo[3], hi[3];
        for (int c = 0; c < 3; c++) { br_init(&lo[c]); br_init(&hi[c]); }
        if (!mink_detect_axis_box_rat(&parts[i], &lo[0], &lo[1], &lo[2], &hi[0], &hi[1], &hi[2])) {
            /* Fail closed on non-box non-convex BSP pieces instead of emitting 2r seam gaps! */
            rc = BREP_ERR_UNSUPPORTED;
            if (rep) snprintf(rep->detail, sizeof(rep->detail),
                              "open: non-convex non-rectilinear polyhedron is unsupported");
        } else {
            mink_maximize_box_in_shell(ctx, sh, blo, bhi, lo, hi);
            BrepBigRat ix0, iy0, iz0, ix1, iy1, iz1;
            br_init(&ix0); br_init(&iy0); br_init(&iz0);
            br_init(&ix1); br_init(&iy1); br_init(&iz1);
            br_add(&ix0, &lo[0], &r); br_sub(&ix1, &hi[0], &r);
            br_add(&iy0, &lo[1], &r); br_sub(&iy1, &hi[1], &r);
            br_add(&iz0, &lo[2], &r); br_sub(&iz1, &hi[2], &r);
            BrepShell rb;
            rc = brep_minkowski_make_rounded_box_rat(&rb, ix0, iy0, iz0, ix1, iy1, iz1, r);
            br_clear(&ix0); br_clear(&iy0); br_clear(&iz0);
            br_clear(&ix1); br_clear(&iy1); br_clear(&iz1);
            if (rc == BREP_OK) {
                if (!have_acc) {
                    acc = rb;
                    have_acc = true;
                } else {
                    BrepShell next_acc;
                    rc = mink_certified_boolean(ctx, &next_acc, &acc, &rb, BREP_OP_UNION, rep);
                    brep_shell_free(&acc);
                    brep_shell_free(&rb);
                    have_acc = (rc == BREP_OK);
                    if (rc == BREP_OK) acc = next_acc;
                }
            } else if (rep) {
                snprintf(rep->detail, sizeof(rep->detail),
                         "open: radius exceeds half-thickness of rectilinear component %u", i);
            }
        }
        for (int c = 0; c < 3; c++) { br_clear(&lo[c]); br_clear(&hi[c]); }
    }

    brep_minkowski_free_parts(parts, n_parts);
    for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
    if (rc != BREP_OK || !have_acc) {
        if (have_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_open_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                            i64 r_num, i64 r_den, BrepMinkowskiReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat rr; br_init(&rr); br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_open_rat(ctx, out, sh, rr, rep);
    br_clear(&rr);
    return rc;
}

/* ============================================================================
 * 4. Exact Morphological Closing (A (+) B_r) (-) B_r = U \ Open(U \ A, r)
 *    & Outer-Envelope Round + Concave Notch Fillet
 * ============================================================================ */

static u64 mink_close_or_round_fillet_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                          const BrepBigRat *r_round_opt, BrepBigRat r_fillet,
                                          BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || r_fillet.num.sign <= 0) return BREP_ERR_DEGENERATE;
    if (!mink_shell_is_all_planar(sh)) {
        /* Convex curved primitives (sphere/cylinder) are already closed under Closing */
        if (r_round_opt) return brep_minkowski_open_rat(ctx, out, sh, *r_round_opt, rep);
        u64 rc = mink_shell_clone(out, sh);
        return (rc == BREP_OK) ? mink_verify_or_free(ctx, out, rep) : rc;
    }

    /* Check if sh is already strictly convex (0 reflex edges -> Closing is identity!) */
    BrepVec3Nf dummy_o, dummy_n;
    mink_v3_init(&dummy_o, sh->nf.deg); mink_v3_init(&dummy_n, sh->nf.deg);
    bool has_reflex = mink_find_reflex_split_plane(sh, &dummy_o, &dummy_n);
    mink_v3_clear(&dummy_o); mink_v3_clear(&dummy_n);
    if (!has_reflex && sh->n_sheets == 1u) {
        if (r_round_opt) return brep_minkowski_open_rat(ctx, out, sh, *r_round_opt, rep);
        u64 rc = mink_shell_clone(out, sh);
        if (rep) rep->n_convex_parts = 1u;
        return (rc == BREP_OK) ? mink_verify_or_free(ctx, out, rep) : rc;
    }

    BrepBigRat blo[3], bhi[3];
    for (int c = 0; c < 3; c++) { br_init(&blo[c]); br_init(&bhi[c]); }
    if (!mink_shell_bbox_rat(sh, blo, bhi)) {
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return BREP_ERR_UNSUPPORTED;
    }

    BrepShell b_outer;
    memset(&b_outer, 0, sizeof(b_outer));
    u64 rc = brep_make_box_rat(&b_outer, blo[0], blo[1], blo[2], bhi[0], bhi[1], bhi[2]);
    if (rc != BREP_OK) {
        brep_shell_free(&b_outer);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc;
    }

    /* Compute notches N = B_outer \ A */
    BrepShell notch;
    rc = mink_certified_boolean(ctx, &notch, &b_outer, sh, BREP_OP_DIFFERENCE, rep);
    if (rc != BREP_OK) {
        brep_shell_free(&b_outer);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc;
    }

    /* Starting solid: sharp B_outer (Closing) or rounded Open(B_outer, r_round) (Round+Fillet) */
    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    if (r_round_opt && r_round_opt->num.sign > 0) {
        BrepBigRat ix0, iy0, iz0, ix1, iy1, iz1;
        br_init(&ix0); br_init(&iy0); br_init(&iz0);
        br_init(&ix1); br_init(&iy1); br_init(&iz1);
        br_add(&ix0, &blo[0], r_round_opt); br_sub(&ix1, &bhi[0], r_round_opt);
        br_add(&iy0, &blo[1], r_round_opt); br_sub(&iy1, &bhi[1], r_round_opt);
        br_add(&iz0, &blo[2], r_round_opt); br_sub(&iz1, &bhi[2], r_round_opt);
        rc = brep_minkowski_make_rounded_box_rat(&acc, ix0, iy0, iz0, ix1, iy1, iz1, *r_round_opt);
        br_clear(&ix0); br_clear(&iy0); br_clear(&iz0);
        br_clear(&ix1); br_clear(&iy1); br_clear(&iz1);
        brep_shell_free(&b_outer);
        if (rc != BREP_OK) {
            brep_shell_free(&notch);
            for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
            return rc;
        }
    } else {
        acc = b_outer;
    }

    if (notch.n_faces == 0u) {
        brep_shell_free(&notch);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        *out = acc;
        if (rep) rep->n_convex_parts = 1u;
        return mink_verify_or_free(ctx, out, rep);
    }

    u32 notch_sheets = notch.n_sheets;
    BrepShell *nparts = NULL;
    u32 n_nparts = 0u;
    rc = brep_minkowski_decompose_convex(ctx, &notch, &nparts, &n_nparts);
    brep_shell_free(&notch);
    if (rc != BREP_OK) {
        brep_shell_free(&acc);
        brep_minkowski_free_parts(nparts, n_nparts);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc;
    }
    /* Fail closed if any connected notch component was non-convex (required BSP splitting):
     * subtracting independent openings of touching BSP notch pieces would create internal seam fins! */
    if (n_nparts > notch_sheets) {
        brep_shell_free(&acc);
        brep_minkowski_free_parts(nparts, n_nparts);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        if (rep) snprintf(rep->detail, sizeof(rep->detail),
                          "close: non-convex notch split into %u pieces across %u sheets (unsupported)",
                          n_nparts, notch_sheets);
        return BREP_ERR_UNSUPPORTED;
    }
    if (rep) rep->n_convex_parts = n_nparts;

    /* Margin M = 2 * r_fillet + 2 so exterior-touching notch openings keep outer rounds outside B_outer */
    BrepBigRat two, margin;
    br_init(&two); br_init(&margin);
    br_set_i64(&two, 2, 1);
    br_mul(&margin, &two, &r_fillet);
    br_add(&margin, &margin, &two);

    /* Exact Duality on single or disjoint convex axis-box notches: Close(A, r) = B_outer \ union_i Open(N_i^ext, r) */
    bool have_acc = true;
    for (u32 i = 0; i < n_nparts && rc == BREP_OK; i++) {
        BrepBigRat nlo[3], nhi[3];
        for (int c = 0; c < 3; c++) { br_init(&nlo[c]); br_init(&nhi[c]); }
        if (!mink_detect_axis_box_rat(&nparts[i], &nlo[0], &nlo[1], &nlo[2], &nhi[0], &nhi[1], &nhi[2])) {
            rc = BREP_ERR_UNSUPPORTED;
            if (rep) snprintf(rep->detail, sizeof(rep->detail),
                              "close: non-box convex notch component %u is unsupported", i);
        } else {
            mink_extend_notch_box_rat(nlo, nhi, blo, bhi, &margin);
            /* Open(N_i^ext, r_fillet) = (N_i^ext (-) B_r) (+) B_r */
            BrepBigRat ilo[3], ihi[3], sp;
            br_init(&sp);
            bool non_empty = true;
            for (int c = 0; c < 3; c++) {
                br_init(&ilo[c]); br_init(&ihi[c]);
                br_add(&ilo[c], &nlo[c], &r_fillet);
                br_sub(&ihi[c], &nhi[c], &r_fillet);
                br_sub(&sp, &ihi[c], &ilo[c]);
                if (sp.num.sign <= 0) non_empty = false;
            }
            br_clear(&sp);
            if (non_empty) {
                BrepShell open_ni;
                rc = brep_minkowski_make_rounded_box_rat(&open_ni, ilo[0], ilo[1], ilo[2],
                                                         ihi[0], ihi[1], ihi[2], r_fillet);
                if (rc == BREP_OK) {
                    BrepShell next_acc;
                    rc = mink_certified_boolean(ctx, &next_acc, &acc, &open_ni, BREP_OP_DIFFERENCE, rep);
                    brep_shell_free(&acc);
                    brep_shell_free(&open_ni);
                    have_acc = (rc == BREP_OK);
                    if (rc == BREP_OK) acc = next_acc;
                }
            }
            for (int c = 0; c < 3; c++) { br_clear(&ilo[c]); br_clear(&ihi[c]); }
        }
        for (int c = 0; c < 3; c++) { br_clear(&nlo[c]); br_clear(&nhi[c]); }
    }

    br_clear(&two); br_clear(&margin);
    brep_minkowski_free_parts(nparts, n_nparts);
    for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }

    if (rc != BREP_OK || !have_acc) {
        if (have_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_close_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             BrepBigRat r, BrepMinkowskiReport *rep) {
    return mink_close_or_round_fillet_rat(ctx, out, sh, NULL, r, rep);
}

u64 brep_minkowski_close_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             i64 r_num, i64 r_den, BrepMinkowskiReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat rr; br_init(&rr); br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_close_rat(ctx, out, sh, rr, rep);
    br_clear(&rr);
    return rc;
}

u64 brep_minkowski_round_and_fillet_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                        BrepBigRat r_round, BrepBigRat r_fillet,
                                        BrepMinkowskiReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (r_round.num.sign <= 0 || r_fillet.num.sign <= 0) return BREP_ERR_DEGENERATE;
    return mink_close_or_round_fillet_rat(ctx, out, sh, &r_round, r_fillet, rep);
}

/* ============================================================================
 * 5. Exact Thin-Wall Shelling A \ (A (-) B_t) (Closed, Open-Face, & Pierced Port)
 * ============================================================================ */

u64 brep_minkowski_shell_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             BrepBigRat wall_t, BrepMinkShellOpenFace open_face,
                             BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || wall_t.num.sign <= 0) return BREP_ERR_DEGENERATE;

    double orig_vol = brep_shell_exact_volume(sh);
    minkp_live_certify_box_shell_rat(ctx, sh, &wall_t, open_face);
    BrepShell inner;
    u64 rc = mink_erode_core_rat(ctx, &inner, sh, wall_t, open_face, rep);
    if (rc != BREP_OK) return rc;

    rc = mink_certified_boolean(ctx, out, sh, &inner, BREP_OP_DIFFERENCE, rep);
    brep_shell_free(&inner);
    if (rc != BREP_OK) return rc;

    rc = mink_verify_or_free(ctx, out, rep);
    if (rc != BREP_OK) return rc;

    /* Fail closed if cavity did not strictly remove material (e.g. wall_t >= full thickness) */
    double new_vol = brep_shell_exact_volume(out);
    if (!(isfinite(orig_vol) && isfinite(new_vol) && new_vol < orig_vol - 1e-9)) {
        brep_shell_free(out);
        if (rep) {
            rep->status = BREP_ERR_DEGENERATE;
            snprintf(rep->detail, sizeof(rep->detail),
                     "shell failed: wall thickness did not hollow solid (orig=%.6g new=%.6g)",
                     orig_vol, new_vol);
        }
        return BREP_ERR_DEGENERATE;
    }
    return BREP_OK;
}

u64 brep_minkowski_shell_i64(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                             i64 t_num, i64 t_den, BrepMinkShellOpenFace open_face,
                             BrepMinkowskiReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (t_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat rt; br_init(&rt); br_set_i64(&rt, t_num, t_den);
    u64 rc = brep_minkowski_shell_rat(ctx, out, sh, rt, open_face, rep);
    br_clear(&rt);
    return rc;
}

u64 brep_minkowski_shell_pierced_rat(BrepCtx *ctx, BrepShell *out, const BrepShell *sh,
                                     BrepBigRat wall_t,
                                     BrepBigRat port_cx, BrepBigRat port_cy,
                                     BrepBigRat port_r,
                                     BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !sh || wall_t.num.sign <= 0 || port_r.num.sign <= 0) return BREP_ERR_DEGENERATE;

    BrepShell hollow;
    u64 rc = brep_minkowski_shell_rat(ctx, &hollow, sh, wall_t, BREP_MINK_SHELL_CLOSED, rep);
    if (rc != BREP_OK) return rc;

    /* Build vertical cylindrical access port from mid-Z through top wall */
    BrepBigRat blo[3], bhi[3], z_mid, z_top, two, sum_z;
    for (int c = 0; c < 3; c++) { br_init(&blo[c]); br_init(&bhi[c]); }
    br_init(&z_mid); br_init(&z_top); br_init(&two); br_init(&sum_z);
    if (!mink_shell_bbox_rat(sh, blo, bhi)) {
        if (sh->n_gverts == 0u) {
            for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
            br_clear(&z_mid); br_clear(&z_top); br_clear(&two); br_clear(&sum_z);
            brep_shell_free(&hollow);
            return BREP_ERR_DEGENERATE;
        }
        br_set_i64(&blo[2], (i64)floor(sh->gverts[0].dz), 1);
        br_set_i64(&bhi[2], (i64)ceil(sh->gverts[0].dz), 1);
        for (u32 i = 1u; i < sh->n_gverts; i++) {
            BrepBigRat zv; br_init(&zv);
            br_set_i64(&zv, (i64)floor(sh->gverts[i].dz), 1);
            if (br_cmp(&zv, &blo[2]) < 0) br_copy(&blo[2], &zv);
            br_set_i64(&zv, (i64)ceil(sh->gverts[i].dz), 1);
            if (br_cmp(&zv, &bhi[2]) > 0) br_copy(&bhi[2], &zv);
            br_clear(&zv);
        }
    }
    br_set_i64(&two, 2, 1);
    br_add(&sum_z, &blo[2], &bhi[2]);
    br_div(&z_mid, &sum_z, &two);
    br_add(&z_top, &bhi[2], &wall_t);
    br_add(&z_top, &z_top, &wall_t);

    BrepNumField qnf; nf_init_field(&qnf, BREP_NF_Q);
    BrepNfElem ecx, ecy, ez0, ez1, er;
    nfe_init(&ecx, 1u); nfe_init(&ecy, 1u); nfe_init(&ez0, 1u); nfe_init(&ez1, 1u); nfe_init(&er, 1u);
    nfe_set_rat(&ecx, 1u, &port_cx); nfe_set_rat(&ecy, 1u, &port_cy);
    nfe_set_rat(&ez0, 1u, &z_mid);   nfe_set_rat(&ez1, 1u, &z_top);
    nfe_set_rat(&er,  1u, &port_r);

    BrepShell port;
    memset(&port, 0, sizeof(port));
    rc = brep_make_cyl_z_nf_elem(&port, &qnf, &ecx, &ecy, &ez0, &ez1, &er);
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1); nfe_clear(&er);
    nf_clear_field(&qnf);
    for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
    br_clear(&z_mid); br_clear(&z_top); br_clear(&two); br_clear(&sum_z);

    if (rc != BREP_OK) {
        brep_shell_free(&port);
        brep_shell_free(&hollow);
        return rc;
    }

    rc = mink_certified_boolean(ctx, out, &hollow, &port, BREP_OP_DIFFERENCE, rep);
    brep_shell_free(&hollow);
    brep_shell_free(&port);
    if (rc != BREP_OK) return rc;
    return mink_verify_or_free(ctx, out, rep);
}

/* ============================================================================
 * 6. Exact Ball-Mill Polyline Sweep & Swept Cut
 * ============================================================================ */

u64 brep_minkowski_polyline_sweep_rat(BrepCtx *ctx, BrepShell *out,
                                      const BrepBigRat (*pts)[3], u32 n_pts,
                                      BrepBigRat r, BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !pts || n_pts < 2u || r.num.sign <= 0) return BREP_ERR_DEGENERATE;

    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    bool have_acc = false;
    u64 rc = BREP_OK;
    if (rep) rep->n_convex_parts = n_pts - 1u;

    for (u32 k = 0; k + 1u < n_pts && rc == BREP_OK; k++) {
        BrepShell cap;
        rc = brep_minkowski_make_capsule_rat(&cap, pts[k], pts[k + 1u], r);
        if (rc != BREP_OK) break;
        if (!have_acc) {
            acc = cap;
            have_acc = true;
        } else {
            BrepShell next_acc;
            rc = mink_certified_boolean(ctx, &next_acc, &acc, &cap, BREP_OP_UNION, rep);
            brep_shell_free(&acc);
            brep_shell_free(&cap);
            have_acc = (rc == BREP_OK);
            if (rc == BREP_OK) acc = next_acc;
        }
    }
    if (rc != BREP_OK || !have_acc) {
        if (have_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_ball_mill_cut_rat(BrepCtx *ctx, BrepShell *out,
                                     const BrepShell *workpiece,
                                     const BrepBigRat (*pts)[3], u32 n_pts,
                                     BrepBigRat r, BrepMinkowskiReport *rep) {
    if (rep) memset(rep, 0, sizeof(*rep));
    if (out) memset(out, 0, sizeof(*out));
    if (!out || !workpiece || !pts || n_pts < 2u || r.num.sign <= 0) return BREP_ERR_DEGENERATE;

    BrepShell acc;
    u64 rc = mink_shell_clone(&acc, workpiece);
    if (rc != BREP_OK) return rc;
    bool have_acc = true;
    if (rep) rep->n_convex_parts = n_pts - 1u;

    for (u32 k = 0; k + 1u < n_pts && rc == BREP_OK; k++) {
        BrepShell cap;
        rc = brep_minkowski_make_capsule_rat(&cap, pts[k], pts[k + 1u], r);
        if (rc != BREP_OK) break;
        BrepShell next_acc;
        rc = mink_certified_boolean(ctx, &next_acc, &acc, &cap, BREP_OP_DIFFERENCE, rep);
        brep_shell_free(&acc);
        brep_shell_free(&cap);
        have_acc = (rc == BREP_OK);
        if (rc == BREP_OK) acc = next_acc;
    }
    if (rc != BREP_OK || !have_acc) {
        if (have_acc) brep_shell_free(&acc);
        return (rc != BREP_OK) ? rc : BREP_ERR_DEGENERATE;
    }
    *out = acc;
    return mink_verify_or_free(ctx, out, rep);
}

u64 brep_minkowski_ball_mill_cut_i64(BrepCtx *ctx, BrepShell *out,
                                     const BrepShell *workpiece,
                                     const i64 (*pts)[3], u32 n_pts,
                                     i64 r_num, i64 r_den, BrepMinkowskiReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (!pts || n_pts < 2u || r_den <= 0) return BREP_ERR_DEGENERATE;
    BrepBigRat (*rpts)[3] = (BrepBigRat (*)[3])mink_xcalloc(n_pts, sizeof(BrepBigRat[3]));
    for (u32 i = 0; i < n_pts; i++) {
        for (int c = 0; c < 3; c++) { br_init(&rpts[i][c]); br_set_i64(&rpts[i][c], pts[i][c], 1); }
    }
    BrepBigRat rr; br_init(&rr); br_set_i64(&rr, r_num, r_den);
    u64 rc = brep_minkowski_ball_mill_cut_rat(ctx, out, workpiece, (const BrepBigRat (*)[3])rpts, n_pts, rr, rep);
    for (u32 i = 0; i < n_pts; i++)
        for (int c = 0; c < 3; c++) br_clear(&rpts[i][c]);
    free(rpts);
    br_clear(&rr);
    return rc;
}
