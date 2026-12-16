/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track G6a Live Verified `PointInFace` `+-eps*n` Face-Side Witness Checks
 * (`brep_cert_live_rays.inc`, included from `brep_cert_live_bridge.inc`):
 *   - Mechanically instantiates `RaySamplesBridge.lean` inside `brep_cert_check`!
 *   - For EVERY face of `shC`:
 *       1. Verifies a genuine interior rational UV point `(u_int, v_int)` strictly inside
 *          the outer CCW loop and strictly outside all CW hole loops via exact
 *          `uv_point_in_face_rat_ctx` (dispatching to verified x86-64
 *          `leanqbe_brep_point_in_poly_uv_i128` on covered rational polygons!).
 *       2. Evaluates exact surface point `x = S(u_int, v_int)` and exact non-zero outward
 *          normal `n` at `(u_int, v_int)`.
 *       3. Halves an adaptive rational step `eps > 0` across a bounded schedule to find
 *          clean off-boundary probes `p+ = x + eps*n` and `p- = x - eps*n`.
 *       4. Classifies BOTH `p+` and `p-` against `shA`, `shB`, and `shC` (using verified
 *          x86-64 `leanqbe_brep_bsp3d_point_in_tree` whenever `shA`/`shB` is a covered
 *          polyhedral solid, and exact `brep_point_in_solid_winding` otherwise!).
 *       5. Asserts strict outward sign transition on `shC` (`in_C(p-) == 1`, `in_C(p+) == 0`,
 *          `w_in - w_out == 1`) — rejecting flipped normals & phantom internal walls — AND
 *          exact regularized Boolean parity at BOTH `p+` and `p-` via kernel-verified
 *          x86-64 `leanqbe_brep_check_ray_samples_all`!
 *   - Also verifies `+-eps*n` regularized Boolean parity on every active partitioned
 *     sub-face of `shA` and `shB` (catching dropped holes, dropped sheets, and shifted walls!).
 */
#ifndef BREP_CERT_LIVE_RAYS_INC
#define BREP_CERT_LIVE_RAYS_INC

static inline u32 lr_expected_regop_bit(u64 x64_op, u32 in_a, u32 in_b) {
    if (x64_op == 0ULL) return (in_a | in_b) ? 1u : 0u;
    if (x64_op == 1ULL) return (in_a & in_b) ? 1u : 0u;
    return (in_a && !in_b) ? 1u : 0u;
}

/* Verify or synthesize a strictly interior rational UV witness (u_out, v_out) on face f.
 * Returns true iff uv_point_in_face_rat_ctx(ctx, &sh->nf, f, u_out, v_out) == +1! */
static bool lr_find_face_interior_uv(BrepCtx *ctx, const BrepShell *sh, const BrepFace *f,
                                     BrepBigRat *u_out, BrepBigRat *v_out) {
    if (!sh || !f || f->n_loops == 0u || !f->loops || f->loops[0].n_segs < 2u) return false;
    const BrepNumField *nf = &sh->nf;

    /* 1. Try the face's recorded rational interior witness first */
    if (uv_point_in_face_rat_ctx(ctx, nf, f, &f->wit_u, &f->wit_v) > 0) {
        br_copy(u_out, &f->wit_u);
        br_copy(v_out, &f->wit_v);
        return true;
    }

    /* 2. Try exact rational centroid of outer loop vertices (works for all convex faces) */
    const BrepUvLoop *outer = &f->loops[0];
    if (nf->deg == 1u && outer->n_segs >= 3u) {
        bool all_rat = true;
        for (u32 i = 0u; i < outer->n_segs; i++) {
            if (!outer->segs[i].u0.is_nf || !outer->segs[i].v0.is_nf) { all_rat = false; break; }
        }
        if (all_rat) {
            BrepBigRat cu, cv, rn; br_init(&cu); br_init(&cv); br_init(&rn);
            br_set_i64(&cu, 0, 1); br_set_i64(&cv, 0, 1); br_set_i64(&rn, (i64)outer->n_segs, 1);
            for (u32 i = 0u; i < outer->n_segs; i++) {
                br_add(&cu, &cu, &outer->segs[i].u0.val.c[0]);
                br_add(&cv, &cv, &outer->segs[i].v0.val.c[0]);
            }
            br_div(&cu, &cu, &rn); br_div(&cv, &cv, &rn);
            bool ok = (uv_point_in_face_rat_ctx(ctx, nf, f, &cu, &cv) > 0);
            if (ok) { br_copy(u_out, &cu); br_copy(v_out, &cv); }
            br_clear(&cu); br_clear(&cv); br_clear(&rn);
            if (ok) return true;
        }
    }

    /* 3. Try inward-nudged dyadic probes along the left normal of each outer segment */
    BrepBigRat qu, qv; br_init(&qu); br_init(&qv);
    bool found = false;
    for (u32 i = 0u; i < outer->n_segs && !found; i++) {
        const BrepUvSeg *e = &outer->segs[i];
        double u0 = ra_to_double(nf, &e->u0), v0 = ra_to_double(nf, &e->v0);
        double u1 = ra_to_double(nf, &e->u1), v1 = ra_to_double(nf, &e->v1);
        double um = 0.5 * (u0 + u1), vm = 0.5 * (v0 + v1);
        if (e->kind == BREP_UV_SEG_ALG) lb_seg_mid_double(nf, e, &um, &vm);
        double dx = u1 - u0, dy = v1 - v0;
        double len = hypot(dx, dy);
        if (!(len > 1e-15)) continue;
        /* Left-hand inward normal for CCW outer loop is (-dy, +dx) / len */
        double nx = -dy / len, ny = dx / len;
        static const double ds[5] = { 1e-2, 1e-3, 1e-4, 1e-5, 1e-6 };
        for (int k = 0; k < 5 && !found; k++) {
            double cu = um + ds[k] * len * nx;
            double cv = vm + ds[k] * len * ny;
            if (!br_set_dyadic_near(&qu, cu, 0.1 * ds[k] * len + 1e-9)) br_set_double_exact(&qu, cu);
            if (!br_set_dyadic_near(&qv, cv, 0.1 * ds[k] * len + 1e-9)) br_set_double_exact(&qv, cv);
            if (uv_point_in_face_rat_ctx(ctx, nf, f, &qu, &qv) > 0) {
                br_copy(u_out, &qu);
                br_copy(v_out, &qv);
                found = true;
            }
        }
    }
    br_clear(&qu); br_clear(&qv);
    return found;
}

/* Classify a rational/NF probe point against shell shX, using verified NativeBRepBsp3D
 * point_in_tree when tree_opt is valid & point fits 2^18, else exact ray winding! */
static i32 lr_classify_pt_in_shell(BrepCtx *ctx, BrepCertReport *rep,
                                   const BrepShell *shX, const Bsp3DShellTree *tree_opt,
                                   const BrepVec3Nf *pt_in_x, bool require_winding,
                                   i32 *wind_out) {
    if (!require_winding && tree_opt && tree_opt->nodes && shX->nf.deg == 1u &&
        pt_in_x->x.deg == 1u && pt_in_x->y.deg == 1u && pt_in_x->z.deg == 1u) {
        i32 bres = bsp3d_query_point_in_shell_tree(ctx, rep, tree_opt, pt_in_x);
        if (bres >= 0) {
            live_stat_inc(&g_live_face_side_bsp3d_q,
                          rep ? &rep->live_bridge.face_side_bsp3d_queries : NULL);
            if (wind_out) *wind_out = bres;
            return bres;
        }
    }
    return brep_point_in_solid_winding(ctx, shX, pt_in_x, wind_out, NULL);
}

/* Build a clean +-eps*n probe pair from exact surface point x and non-zero outward normal n,
 * classify against shA, shB, shC, and check strict transition (if is_c_face) + exact regop parity! */
static bool lr_verify_one_face_side_pair(BrepCtx *ctx, BrepCertReport *rep,
                                         const BrepShell *shRef, const BrepSurf *sf, i32 orient,
                                         const BrepVec3Nf *x_pt, const BrepIvBox3 *face_bbox,
                                         const BrepShell *shA, const Bsp3DShellTree *treeA,
                                         const BrepShell *shB, const Bsp3DShellTree *treeB,
                                         const BrepShell *shC, const Bsp3DShellTree *treeC,
                                         u64 x64_op, bool is_c_face, u32 cell_tag,
                                         BrepX64RaySample *s_neg_out, BrepX64RaySample *s_pos_out,
                                         char *reason, size_t rsz) {
    u32 dR = shRef->nf.deg, dA = shA->nf.deg, dB = shB->nf.deg, dC = shC->nf.deg;
    BrepVec3Nf nrm; v3_init(&nrm, dR);
    surf_outward_normal_nf(&nrm, &shRef->nf, sf, orient, x_pt);
    if (nfe_is_zero(&nrm.x) && nfe_is_zero(&nrm.y) && nfe_is_zero(&nrm.z)) {
        v3_clear(&nrm);
        snprintf(reason, rsz, "LiveRays: face %u has zero outward normal", cell_tag);
        return false;
    }

    double x_d[3], n_d[3];
    v3_to_double(&shRef->nf, x_pt, x_d);
    v3_to_double(&shRef->nf, &nrm, n_d);
    double nl = sqrt(n_d[0] * n_d[0] + n_d[1] * n_d[1] + n_d[2] * n_d[2]);
    if (!isfinite(nl) || !(nl > 1e-30)) {
        v3_clear(&nrm);
        snprintf(reason, rsz, "LiveRays: face %u non-finite/degenerate normal", cell_tag);
        return false;
    }
    double inv_nl = 1.0 / nl;

    /* Compute adaptive starting step from face bbox scale (shrinking by 1/2 across 20 steps!) */
    double dx = key_to_f64(face_bbox->xmax_k) - key_to_f64(face_bbox->xmin_k);
    double dy = key_to_f64(face_bbox->ymax_k) - key_to_f64(face_bbox->ymin_k);
    double dz = key_to_f64(face_bbox->zmax_k) - key_to_f64(face_bbox->zmin_k);
    double span = fmax(dx, fmax(dy, dz));
    double e_start = 1e-3;
    if (isfinite(span) && span > 0.0) {
        double s_cand = 0.01 * span;
        if (s_cand < e_start) e_start = s_cand;
        if (e_start < 1e-7) e_start = 1e-7;
    }

    bool verified = false;
    bool saw_inverted_c = false;
    bool saw_phantom_c = false;
    bool saw_parity_err = false;
    i32 last_wc_in = 0, last_wc_out = 0;
    u32 last_a = 0u, last_b = 0u, last_c = 0u;

    BrepVec3Nf p_pos_r, p_neg_r, step_r;
    v3_init(&p_pos_r, dR); v3_init(&p_neg_r, dR); v3_init(&step_r, dR);
    BrepVec3Nf pA_pos, pA_neg, pB_pos, pB_neg, pC_pos, pC_neg;
    v3_init(&pA_pos, dA); v3_init(&pA_neg, dA);
    v3_init(&pB_pos, dB); v3_init(&pB_neg, dB);
    v3_init(&pC_pos, dC); v3_init(&pC_neg, dC);

    bool same_AC = nf_fields_equal(&shRef->nf, &shA->nf);
    bool same_BC = nf_fields_equal(&shRef->nf, &shB->nf);
    bool same_CC = nf_fields_equal(&shRef->nf, &shC->nf);

    double e_use = e_start;
    for (int hi = 0; hi < 36; hi++) {
        if (hi > 0) e_use *= (hi >= 16) ? 0.25 : 0.5;
        if (e_use < 1e-26) break;
        bool use_exact_rat_step = (dR == 1u);
        BrepBigRat q_pos[3], q_neg[3];
        for (int c = 0; c < 3; c++) { br_init(&q_pos[c]); br_init(&q_neg[c]); }

        bool have_rat_probes = false;
        if (use_exact_rat_step) {
            /* Pure Q: exact normal step x +- (1 / 2^k) * n stays strictly on exact normal line!
             * Supports arbitrary-precision 2^{-k} down to k <= 90 (~8e-28) for exact micro-gaps
             * such as FreeCAD #26119 (+-1e-14 Draft Array)! */
            int k_pow = (int)ceil(-log2(e_use * inv_nl));
            if (k_pow < 0) k_pow = 0;
            if (k_pow <= 90) {
                BrepBigRat er; br_init(&er);
                if (k_pow <= 60) {
                    br_set_i64(&er, 1LL, 1LL << k_pow);
                } else {
                    BrepBigRat er2; br_init(&er2);
                    br_set_i64(&er, 1LL, 1LL << 45);
                    br_set_i64(&er2, 1LL, 1LL << (k_pow - 45));
                    br_mul(&er, &er, &er2);
                    br_clear(&er2);
                }
                BrepNfElem en; nfe_init(&en, 1u); nfe_set_rat(&en, 1u, &er);
                v3_scale(&step_r, &shRef->nf, &nrm, &en);
                v3_add(&p_pos_r, &shRef->nf, x_pt, &step_r);
                v3_sub(&p_neg_r, &shRef->nf, x_pt, &step_r);
                br_copy(&q_pos[0], &p_pos_r.x.c[0]); br_copy(&q_pos[1], &p_pos_r.y.c[0]);
                br_copy(&q_pos[2], &p_pos_r.z.c[0]);
                br_copy(&q_neg[0], &p_neg_r.x.c[0]); br_copy(&q_neg[1], &p_neg_r.y.c[0]);
                br_copy(&q_neg[2], &p_neg_r.z.c[0]);
                br_clear(&er); nfe_clear(&en);
                have_rat_probes = true;
            }
        }
        if (!have_rat_probes) {
            double po_d[3] = {
                x_d[0] + e_use * n_d[0] * inv_nl,
                x_d[1] + e_use * n_d[1] * inv_nl,
                x_d[2] + e_use * n_d[2] * inv_nl
            };
            double pi_d[3] = {
                x_d[0] - e_use * n_d[0] * inv_nl,
                x_d[1] - e_use * n_d[1] * inv_nl,
                x_d[2] - e_use * n_d[2] * inv_nl
            };
            have_rat_probes = v3_set_dyadic_near_rat(q_pos, po_d, 0.05 * e_use) &&
                              v3_set_dyadic_near_rat(q_neg, pi_d, 0.05 * e_use);
            if (!have_rat_probes) {
                BrepBigRat er; br_init(&er);
                br_set_double_exact(&er, e_use * inv_nl);
                BrepNfElem en; nfe_init(&en, dR); nfe_set_rat(&en, dR, &er);
                v3_scale(&step_r, &shRef->nf, &nrm, &en);
                v3_add(&p_pos_r, &shRef->nf, x_pt, &step_r);
                v3_sub(&p_neg_r, &shRef->nf, x_pt, &step_r);
                br_clear(&er); nfe_clear(&en);
            }
        }

        const BrepVec3Nf *qpA = NULL, *qnA = NULL;
        const BrepVec3Nf *qpB = NULL, *qnB = NULL;
        const BrepVec3Nf *qpC = NULL, *qnC = NULL;
        if (have_rat_probes) {
            v3_from_rat3(&pA_pos, dA, q_pos); v3_from_rat3(&pA_neg, dA, q_neg);
            v3_from_rat3(&pB_pos, dB, q_pos); v3_from_rat3(&pB_neg, dB, q_neg);
            v3_from_rat3(&pC_pos, dC, q_pos); v3_from_rat3(&pC_neg, dC, q_neg);
            qpA = &pA_pos; qnA = &pA_neg;
            qpB = &pB_pos; qnB = &pB_neg;
            qpC = &pC_pos; qnC = &pC_neg;
        } else {
            if (same_AC) { qpA = &p_pos_r; qnA = &p_neg_r; }
            if (same_BC) { qpB = &p_pos_r; qnB = &p_neg_r; }
            if (same_CC) { qpC = &p_pos_r; qnC = &p_neg_r; }
        }
        for (int c = 0; c < 3; c++) { br_clear(&q_pos[c]); br_clear(&q_neg[c]); }
        if (!qpA || !qpB || !qpC) continue;

        /* Classify against shC (always verify winding directly on shC faces!) */
        i32 wc_pos = 0, wc_neg = 0;
        i32 rc_pos = lr_classify_pt_in_shell(ctx, rep, shC, is_c_face ? NULL : treeC,
                                             qpC, is_c_face, &wc_pos);
        i32 rc_neg = lr_classify_pt_in_shell(ctx, rep, shC, is_c_face ? NULL : treeC,
                                             qnC, is_c_face, &wc_neg);
        if (rc_pos < 0 || rc_neg < 0) continue;

        last_wc_in = wc_neg; last_wc_out = wc_pos;
        if (is_c_face) {
            if ((wc_neg - wc_pos) == -1) {
                saw_inverted_c = true;
                continue; /* [P1-2] Might have overshot a thin wall + thin gap -> shrink eps and retry! */
            }
            if (!(wc_neg - wc_pos == 1 && rc_neg == 1 && rc_pos == 0 && wc_neg >= 0 && wc_pos >= 0)) {
                saw_phantom_c = true;
                continue; /* Might have overshot a thin sliver wall -> halve eps and retry! */
            }
            saw_inverted_c = false;
            saw_phantom_c = false;
        }

        /* Classify against shA and shB (leveraging verified NativeBRepBsp3D whenever available!) */
        i32 wa_pos = 0, wa_neg = 0, wb_pos = 0, wb_neg = 0;
        i32 ra_pos = lr_classify_pt_in_shell(ctx, rep, shA, treeA, qpA, false, &wa_pos);
        i32 ra_neg = lr_classify_pt_in_shell(ctx, rep, shA, treeA, qnA, false, &wa_neg);
        i32 rb_pos = lr_classify_pt_in_shell(ctx, rep, shB, treeB, qpB, false, &wb_pos);
        i32 rb_neg = lr_classify_pt_in_shell(ctx, rep, shB, treeB, qnB, false, &wb_neg);
        if (ra_pos < 0 || ra_neg < 0 || rb_pos < 0 || rb_neg < 0) continue;

        u32 a_p = (ra_pos > 0) ? 1u : 0u, b_p = (rb_pos > 0) ? 1u : 0u, c_p = (rc_pos > 0) ? 1u : 0u;
        u32 a_n = (ra_neg > 0) ? 1u : 0u, b_n = (rb_neg > 0) ? 1u : 0u, c_n = (rc_neg > 0) ? 1u : 0u;

        bool par_pos = (c_p == lr_expected_regop_bit(x64_op, a_p, b_p));
        bool par_neg = (c_n == lr_expected_regop_bit(x64_op, a_n, b_n));
        if (par_pos && par_neg && wa_pos >= 0 && wa_neg >= 0 && wb_pos >= 0 && wb_neg >= 0) {
            *s_neg_out = (BrepX64RaySample){ a_n, b_n, c_n, 1u, 0u, 0u, 0u, cell_tag };
            *s_pos_out = (BrepX64RaySample){ a_p, b_p, c_p, 1u, 0u, 0u, 0u, cell_tag };
            verified = true;
            break;
        }
        saw_parity_err = true;
        last_a = par_neg ? a_p : a_n;
        last_b = par_neg ? b_p : b_n;
        last_c = par_neg ? c_p : c_n;
    }

    v3_clear(&nrm); v3_clear(&p_pos_r); v3_clear(&p_neg_r); v3_clear(&step_r);
    v3_clear(&pA_pos); v3_clear(&pA_neg);
    v3_clear(&pB_pos); v3_clear(&pB_neg);
    v3_clear(&pC_pos); v3_clear(&pC_neg);

    if (!verified) {
        if (saw_inverted_c) {
            snprintf(reason, rsz,
                     "LiveRays: shC face %u has inverted normal (w_in=%d, w_out=%d)",
                     cell_tag, last_wc_in, last_wc_out);
        } else if (saw_phantom_c) {
            snprintf(reason, rsz,
                     "LiveRays: shC face %u failed strict sign transition / phantom wall (w_in=%d, w_out=%d)",
                     cell_tag, last_wc_in, last_wc_out);
        } else if (saw_parity_err) {
            snprintf(reason, rsz,
                     "LiveRays: face %u +-eps*n Boolean parity mismatch (inA=%u inB=%u inC=%u op=%llu)",
                     cell_tag, last_a, last_b, last_c, (unsigned long long)x64_op);
        } else {
            snprintf(reason, rsz,
                     "LiveRays: face %u could not isolate off-boundary +-eps*n witness pair", cell_tag);
        }
        return false;
    }
    return true;
}

/* Top-level G6a face-side +-eps*n interior witness certifier invoked live inside brep_cert_check! */
static bool brep_cert_verify_face_side_witnesses(BrepCtx *ctx, BrepCertReport *rep,
                                                 const BrepBoolWitness *wit,
                                                 const BrepShell *shC,
                                                 const BrepShell *shA, const BrepShell *shB,
                                                 u64 x64_op, char *reason, size_t rsz) {
    if (!shA || !shB || !shC || x64_op > 2ULL) {
        snprintf(reason, rsz, "LiveRays: NULL shell or invalid op %llu", (unsigned long long)x64_op);
        return false;
    }

    /* Build optional certified NativeBRepBsp3D trees for fast exact polyhedral point_in_tree probes! */
    Bsp3DShellTree tA, tB, tC;
    memset(&tA, 0, sizeof(tA)); memset(&tB, 0, sizeof(tB)); memset(&tC, 0, sizeof(tC));
    bool has_tA = (shA->n_faces > 0u && shA->n_faces <= 64u) && bsp3d_build_shell_tree(ctx, rep, shA, &tA);
    bool has_tB = (shB->n_faces > 0u && shB->n_faces <= 64u) && bsp3d_build_shell_tree(ctx, rep, shB, &tB);
    bool has_tC = (shC->n_faces > 0u && shC->n_faces <= 64u) && bsp3d_build_shell_tree(ctx, rep, shC, &tC);

    const Bsp3DShellTree *pTA = has_tA ? &tA : NULL;
    const Bsp3DShellTree *pTB = has_tB ? &tB : NULL;
    const Bsp3DShellTree *pTC = has_tC ? &tC : NULL;

    /* Allocate batch sample buffer for verified x86-64 leanqbe_brep_check_ray_samples_all */
    u32 cap_s = (shC->n_faces + (wit ? wit->n_subfaces : 0u) + shA->n_faces + shB->n_faces + 8u) * 2u;
    BrepX64RaySample *samples = (BrepX64RaySample *)xcalloc(cap_s ? cap_s : 2u, sizeof(BrepX64RaySample));
    u32 n_samples = 0u;
    bool all_ok = true;

    /* Always include certified exterior infinity sample (0, 0, 0) */
    samples[n_samples++] = (BrepX64RaySample){ 0u, 0u, 0u, 1u, 0u, 0u, 0u, 0u };

    /* 1. Verify EVERY face of shC (exact PointInFace interior UV + strict +-eps*n sign transition + parity!) */
    for (u32 fi = 0u; fi < shC->n_faces && all_ok; fi++) {
        live_stat_inc(&g_live_face_side_wit_checks,
                      rep ? &rep->live_bridge.face_side_witness_checks : NULL);
        const BrepFace *f = &shC->faces[fi];
        if (f->surf_id >= shC->n_surfs) {
            snprintf(reason, rsz, "LiveRays: shC face %u bad surf_id %u", fi, f->surf_id);
            all_ok = false; break;
        }
        BrepBigRat u_int, v_int; br_init(&u_int); br_init(&v_int);
        if (!lr_find_face_interior_uv(ctx, shC, f, &u_int, &v_int)) {
            br_clear(&u_int); br_clear(&v_int);
            snprintf(reason, rsz, "LiveRays: shC face %u has no valid interior UV witness", fi);
            all_ok = false; break;
        }
        BrepVec3Nf x_pt; v3_init(&x_pt, shC->nf.deg);
        surf_eval_rat(&x_pt, &shC->nf, &shC->surfs[f->surf_id], &u_int, &v_int);
        br_clear(&u_int); br_clear(&v_int);

        BrepX64RaySample s_neg = { 0 }, s_pos = { 0 };
        if (!lr_verify_one_face_side_pair(ctx, rep, shC, &shC->surfs[f->surf_id], f->orient,
                                          &x_pt, &f->bbox, shA, pTA, shB, pTB, shC, pTC,
                                          x64_op, true, fi, &s_neg, &s_pos, reason, rsz)) {
            all_ok = false;
        } else {
            if (n_samples + 2u > cap_s) {
                cap_s = (cap_s + 8u) * 2u;
                samples = (BrepX64RaySample *)xrealloc(samples, (size_t)cap_s * sizeof(BrepX64RaySample));
            }
            samples[n_samples++] = s_neg;
            samples[n_samples++] = s_pos;
            live_stat_inc(&g_live_face_side_ray_samples,
                          rep ? &rep->live_bridge.face_side_ray_samples : NULL);
            live_stat_inc(&g_live_face_side_ray_samples,
                          rep ? &rep->live_bridge.face_side_ray_samples : NULL);
        }
        v3_clear(&x_pt);
    }

    /* 2. Verify active partitioned sub-faces of shA and shB (catches dropped holes / missing sheets!) */
    if (all_ok && wit && wit->kind == WIT_FULL_DUAL_PARTITION && wit->n_subfaces > 0u) {
        for (u32 si = 0u; si < wit->n_subfaces && all_ok; si++) {
            const BrepSubFaceWit *sw = &wit->subfaces[si];
            if (sw->origin_shell > 1u) {
                snprintf(reason, rsz, "LiveRays: subface %u invalid origin_shell %u", si, sw->origin_shell);
                all_ok = false; break;
            }
            const BrepShell *shO = (sw->origin_shell == 0u) ? shA : shB;
            if (sw->origin_face >= shO->n_faces) {
                snprintf(reason, rsz, "LiveRays: subface %u out-of-bounds origin_face %u (>= %u)",
                         si, sw->origin_face, shO->n_faces);
                all_ok = false; break;
            }
            const BrepFace *orig_f = &shO->faces[sw->origin_face];
            if (orig_f->surf_id >= shO->n_surfs) {
                snprintf(reason, rsz, "LiveRays: subface %u out-of-bounds surf_id %u (>= %u)",
                         si, orig_f->surf_id, shO->n_surfs);
                all_ok = false; break;
            }
            /* [P1-4] Verify sw->wit_u / sw->wit_v lies strictly inside orig_f (fail closed on forged UV!) */
            if (uv_point_in_face_rat_ctx(ctx, &shO->nf, orig_f, &sw->wit_u, &sw->wit_v) <= 0) {
                snprintf(reason, rsz, "LiveRays: subface %u wit_u/wit_v outside origin face %u",
                         si, sw->origin_face);
                all_ok = false; break;
            }
            /* Skip kept sub-faces already directly checked via shC when unmerged, check all discarded
             * AND check merged constituents so zero boundary sheets are uncovered! */
            live_stat_inc(&g_live_face_side_wit_checks,
                          rep ? &rep->live_bridge.face_side_witness_checks : NULL);
            BrepVec3Nf x_pt; v3_init(&x_pt, shO->nf.deg);
            surf_eval_rat(&x_pt, &shO->nf, &shO->surfs[orig_f->surf_id], &sw->wit_u, &sw->wit_v);
            BrepX64RaySample s_neg = { 0 }, s_pos = { 0 };
            if (!lr_verify_one_face_side_pair(ctx, rep, shO, &shO->surfs[orig_f->surf_id],
                                              orig_f->orient, &x_pt, &orig_f->bbox,
                                              shA, pTA, shB, pTB, shC, pTC,
                                              x64_op, false, 100000u + si,
                                              &s_neg, &s_pos, reason, rsz)) {
                all_ok = false;
            } else {
                if (n_samples + 2u > cap_s) {
                    cap_s = (cap_s + 8u) * 2u;
                    samples = (BrepX64RaySample *)xrealloc(samples, (size_t)cap_s * sizeof(BrepX64RaySample));
                }
                samples[n_samples++] = s_neg;
                samples[n_samples++] = s_pos;
                live_stat_inc(&g_live_face_side_ray_samples,
                              rep ? &rep->live_bridge.face_side_ray_samples : NULL);
                live_stat_inc(&g_live_face_side_ray_samples,
                              rep ? &rep->live_bridge.face_side_ray_samples : NULL);
            }
            v3_clear(&x_pt);
        }
    } else if (all_ok && wit && wit->kind == WIT_DISJOINT_BVH_CERT) {
        /* Disjoint Boolean: verify +-eps*n parity on active faces of shA & shB (all faces for <= 64,
         * or every sheet representative face for giant multi-sheet arrays so O(S) stays fast!) */
        const BrepShell *ab[2] = { shA, shB };
        for (u32 side = 0u; side < 2u && all_ok; side++) {
            const BrepShell *shO = ab[side];
            bool all_faces = (shO->n_faces <= 64u);
            u32 limit = all_faces ? shO->n_faces : shO->n_sheets;
            for (u32 k = 0u; k < limit && all_ok; k++) {
                u32 fi = all_faces ? k : shO->sheets[k].rep_face_id;
                if (fi >= shO->n_faces) {
                    snprintf(reason, rsz, "LiveRays: input shell %u sheet %u out-of-bounds face %u",
                             side, k, fi);
                    all_ok = false; break;
                }
                const BrepFace *f = &shO->faces[fi];
                if (f->surf_id >= shO->n_surfs) {
                    snprintf(reason, rsz, "LiveRays: input shell %u face %u out-of-bounds surf_id %u",
                             side, fi, f->surf_id);
                    all_ok = false; break;
                }
                live_stat_inc(&g_live_face_side_wit_checks,
                              rep ? &rep->live_bridge.face_side_witness_checks : NULL);
                BrepBigRat u_int, v_int; br_init(&u_int); br_init(&v_int);
                if (!lr_find_face_interior_uv(ctx, shO, f, &u_int, &v_int)) {
                    br_clear(&u_int); br_clear(&v_int);
                    snprintf(reason, rsz, "LiveRays: input shell %u face %u missing interior UV witness",
                             side, fi);
                    all_ok = false; break;
                }
                BrepVec3Nf x_pt; v3_init(&x_pt, shO->nf.deg);
                surf_eval_rat(&x_pt, &shO->nf, &shO->surfs[f->surf_id], &u_int, &v_int);
                br_clear(&u_int); br_clear(&v_int);
                BrepX64RaySample s_neg = { 0 }, s_pos = { 0 };
                if (!lr_verify_one_face_side_pair(ctx, rep, shO, &shO->surfs[f->surf_id],
                                                  f->orient, &x_pt, &f->bbox,
                                                  shA, pTA, shB, pTB, shC, pTC,
                                                  x64_op, false, 200000u + side * 10000u + fi,
                                                  &s_neg, &s_pos, reason, rsz)) {
                    all_ok = false;
                } else {
                    if (n_samples + 2u > cap_s) {
                        cap_s = (cap_s + 8u) * 2u;
                        samples = (BrepX64RaySample *)xrealloc(samples, (size_t)cap_s * sizeof(BrepX64RaySample));
                    }
                    samples[n_samples++] = s_neg;
                    samples[n_samples++] = s_pos;
                    live_stat_inc(&g_live_face_side_ray_samples,
                                  rep ? &rep->live_bridge.face_side_ray_samples : NULL);
                    live_stat_inc(&g_live_face_side_ray_samples,
                                  rep ? &rep->live_bridge.face_side_ray_samples : NULL);
                }
                v3_clear(&x_pt);
            }
        }
    }

    /* 3. Certify the ENTIRE batch of face-side +-eps*n ray samples LIVE via verified x86-64! */
#ifdef BREP_LINK_VERIFIED_X64
    if (all_ok && n_samples > 0u) {
        u64 xrc = leanqbe_brep_check_ray_samples_all(x64_op, samples, (u64)n_samples);
        x64_stats_record_rep(ctx, rep, BREP_X64_FN_CHECK_RAY_SAMPLES_ALL, BREP_X64_MOD_CERT_V2);
        if (xrc != BREP_OK) {
            snprintf(reason, rsz,
                     "LiveRays (verified x86-64): ray_samples_all rejected batch of %u face-side samples",
                     n_samples);
            all_ok = false;
        }
    }
#endif

    free(samples);
    bsp3d_shell_tree_clear(&tA);
    bsp3d_shell_tree_clear(&tB);
    bsp3d_shell_tree_clear(&tC);
    return all_ok;
}

#endif /* BREP_CERT_LIVE_RAYS_INC */
