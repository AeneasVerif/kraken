/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Extension 2 Strict Verified-Only C11 Bridge (`pybrep_bridge_strict_ext2.inc`):
 * Exposes live kernel-verified Analytic-to-NURBS & NURBS-to-NURBS Boolean,
 * pruning, Krawczyk ray certification, rational B-spline evaluation/knot-insertion,
 * & watertight revolved NURBS STEP export entrypoints for `libpybrep_strict.so`!
 *
 * Drives EXCLUSIVELY verified x86-64 exports (ZERO OCCT, ZERO unverified C11):
 *   - `leanqbe_brep_nurbs_{eval_rat_curve,knot_insert_curve,subdivide_patch_uv,
 *       revolve_curve_patch,analytic_hull_prune,patch_pair_prune_and_cone,
 *       ray_patch_krawczyk_cert}`
 *   - `leanqbe_brep_ffp_{extrude_bezier2d,pipe_sweep_frames,eval_bezier_surf_box}`
 *   - `leanqbe_brep_vkcb_{select_bool_faces,verify_curved_stitch}`
 *   - `leanqbe_brep_vkce_{arrange_uv_2d,uv_point_winding}`
 *   - `leanqbe_brep_step_{emit_header,emit_header_ap242,emit_footer,verify_bytes}`
 */
#ifndef PYBREP_BRIDGE_STRICT_EXT2_INC
#define PYBREP_BRIDGE_STRICT_EXT2_INC

/* 1. Verified 4-quadrant rational NURBS revolution + convex-hull AABB certifier. */
PYBS_API int32_t pybs_ext2_nurbs_revolve_patch(const BrepVkabSurf *axis_frame,
                                               const BrepNurbsCtrlPt *prof,
                                               uint64_t deg_v,
                                               BrepNurbsPatch out_quads[4],
                                               BrepFfpBox3 out_aabbs[4]) {
    if (!axis_frame || !prof || !out_quads || deg_v < 1ULL || deg_v > 3ULL) return 0;
    s_bump(PYBS_FAM_NURBS_SSI);
    if (leanqbe_brep_nurbs_revolve_curve_patch(axis_frame, prof, deg_v, out_quads) != BREP_NURBS_OK)
        return 0;

    if (out_aabbs) {
        for (int q = 0; q < 4; q++) {
            if (out_quads[q].deg_u < 1ULL || out_quads[q].deg_u > 3ULL
                || out_quads[q].deg_v < 1ULL || out_quads[q].deg_v > 3ULL)
                return 0;
            BrepFfpPatch fp;
            memset(&fp, 0, sizeof(fp));
            fp.deg_u = out_quads[q].deg_u;
            fp.deg_v = out_quads[q].deg_v;
            fp.patch_id = (uint64_t)q;
            fp.n_knots_u = fp.deg_u * 2ULL + 2ULL;
            fp.n_knots_v = fp.deg_v * 2ULL + 2ULL;
            for (uint64_t k = fp.deg_u + 1ULL; k < fp.n_knots_u; k++) fp.knots_u[k] = 1ULL;
            for (uint64_t k = fp.deg_v + 1ULL; k < fp.n_knots_v; k++) fp.knots_v[k] = 1ULL;
            for (uint64_t i = 0; i <= fp.deg_u; i++) {
                for (uint64_t j = 0; j <= fp.deg_v; j++) {
                    uint64_t idx = i * 4ULL + j;
                    fp.ctrl[idx].wx = out_quads[q].ctrl[idx].wx;
                    fp.ctrl[idx].wy = out_quads[q].ctrl[idx].wy;
                    fp.ctrl[idx].wz = out_quads[q].ctrl[idx].wz;
                    fp.ctrl[idx].w  = out_quads[q].ctrl[idx].w;
                }
            }
            BrepFfpEvalIn ein = { 1ULL, 2ULL, 1ULL, 2ULL, 0ULL, 0ULL };
            BrepFfpEvalOut eout;
            memset(&eout, 0, sizeof(eout));
            s_bump(PYBS_FAM_FREEFORM_PROD);
            if (leanqbe_brep_ffp_eval_bezier_surf_box(&fp, &ein, &eout) != BREP_FFP_OK)
                return 0;
            out_aabbs[q] = eout.computed_aabb;
        }
    }
    return 1;
}

/* 2. Verified Analytic cap NURBS hull prune with optional 1-level midpoint UV subdivision. */
PYBS_API int32_t pybs_ext2_nurbs_analytic_hull_prune(const BrepVkabSurf *surf,
                                                     const BrepNurbsPatch *patch,
                                                     uint64_t subdivide_if_may,
                                                     int64_t *out_class,
                                                     int64_t out_sub_classes[2]) {
    if (!surf || !patch || !out_class) return 0;
    *out_class = BREP_NURBS_MAY_INTERSECT;
    if (out_sub_classes) {
        out_sub_classes[0] = BREP_NURBS_MAY_INTERSECT;
        out_sub_classes[1] = BREP_NURBS_MAY_INTERSECT;
    }
    s_bump(PYBS_FAM_NURBS_SSI);
    if (leanqbe_brep_nurbs_analytic_hull_prune(surf, patch, out_class) != BREP_NURBS_OK)
        return 0;

    if (subdivide_if_may != 0ULL && *out_class == BREP_NURBS_MAY_INTERSECT && out_sub_classes) {
        BrepNurbsPatch lo, hi;
        BrepNurbsBox3 boxes[2];
        memset(&lo, 0, sizeof(lo));
        memset(&hi, 0, sizeof(hi));
        memset(boxes, 0, sizeof(boxes));
        s_bump(PYBS_FAM_NURBS_SSI);
        if (leanqbe_brep_nurbs_subdivide_patch_uv(patch, 0ULL, &lo, &hi, boxes) != BREP_NURBS_OK)
            return 0;
        /* Downscale by 2^deg_u if exact so sub-patches remain inside analytic_hull_prune bounds! */
        int64_t div_s = (int64_t)(1ULL << patch->deg_u);
        BrepNurbsPatch subs[2] = { lo, hi };
        for (int k = 0; k < 2; k++) {
            int ok_div = 1;
            for (uint64_t i = 0; i <= subs[k].deg_u && ok_div; i++) {
                for (uint64_t j = 0; j <= subs[k].deg_v && ok_div; j++) {
                    BrepNurbsCtrlPt *c = &subs[k].ctrl[i * 4ULL + j];
                    if ((c->wx % div_s) == 0 && (c->wy % div_s) == 0
                        && (c->wz % div_s) == 0 && (c->w % div_s) == 0 && (c->w / div_s) >= 1) {
                        c->wx /= div_s; c->wy /= div_s; c->wz /= div_s; c->w /= div_s;
                    } else if (c->w > 64 || s_uabs64(c->wx) > 4096ULL
                               || s_uabs64(c->wy) > 4096ULL || s_uabs64(c->wz) > 4096ULL) {
                        ok_div = 0;
                    }
                }
            }
            if (ok_div) {
                s_bump(PYBS_FAM_NURBS_SSI);
                if (leanqbe_brep_nurbs_analytic_hull_prune(surf, &subs[k], &out_sub_classes[k]) != BREP_NURBS_OK)
                    return 0;
            }
        }
    }
    return 1;
}

/* 3. Verified NURBS cap NURBS separation & normal-cone transversality gate. */
PYBS_API int32_t pybs_ext2_nurbs_pair_prune_and_cone(const BrepNurbsPatch *p1,
                                                     const BrepNurbsPatch *p2,
                                                     BrepNurbsPairOut *out_pair) {
    if (!p1 || !p2 || !out_pair) return 0;
    memset(out_pair, 0, sizeof(*out_pair));
    s_bump(PYBS_FAM_NURBS_SSI);
    return (leanqbe_brep_nurbs_patch_pair_prune_and_cone(p1, p2, out_pair) == BREP_NURBS_OK) ? 1 : 0;
}

/* 4. Verified 3D Ray-NURBS AABB exclusion & Krawczyk uniqueness certifier. */
PYBS_API int32_t pybs_ext2_nurbs_ray_krawczyk_cert(const BrepNurbsRay *ray,
                                                   const BrepNurbsPatch *patch,
                                                   const BrepNurbsRayBox *box,
                                                   const BrepNurbsKrawczykHint *hint,
                                                   BrepNurbsRayOut *out_ray) {
    if (!ray || !patch || !box || !hint || !out_ray) return 0;
    memset(out_ray, 0, sizeof(*out_ray));
    s_bump(PYBS_FAM_NURBS_SSI);
    return (leanqbe_brep_nurbs_ray_patch_krawczyk_cert(ray, patch, box, hint, out_ray) == BREP_NURBS_OK)
               ? 1 : 0;
}

/* 5. Verified rational B-spline evaluation + exact Bohm knot-insertion invariance certifier. */
PYBS_API int32_t pybs_ext2_nurbs_curve_eval_and_knot_insert(const BrepNurbsCurve *in_c,
                                                            int64_t ins_num, int64_t ins_den,
                                                            int64_t eval_num, int64_t eval_den,
                                                            BrepNurbsCurve *out_ins,
                                                            BrepNurbsEvalOut *out_eval) {
    if (!in_c || !out_ins || !out_eval) return 0;
    BrepNurbsEvalOut e_orig;
    memset(&e_orig, 0, sizeof(e_orig));
    memset(out_ins, 0, sizeof(*out_ins));
    memset(out_eval, 0, sizeof(*out_eval));

    s_bump(PYBS_FAM_NURBS_SSI);
    if (leanqbe_brep_nurbs_knot_insert_curve(in_c, ins_num, ins_den, out_ins) != BREP_NURBS_OK)
        return 0;
    s_bump(PYBS_FAM_NURBS_SSI);
    if (leanqbe_brep_nurbs_eval_rat_curve(in_c, eval_num, eval_den, &e_orig) != BREP_NURBS_OK)
        return 0;
    s_bump(PYBS_FAM_NURBS_SSI);
    if (leanqbe_brep_nurbs_eval_rat_curve(out_ins, eval_num, eval_den, out_eval) != BREP_NURBS_OK)
        return 0;
    if (e_orig.w <= 0LL || out_eval->w <= 0LL) return 0;
    if ((__int128)e_orig.x * out_eval->w != (__int128)out_eval->x * e_orig.w
        || (__int128)e_orig.y * out_eval->w != (__int128)out_eval->y * e_orig.w
        || (__int128)e_orig.z * out_eval->w != (__int128)out_eval->z * e_orig.w)
        return 0;
    return 1;
}

/* 6. Verified Mixed Analytic-NURBS UV cell arrangement + Requicha Boolean face selection. */
PYBS_API int32_t pybs_ext2_mixed_nurbs_bool_select(uint64_t bool_op,
                                                   const BrepVkcbCellClass *cells_a, uint64_t n_a,
                                                   const BrepVkcbCellClass *cells_b, uint64_t n_b,
                                                   uint64_t *out_flags_a, uint64_t *out_flags_b) {
    if (bool_op > BREP_VKCB_OP_DIFF) return 0;
    if ((n_a > 0ULL && (!cells_a || !out_flags_a)) || (n_b > 0ULL && (!cells_b || !out_flags_b)))
        return 0;
    BrepVkcbSideBuf sa = { cells_a, n_a, out_flags_a, 0ULL };
    BrepVkcbSideBuf sb = { cells_b, n_b, out_flags_b, 0ULL };
    s_bump(PYBS_FAM_VKERNEL_CURVED_BOOL);
    return (leanqbe_brep_vkcb_select_bool_faces(bool_op, &sa, &sb) == BREP_VKCB_OK) ? 1 : 0;
}

/* 7. Build & export a watertight 4-quadrant revolved rational NURBS solid (e.g. cup/vase/flange)
 *    using live `leanqbe_brep_nurbs_revolve_curve_patch` + planar end-caps, gated fail-closed by
 *    `leanqbe_brep_step_verify_bytes --strict`! */
PYBS_API int32_t pybs_ext2_export_revolved_nurbs_step(const BrepVkabSurf *axis_frame,
                                                      const BrepNurbsCtrlPt *prof,
                                                      uint64_t deg_v, double scale_mm,
                                                      int32_t is_ap242,
                                                      uint8_t *out_buf, size_t out_cap,
                                                      size_t *out_len, PybsStepOut *rep) {
    if (out_len) *out_len = 0u;
    if (!axis_frame || !prof || !out_buf || !out_len || !rep
        || !isfinite(scale_mm) || !(scale_mm > 0.0)
        || deg_v < 1ULL || deg_v > 3ULL
        || prof[0].wx <= 0LL || prof[deg_v].wx <= 0LL)
        return 0;
    memset(rep, 0, sizeof(*rep));
    rep->x64_err_code = 999ULL;
    rep->is_ap242 = is_ap242 ? 1u : 0u;

    BrepNurbsPatch quads[4];
    memset(quads, 0, sizeof(quads));
    s_bump(PYBS_FAM_NURBS_SSI);
    if (leanqbe_brep_nurbs_revolve_curve_patch(axis_frame, prof, deg_v, quads) != BREP_NURBS_OK) {
        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "revolve_curve_patch failed");
        return 0;
    }

    PybsStrBuf sb;
    s_sb_init(&sb, 32768u);
    uint8_t hdr[2048];
    s_bump(PYBS_FAM_STEP_EXPORT);
    uint64_t hlen = is_ap242
        ? leanqbe_brep_step_emit_header_ap242(hdr, sizeof(hdr), 0ULL)
        : leanqbe_brep_step_emit_header(hdr, sizeof(hdr), 0ULL);
    if (hlen == BREP_STEP_OVF || hlen > sizeof(hdr)) {
        s_sb_free(&sb);
        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "STEP header emit failed");
        return 0;
    }
    s_sb_append_bytes(&sb, hdr, (size_t)hlen);

    uint32_t nid = 20u;
    /* 8 corner vertices: 4 on bottom ring (j=0) + 4 on top ring (j=deg_v) */
    uint32_t v_bot[4] = {0}, v_top[4] = {0};
    double p_bot[4][3], p_top[4][3];
    for (int q = 0; q < 4; q++) {
        const BrepNurbsCtrlPt *cb = &quads[q].ctrl[0 * 4 + 0];
        const BrepNurbsCtrlPt *ct = &quads[q].ctrl[0 * 4 + deg_v];
        if (cb->w <= 0 || ct->w <= 0) { s_sb_free(&sb); return 0; }
        p_bot[q][0] = ((double)cb->wx / (double)cb->w) * scale_mm;
        p_bot[q][1] = ((double)cb->wy / (double)cb->w) * scale_mm;
        p_bot[q][2] = ((double)cb->wz / (double)cb->w) * scale_mm;
        p_top[q][0] = ((double)ct->wx / (double)ct->w) * scale_mm;
        p_top[q][1] = ((double)ct->wy / (double)ct->w) * scale_mm;
        p_top[q][2] = ((double)ct->wz / (double)ct->w) * scale_mm;
        uint32_t cpb = s_fstep_pt(&sb, &nid, p_bot[q]);
        v_bot[q] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, v_bot[q]);
        s_sb_append_str(&sb, "=VERTEX_POINT('',#"); s_sb_append_u32(&sb, cpb); s_sb_append_str(&sb, ");\n");
        uint32_t cpt = s_fstep_pt(&sb, &nid, p_top[q]);
        v_top[q] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, v_top[q]);
        s_sb_append_str(&sb, "=VERTEX_POINT('',#"); s_sb_append_u32(&sb, cpt); s_sb_append_str(&sb, ");\n");
    }

    /* Shared boundary edges: 4 bottom arcs, 4 top arcs, 4 meridian curves */
    uint32_t ec_bot[4] = {0}, ec_top[4] = {0}, ec_mer[4] = {0};
    for (int q = 0; q < 4; q++) {
        int qn = (q + 1) % 4;
        /* Bottom rational quadratic arc (u=0..2, j=0) */
        uint32_t bcp[3];
        char bw[3][64];
        for (int i = 0; i < 3; i++) {
            const BrepNurbsCtrlPt *c = &quads[q].ctrl[i * 4 + 0];
            double pt[3] = {((double)c->wx / c->w) * scale_mm,
                            ((double)c->wy / c->w) * scale_mm,
                            ((double)c->wz / c->w) * scale_mm};
            bcp[i] = s_fstep_pt(&sb, &nid, pt);
            s_fmt_step_real((double)c->w, bw[i], sizeof(bw[i]));
        }
        uint32_t bc = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, bc);
        s_sb_append_str(&sb, "=(BOUNDED_CURVE()B_SPLINE_CURVE(2,(#");
        s_sb_append_u32(&sb, bcp[0]); s_sb_append_str(&sb, ",#");
        s_sb_append_u32(&sb, bcp[1]); s_sb_append_str(&sb, ",#");
        s_sb_append_u32(&sb, bcp[2]);
        s_sb_append_str(&sb, "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((3,3),(0.,1.),.QUASI_UNIFORM_KNOTS.)"
                             "CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((");
        s_sb_append_str(&sb, bw[0]); s_sb_append_str(&sb, ",");
        s_sb_append_str(&sb, bw[1]); s_sb_append_str(&sb, ",");
        s_sb_append_str(&sb, bw[2]); s_sb_append_str(&sb, "))REPRESENTATION_ITEM(''));\n");
        ec_bot[q] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, ec_bot[q]);
        s_sb_append_str(&sb, "=EDGE_CURVE('',#"); s_sb_append_u32(&sb, v_bot[q]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, v_bot[qn]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, bc); s_sb_append_str(&sb, ",.T.);\n");

        /* Top rational quadratic arc (u=0..2, j=deg_v) */
        uint32_t tcp[3];
        char tw[3][64];
        for (int i = 0; i < 3; i++) {
            const BrepNurbsCtrlPt *c = &quads[q].ctrl[i * 4 + deg_v];
            double pt[3] = {((double)c->wx / c->w) * scale_mm,
                            ((double)c->wy / c->w) * scale_mm,
                            ((double)c->wz / c->w) * scale_mm};
            tcp[i] = s_fstep_pt(&sb, &nid, pt);
            s_fmt_step_real((double)c->w, tw[i], sizeof(tw[i]));
        }
        uint32_t tc = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, tc);
        s_sb_append_str(&sb, "=(BOUNDED_CURVE()B_SPLINE_CURVE(2,(#");
        s_sb_append_u32(&sb, tcp[0]); s_sb_append_str(&sb, ",#");
        s_sb_append_u32(&sb, tcp[1]); s_sb_append_str(&sb, ",#");
        s_sb_append_u32(&sb, tcp[2]);
        s_sb_append_str(&sb, "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((3,3),(0.,1.),.QUASI_UNIFORM_KNOTS.)"
                             "CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((");
        s_sb_append_str(&sb, tw[0]); s_sb_append_str(&sb, ",");
        s_sb_append_str(&sb, tw[1]); s_sb_append_str(&sb, ",");
        s_sb_append_str(&sb, tw[2]); s_sb_append_str(&sb, "))REPRESENTATION_ITEM(''));\n");
        ec_top[q] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, ec_top[q]);
        s_sb_append_str(&sb, "=EDGE_CURVE('',#"); s_sb_append_u32(&sb, v_top[q]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, v_top[qn]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, tc); s_sb_append_str(&sb, ",.T.);\n");

        /* Meridian curve at u=0 (j=0..deg_v) */
        uint32_t mcp[4];
        char mw[4][64];
        for (uint64_t j = 0; j <= deg_v; j++) {
            const BrepNurbsCtrlPt *c = &quads[q].ctrl[0 * 4 + j];
            double pt[3] = {((double)c->wx / c->w) * scale_mm,
                            ((double)c->wy / c->w) * scale_mm,
                            ((double)c->wz / c->w) * scale_mm};
            mcp[j] = s_fstep_pt(&sb, &nid, pt);
            s_fmt_step_real((double)c->w, mw[j], sizeof(mw[j]));
        }
        uint32_t mc = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, mc);
        s_sb_append_str(&sb, "=(BOUNDED_CURVE()B_SPLINE_CURVE(");
        s_sb_append_u32(&sb, (uint32_t)deg_v); s_sb_append_str(&sb, ",(");
        for (uint64_t j = 0; j <= deg_v; j++) {
            if (j) s_sb_append_str(&sb, ",");
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, mcp[j]);
        }
        s_sb_append_str(&sb, "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((");
        s_sb_append_u32(&sb, (uint32_t)(deg_v + 1ULL)); s_sb_append_str(&sb, ",");
        s_sb_append_u32(&sb, (uint32_t)(deg_v + 1ULL));
        s_sb_append_str(&sb, "),(0.,1.),.QUASI_UNIFORM_KNOTS.)CURVE()GEOMETRIC_REPRESENTATION_ITEM()"
                             "RATIONAL_B_SPLINE_CURVE((");
        for (uint64_t j = 0; j <= deg_v; j++) {
            if (j) s_sb_append_str(&sb, ",");
            s_sb_append_str(&sb, mw[j]);
        }
        s_sb_append_str(&sb, "))REPRESENTATION_ITEM(''));\n");
        ec_mer[q] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, ec_mer[q]);
        s_sb_append_str(&sb, "=EDGE_CURVE('',#"); s_sb_append_u32(&sb, v_bot[q]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, v_top[q]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, mc); s_sb_append_str(&sb, ",.T.);\n");
    }

    /* 4 Rational NURBS quadrant faces + 2 planar end-caps */
    uint32_t faces[6] = {0};
    for (int q = 0; q < 4; q++) {
        int qn = (q + 1) % 4;
        uint32_t grid[3][4];
        char wgrid[3][4][64];
        for (int i = 0; i < 3; i++) {
            for (uint64_t j = 0; j <= deg_v; j++) {
                const BrepNurbsCtrlPt *c = &quads[q].ctrl[i * 4 + j];
                double pt[3] = {((double)c->wx / c->w) * scale_mm,
                                ((double)c->wy / c->w) * scale_mm,
                                ((double)c->wz / c->w) * scale_mm};
                grid[i][j] = s_fstep_pt(&sb, &nid, pt);
                s_fmt_step_real((double)c->w, wgrid[i][j], sizeof(wgrid[i][j]));
            }
        }
        uint32_t sid = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, sid);
        s_sb_append_str(&sb, "=(BOUNDED_SURFACE()B_SPLINE_SURFACE(2,");
        s_sb_append_u32(&sb, (uint32_t)deg_v); s_sb_append_str(&sb, ",(");
        for (int i = 0; i < 3; i++) {
            s_sb_append_str(&sb, i ? ",(" : "(");
            for (uint64_t j = 0; j <= deg_v; j++) {
                if (j) s_sb_append_str(&sb, ",");
                s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, grid[i][j]);
            }
            s_sb_append_str(&sb, ")");
        }
        s_sb_append_str(&sb, "),.UNSPECIFIED.,.F.,.F.,.F.)B_SPLINE_SURFACE_WITH_KNOTS((3,3),(");
        s_sb_append_u32(&sb, (uint32_t)(deg_v + 1ULL)); s_sb_append_str(&sb, ",");
        s_sb_append_u32(&sb, (uint32_t)(deg_v + 1ULL));
        s_sb_append_str(&sb, "),(0.,1.),(0.,1.),.QUASI_UNIFORM_KNOTS.)GEOMETRIC_REPRESENTATION_ITEM()"
                             "RATIONAL_B_SPLINE_SURFACE((");
        for (int i = 0; i < 3; i++) {
            s_sb_append_str(&sb, i ? ",(" : "(");
            for (uint64_t j = 0; j <= deg_v; j++) {
                if (j) s_sb_append_str(&sb, ",");
                s_sb_append_str(&sb, wgrid[i][j]);
            }
            s_sb_append_str(&sb, ")");
        }
        s_sb_append_str(&sb, "))REPRESENTATION_ITEM('')SURFACE());\n");

        uint32_t oe0 = nid++, oe1 = nid++, oe2 = nid++, oe3 = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, oe0);
        s_sb_append_str(&sb, "=ORIENTED_EDGE('',*,*,#"); s_sb_append_u32(&sb, ec_bot[q]); s_sb_append_str(&sb, ",.T.);\n");
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, oe1);
        s_sb_append_str(&sb, "=ORIENTED_EDGE('',*,*,#"); s_sb_append_u32(&sb, ec_mer[qn]); s_sb_append_str(&sb, ",.T.);\n");
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, oe2);
        s_sb_append_str(&sb, "=ORIENTED_EDGE('',*,*,#"); s_sb_append_u32(&sb, ec_top[q]); s_sb_append_str(&sb, ",.F.);\n");
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, oe3);
        s_sb_append_str(&sb, "=ORIENTED_EDGE('',*,*,#"); s_sb_append_u32(&sb, ec_mer[q]); s_sb_append_str(&sb, ",.F.);\n");
        uint32_t el = nid++, fob = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, el);
        s_sb_append_str(&sb, "=EDGE_LOOP('',(#"); s_sb_append_u32(&sb, oe0); s_sb_append_str(&sb, ",#");
        s_sb_append_u32(&sb, oe1); s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, oe2);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, oe3); s_sb_append_str(&sb, "));\n");
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, fob);
        s_sb_append_str(&sb, "=FACE_OUTER_BOUND('',#"); s_sb_append_u32(&sb, el); s_sb_append_str(&sb, ",.T.);\n");
        faces[q] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, faces[q]);
        s_sb_append_str(&sb, "=ADVANCED_FACE('',(#"); s_sb_append_u32(&sb, fob);
        s_sb_append_str(&sb, "),#"); s_sb_append_u32(&sb, sid); s_sb_append_str(&sb, ",.T.);\n");
    }

    /* Bottom planar cap (normal -W, reversed bot arcs) & Top planar cap (normal +W, fwd top arcs) */
    double inv_fs = 1.0 / (double)(axis_frame->frame_scale ? axis_frame->frame_scale : 1ULL);
    double ax_u[3] = {(double)axis_frame->ux * inv_fs, (double)axis_frame->uy * inv_fs, (double)axis_frame->uz * inv_fs};
    double ax_w[3] = {(double)axis_frame->wx * inv_fs, (double)axis_frame->wy * inv_fs, (double)axis_frame->wz * inv_fs};
    double ax_wn[3] = {-ax_w[0], -ax_w[1], -ax_w[2]};
    for (int cap = 0; cap < 2; cap++) {
        double c_org[3] = {0, 0, 0};
        for (int q = 0; q < 4; q++)
            for (int k = 0; k < 3; k++) c_org[k] += 0.25 * (cap == 0 ? p_bot[q][k] : p_top[q][k]);
        uint32_t pl_ax = s_fstep_ax2(&sb, &nid, c_org, cap == 0 ? ax_wn : ax_w, ax_u);
        uint32_t pl_id = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, pl_id);
        s_sb_append_str(&sb, "=PLANE('',#"); s_sb_append_u32(&sb, pl_ax); s_sb_append_str(&sb, ");\n");
        uint32_t oes[4];
        for (int k = 0; k < 4; k++) {
            int qi = (cap == 0) ? (3 - k) : k;
            oes[k] = nid++;
            s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, oes[k]);
            s_sb_append_str(&sb, "=ORIENTED_EDGE('',*,*,#");
            s_sb_append_u32(&sb, cap == 0 ? ec_bot[qi] : ec_top[qi]);
            s_sb_append_str(&sb, cap == 0 ? ",.F.);\n" : ",.T.);\n");
        }
        uint32_t el = nid++, fob = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, el);
        s_sb_append_str(&sb, "=EDGE_LOOP('',(#"); s_sb_append_u32(&sb, oes[0]); s_sb_append_str(&sb, ",#");
        s_sb_append_u32(&sb, oes[1]); s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, oes[2]);
        s_sb_append_str(&sb, ",#"); s_sb_append_u32(&sb, oes[3]); s_sb_append_str(&sb, "));\n");
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, fob);
        s_sb_append_str(&sb, "=FACE_OUTER_BOUND('',#"); s_sb_append_u32(&sb, el); s_sb_append_str(&sb, ",.T.);\n");
        faces[4 + cap] = nid++;
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, faces[4 + cap]);
        s_sb_append_str(&sb, "=ADVANCED_FACE('',(#"); s_sb_append_u32(&sb, fob);
        s_sb_append_str(&sb, "),#"); s_sb_append_u32(&sb, pl_id); s_sb_append_str(&sb, ",.T.);\n");
    }

    uint32_t cs = nid++;
    s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, cs); s_sb_append_str(&sb, "=CLOSED_SHELL('',(");
    for (int f = 0; f < 6; f++) {
        if (f) s_sb_append_str(&sb, ",");
        s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, faces[f]);
    }
    s_sb_append_str(&sb, "));\n");
    uint32_t msb = nid++, absr = nid++, sdr = nid++;
    s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, msb);
    s_sb_append_str(&sb, "=MANIFOLD_SOLID_BREP('RevolvedNurbsVerified',#"); s_sb_append_u32(&sb, cs); s_sb_append_str(&sb, ");\n");
    s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, absr);
    s_sb_append_str(&sb, "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17,#"); s_sb_append_u32(&sb, msb); s_sb_append_str(&sb, "),#13);\n");
    s_sb_append_str(&sb, "#"); s_sb_append_u32(&sb, sdr);
    s_sb_append_str(&sb, "=SHAPE_DEFINITION_REPRESENTATION(#8,#"); s_sb_append_u32(&sb, absr); s_sb_append_str(&sb, ");\n");

    uint8_t ftr[64];
    s_bump(PYBS_FAM_STEP_EXPORT);
    uint64_t flen = leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL);
    if (flen == BREP_STEP_OVF || flen > sizeof(ftr)) {
        s_sb_free(&sb);
        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "STEP footer emit failed");
        return 0;
    }
    s_sb_append_bytes(&sb, ftr, (size_t)flen);
    if (sb.oom || sb.len > out_cap) {
        s_sb_free(&sb);
        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "STEP output buffer overflow");
        return 0;
    }

    int vok = s_verify_step_bytes_strict((const uint8_t *)sb.data, sb.len, 1, &rep->x64_err_code);
    if (!vok) {
        s_sb_free(&sb);
        s_set_err(rep->fail_reason, sizeof(rep->fail_reason), "revolved NURBS STEP rejected by StepVerify --strict");
        return 0;
    }
    memcpy(out_buf, sb.data, sb.len);
    *out_len = sb.len;
    rep->ok = 1;
    rep->x64_verified = 1u;
    rep->byte_len = (uint64_t)sb.len;
    s_sb_free(&sb);
    return 1;
}

#endif /* PYBREP_BRIDGE_STRICT_EXT2_INC */
