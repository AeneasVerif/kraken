/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * brep_freeform_local.inc — Op 1 (`GroupChamfer`: brep_chamfer_edges) and
 * Op 2 (`GroupFillet`: brep_fillet_edges, brep_fillet_nonconvex_notch,
 * brep_fillet_r01_setback_box, brep_fillet_variable_canal_box).
 * Included directly inside `brep_freeform.c`.
 */

/* ============================================================================
 * 1. Sharp-Edge Inspection, Matching & Clearance Validation on BrepShell
 * ============================================================================ */

typedef struct {
    u32    te_idx;
    u32    gc_id;
    u32    fa;
    u32    fb;
    u32    v0;
    u32    v1;
    double p0[3];
    double p1[3];
    double dir[3];
    double len;
    double n1[3];      /* unit outward normal of fa */
    double n2[3];      /* unit outward normal of fb */
    double t1[3];      /* unit vector in fa pointing away from edge into fa */
    double t2[3];      /* unit vector in fb pointing away from edge into fb */
    double max_d1;     /* available extent of fa along t1 */
    double max_d2;     /* available extent of fb along t2 */
    bool   is_convex;  /* true: convex dihedral < 180 deg; false: reflex > 180 deg */
} FfEdgeInfo;

static void ff_shell_face_normal_dbl(const BrepShell *sh, u32 fi, double out[3]) {
    const BrepFace *f = &sh->faces[fi];
    const BrepSurf *s = &sh->surfs[f->surf_id];
    double sgn = (double)(s->orient * f->orient);
    double ax[3] = {
        nfe_to_double(&sh->nf, &s->axis.x),
        nfe_to_double(&sh->nf, &s->axis.y),
        nfe_to_double(&sh->nf, &s->axis.z)
    };
    ff_unit3(ax, out);
    for (int c = 0; c < 3; c++) out[c] *= sgn;
}

static bool ff_extract_edge_info(const BrepShell *sh, u32 te_idx, FfEdgeInfo *info) {
    memset(info, 0, sizeof(*info));
    if (!sh || te_idx >= sh->n_tedges) return false;
    const BrepTopoEdge *te = &sh->tedges[te_idx];
    if (te->he0 >= sh->n_hes || te->he1 >= sh->n_hes) return false;
    const BrepHalfEdge *he0 = &sh->hes[te->he0];
    const BrepHalfEdge *he1 = &sh->hes[te->he1];
    if (he0->is_pole || he1->is_pole) return false;
    u32 fa = he0->face_id, fb = he1->face_id;
    if (fa >= sh->n_faces || fb >= sh->n_faces || fa == fb) return false;
    if (sh->surfs[sh->faces[fa].surf_id].kind != BREP_SURF_PLANE ||
        sh->surfs[sh->faces[fb].surf_id].kind != BREP_SURF_PLANE) {
        return false;
    }
    u32 gc_id = te->geom_curve_id;
    if (gc_id >= sh->n_gcurves) return false;
    const BrepGeomCurve *gc = &sh->gcurves[gc_id];
    if (gc->is_pole || gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts) return false;

    info->te_idx = te_idx;
    info->gc_id = gc_id;
    info->fa = fa;
    info->fb = fb;
    info->v0 = he0->src_geom_vert;
    info->v1 = he0->dst_geom_vert;
    info->p0[0] = sh->gverts[info->v0].dx;
    info->p0[1] = sh->gverts[info->v0].dy;
    info->p0[2] = sh->gverts[info->v0].dz;
    info->p1[0] = sh->gverts[info->v1].dx;
    info->p1[1] = sh->gverts[info->v1].dy;
    info->p1[2] = sh->gverts[info->v1].dz;

    double dv[3] = { info->p1[0] - info->p0[0], info->p1[1] - info->p0[1], info->p1[2] - info->p0[2] };
    info->len = ff_norm3(dv);
    if (info->len < 1e-9) return false;
    for (int c = 0; c < 3; c++) info->dir[c] = dv[c] / info->len;

    ff_shell_face_normal_dbl(sh, fa, info->n1);
    ff_shell_face_normal_dbl(sh, fb, info->n2);
    if (fabs(ff_dot3(info->n1, info->n2)) > 0.9999) return false; /* coplanar seam, not sharp! */

    /* Along he0 (CCW around fa), inward tangent into fa is n1 x dir!
     * Along he1 (opposite direction -dir, CCW around fb), inward tangent into fb is n2 x (-dir) = dir x n2! */
    ff_cross3(info->n1, info->dir, info->t1);
    ff_cross3(info->dir, info->n2, info->t2);
    if (!ff_unit3(info->t1, info->t1) || !ff_unit3(info->t2, info->t2)) return false;

    /* Convex edge <=> t1 points into negative half-space of fb (t1 . n2 < 0)! */
    double s_cvx = ff_dot3(info->t1, info->n2);
    if (fabs(s_cvx) < 1e-9) return false;
    info->is_convex = (s_cvx < 0.0);

    /* Measure available face extents along t1 (on fa) and t2 (on fb) for fail-closed guard */
    double m1 = 0.0, m2 = 0.0;
    for (u32 h = 0; h < sh->n_hes; h++) {
        u32 gv = sh->hes[h].src_geom_vert;
        if (gv >= sh->n_gverts) continue;
        double q[3] = { sh->gverts[gv].dx - info->p0[0], sh->gverts[gv].dy - info->p0[1], sh->gverts[gv].dz - info->p0[2] };
        if (sh->hes[h].face_id == fa) {
            double d = ff_dot3(q, info->t1);
            if (d > m1) m1 = d;
        } else if (sh->hes[h].face_id == fb) {
            double d = ff_dot3(q, info->t2);
            if (d > m2) m2 = d;
        }
    }
    info->max_d1 = m1;
    info->max_d2 = m2;
    return (m1 > 1e-7 && m2 > 1e-7);
}

static bool ff_match_edge_sel(const BrepShell *sh, const BrepFfEdgeSel *sel, u32 *te_out) {
    if (!sh || !sel || !te_out) return false;
    if (sel->by_curve_id) {
        for (u32 i = 0; i < sh->n_tedges; i++) {
            if (sh->tedges[i].geom_curve_id == sel->geom_curve_id) {
                *te_out = i;
                return true;
            }
        }
        return false;
    }
    double tol = (sel->tol > 0.0) ? sel->tol : 1e-3;
    for (u32 i = 0; i < sh->n_tedges; i++) {
        u32 gc_id = sh->tedges[i].geom_curve_id;
        if (gc_id >= sh->n_gcurves) continue;
        const BrepGeomCurve *gc = &sh->gcurves[gc_id];
        if (gc->is_pole || gc->v_start >= sh->n_gverts || gc->v_end >= sh->n_gverts) continue;
        double a[3] = { sh->gverts[gc->v_start].dx, sh->gverts[gc->v_start].dy, sh->gverts[gc->v_start].dz };
        double b[3] = { sh->gverts[gc->v_end].dx,   sh->gverts[gc->v_end].dy,   sh->gverts[gc->v_end].dz };
        bool fwd = (ff_dist3(a, sel->p0) <= tol && ff_dist3(b, sel->p1) <= tol);
        bool rev = (ff_dist3(a, sel->p1) <= tol && ff_dist3(b, sel->p0) <= tol);
        if (fwd || rev) { *te_out = i; return true; }
    }
    return false;
}

static bool ff_pt_strictly_outside_shell(BrepCtx *ctx, const BrepShell *sh, const double pt[3]) {
    if (!ff_vec3_finite(pt)) return false;
    BrepVec3Nf v; ff_v3_init(&v, sh->nf.deg);
    ff_v3_set_snap(&v, sh->nf.deg, pt, 10000LL);
    i32 inside = brep_point_in_solid(ctx, sh, &v);
    ff_v3_clear(&v);
    return (inside == 0);
}

static double ff_key_to_f64(u64 k) {
    u64 bits = brep_key_to_f64_bits(k);
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

/* Exact ray-to-face clearance probe against all faces of `sh` along `unit_dir` (P1-9 fix!).
 * Returns minimum positive distance t > 1e-6 to any face AABB/plane (capped at `max_d`). */
static double ff_ray_clearance_shell(const BrepShell *sh, const double orig[3],
                                     const double unit_dir[3], double max_d) {
    double best = max_d;
    if (!sh || !ff_vec3_finite(orig) || !ff_vec3_finite(unit_dir)) return 0.0;
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepFace *f = &sh->faces[fi];
        if (f->surf_id >= sh->n_surfs) continue;
        double bmin[3] = { ff_key_to_f64(f->bbox.xmin_k), ff_key_to_f64(f->bbox.ymin_k), ff_key_to_f64(f->bbox.zmin_k) };
        double bmax[3] = { ff_key_to_f64(f->bbox.xmax_k), ff_key_to_f64(f->bbox.ymax_k), ff_key_to_f64(f->bbox.zmax_k) };
        const BrepSurf *s = &sh->surfs[f->surf_id];
        if (s->kind == BREP_SURF_PLANE) {
            double fo[3] = { nfe_to_double(&sh->nf, &s->origin.x), nfe_to_double(&sh->nf, &s->origin.y), nfe_to_double(&sh->nf, &s->origin.z) };
            double fn[3]; ff_shell_face_normal_dbl(sh, fi, fn);
            double dn = ff_dot3(unit_dir, fn);
            if (fabs(dn) < 1e-12) continue;
            double dp[3] = { fo[0] - orig[0], fo[1] - orig[1], fo[2] - orig[2] };
            double t = ff_dot3(dp, fn) / dn;
            if (t <= 1e-6 || t >= best) continue;
            double q[3] = { orig[0] + t * unit_dir[0], orig[1] + t * unit_dir[1], orig[2] + t * unit_dir[2] };
            double pad = 1e-3;
            if (q[0] >= bmin[0] - pad && q[0] <= bmax[0] + pad &&
                q[1] >= bmin[1] - pad && q[1] <= bmax[1] + pad &&
                q[2] >= bmin[2] - pad && q[2] <= bmax[2] + pad) {
                best = t;
            }
        } else {
            /* Conservative AABB slab entry distance for curved faces */
            double tmin = 1e-6, tmax = best;
            bool hit = true;
            for (int c = 0; c < 3; c++) {
                if (fabs(unit_dir[c]) < 1e-12) {
                    if (orig[c] < bmin[c] - 1e-3 || orig[c] > bmax[c] + 1e-3) { hit = false; break; }
                } else {
                    double t0 = (bmin[c] - 1e-3 - orig[c]) / unit_dir[c];
                    double t1 = (bmax[c] + 1e-3 - orig[c]) / unit_dir[c];
                    if (t0 > t1) { double tmp = t0; t0 = t1; t1 = tmp; }
                    if (t0 > tmin) tmin = t0;
                    if (t1 < tmax) tmax = t1;
                    if (tmax < tmin) { hit = false; break; }
                }
            }
            if (hit && tmin > 1e-6 && tmin < best) best = tmin;
        }
    }
    return best;
}

/* Compute safe clearance-bounded tool extension along `unit_dir` from `orig` (never chops nearby walls!). */
static double ff_safe_tool_ext(BrepCtx *ctx, const BrepShell *sh,
                               const double orig[3], const double unit_dir[3],
                               double want_max) {
    if (want_max <= 1e-6) return 0.0;
    double gap = ff_ray_clearance_shell(sh, orig, unit_dir, want_max * 4.0);
    double s = fmin(want_max, 0.25 * gap);
    for (int it = 0; it < 10 && s > 1e-5; it++) {
        double pr[3] = { orig[0] + s * unit_dir[0], orig[1] + s * unit_dir[1], orig[2] + s * unit_dir[2] };
        if (ff_pt_strictly_outside_shell(ctx, sh, pr)) return s;
        s *= 0.5;
    }
    return 0.0;
}

/* ============================================================================
 * 2. Op 1: `brep_chamfer_edges` (`GroupChamfer`)
 *    Exact planar chamfering (symmetric/asymmetric, convex/concave, chains,
 *    and 3-edge convex corners with exact planar bevel triangle!) -> BrepShell.
 * ============================================================================ */

static u64 ff_build_chamfer_wedge(BrepCtx *ctx, BrepShell *out,
                                  const BrepShell *src, const FfEdgeInfo *e,
                                  double d1, double d2) {
    /* P1-9: Clearance-bounded axial & corner extensions (never chop nearby walls across narrow gaps!) */
    double pad0 = 0.0, pad1 = 0.0;
    double max_pad = fmin(0.15, 0.05 * fmin(d1, d2));
    if (e->is_convex) {
        double neg_dir[3] = { -e->dir[0], -e->dir[1], -e->dir[2] };
        double p0_m[3], p1_m[3];
        for (int c = 0; c < 3; c++) {
            p0_m[c] = e->p0[c] + 0.25 * d1 * e->t1[c] + 0.25 * d2 * e->t2[c];
            p1_m[c] = e->p1[c] + 0.25 * d1 * e->t1[c] + 0.25 * d2 * e->t2[c];
        }
        double a0 = ff_safe_tool_ext(ctx, src, e->p0, neg_dir, max_pad);
        double b0 = ff_safe_tool_ext(ctx, src, p0_m, neg_dir, max_pad);
        pad0 = fmin(a0, b0);
        double a1 = ff_safe_tool_ext(ctx, src, e->p1, e->dir, max_pad);
        double b1 = ff_safe_tool_ext(ctx, src, p1_m, e->dir, max_pad);
        pad1 = fmin(a1, b1);
    }

    /* Cross-section 2D frame */
    double u_ax[3], v_ax[3], n_ax[3];
    memcpy(u_ax, e->t1, 3u * sizeof(double));
    memcpy(n_ax, e->dir, 3u * sizeof(double));
    ff_cross3(n_ax, u_ax, v_ax);
    ff_unit3(v_ax, v_ax);
    ff_cross3(v_ax, n_ax, u_ax);
    ff_unit3(u_ax, u_ax);

    /* P1-9: Clearance-bounded outward corner apex Q3 = p0 - ext*(t1 + t2) */
    double ext = 0.0;
    if (e->is_convex) {
        double want_ext = fmin(0.15, 0.05 * fmin(d1, d2));
        double out_d[3] = { -(e->t1[0] + e->t2[0]), -(e->t1[1] + e->t2[1]), -(e->t1[2] + e->t2[2]) };
        double nt1[3] = { -e->t1[0], -e->t1[1], -e->t1[2] };
        double nt2[3] = { -e->t2[0], -e->t2[1], -e->t2[2] };
        double pm[3] = { 0.5 * (e->p0[0] + e->p1[0]), 0.5 * (e->p0[1] + e->p1[1]), 0.5 * (e->p0[2] + e->p1[2]) };
        if (ff_unit3(out_d, out_d)) {
            double c0 = ff_safe_tool_ext(ctx, src, e->p0, out_d, want_ext);
            double cm = ff_safe_tool_ext(ctx, src, pm,    out_d, want_ext);
            double c1 = ff_safe_tool_ext(ctx, src, e->p1, out_d, want_ext);
            double g1 = fmin(ff_ray_clearance_shell(src, e->p0, nt1, want_ext * 4.0),
                             ff_ray_clearance_shell(src, pm,    nt1, want_ext * 4.0));
            double g2 = fmin(ff_ray_clearance_shell(src, e->p0, nt2, want_ext * 4.0),
                             ff_ray_clearance_shell(src, pm,    nt2, want_ext * 4.0));
            ext = fmin(fmin(c0, fmin(cm, c1)), 0.25 * fmin(g1, g2));
        }
    }
    double q1[3], q2[3], q3[3];
    for (int c = 0; c < 3; c++) {
        q1[c] = e->p0[c] + d1 * e->t1[c];
        q2[c] = e->p0[c] + d2 * e->t2[c];
        if (e->is_convex) {
            q3[c] = e->p0[c] - ext * (e->t1[c] + e->t2[c]);
        } else {
            q3[c] = e->p0[c];
        }
    }

    /* Build exact 3-vertex triangular prism in pure Q^3 (exact rational coordinates!) */
    BrepBigRat base[3][3], top[3][3], dv[3];
    double a0[3] = { e->p0[0] - pad0 * e->dir[0], e->p0[1] - pad0 * e->dir[1], e->p0[2] - pad0 * e->dir[2] };
    double a1[3] = { e->p1[0] + pad1 * e->dir[0], e->p1[1] + pad1 * e->dir[1], e->p1[2] + pad1 * e->dir[2] };
    double span_v[3] = { a1[0] - a0[0], a1[1] - a0[1], a1[2] - a0[2] };
    double base_d[3][3];
    for (int c = 0; c < 3; c++) {
        base_d[0][c] = q1[c] - pad0 * e->dir[c];
        base_d[1][c] = q2[c] - pad0 * e->dir[c];
        base_d[2][c] = q3[c] - pad0 * e->dir[c];
    }
    /* Ensure CCW wrt +dir (i.e. ((base[1]-base[0]) x (base[2]-base[0])) . dir > 0) */
    double e01[3] = { base_d[1][0]-base_d[0][0], base_d[1][1]-base_d[0][1], base_d[1][2]-base_d[0][2] };
    double e02[3] = { base_d[2][0]-base_d[0][0], base_d[2][1]-base_d[0][1], base_d[2][2]-base_d[0][2] };
    double cr[3]; ff_cross3(e01, e02, cr);
    if (ff_dot3(cr, e->dir) < 0.0) {
        for (int c = 0; c < 3; c++) { double tmp = base_d[1][c]; base_d[1][c] = base_d[2][c]; base_d[2][c] = tmp; }
    }

    for (int c = 0; c < 3; c++) {
        br_init(&dv[c]);
        ff_br_snap(&dv[c], span_v[c], 100000LL);
    }
    for (int i = 0; i < 3; i++) {
        for (int c = 0; c < 3; c++) {
            br_init(&base[i][c]); br_init(&top[i][c]);
            ff_br_snap(&base[i][c], base_d[i][c], 100000LL);
            br_add(&top[i][c], &base[i][c], &dv[c]);
        }
    }

    BrepShell raw;
    brep_shell_init(&raw, BREP_NF_Q);
    /* Bottom triangle (CW wrt +dir -> outward -dir) */
    BrepBigRat bot_tri[3][3];
    for (int i = 0; i < 3; i++)
        for (int c = 0; c < 3; c++) { br_init(&bot_tri[i][c]); br_copy(&bot_tri[i][c], &base[2 - i][c]); }
    bool ok = ff_raw_add_planar_poly_q(&raw, bot_tri, 3u)
           && ff_raw_add_planar_poly_q(&raw, top, 3u);
    for (int i = 0; i < 3; i++) for (int c = 0; c < 3; c++) br_clear(&bot_tri[i][c]);

    /* 3 side quads (parallel to dv -> identically coplanar over Q!) */
    for (int i = 0; i < 3 && ok; i++) {
        int j = (i + 1) % 3;
        BrepBigRat quad[4][3];
        for (int c = 0; c < 3; c++) {
            br_init(&quad[0][c]); br_copy(&quad[0][c], &base[i][c]);
            br_init(&quad[1][c]); br_copy(&quad[1][c], &base[j][c]);
            br_init(&quad[2][c]); br_copy(&quad[2][c], &top[j][c]);
            br_init(&quad[3][c]); br_copy(&quad[3][c], &top[i][c]);
        }
        ok &= ff_raw_add_planar_poly_q(&raw, quad, 4u);
        for (int k = 0; k < 4; k++) for (int c = 0; c < 3; c++) br_clear(&quad[k][c]);
    }
    for (int i = 0; i < 3; i++)
        for (int c = 0; c < 3; c++) { br_clear(&base[i][c]); br_clear(&top[i][c]); }
    for (int c = 0; c < 3; c++) br_clear(&dv[c]);

    if (!ok) { brep_shell_free(&raw); return BREP_ERR_DEGENERATE; }
    return ff_raw_finalize_certified(out, &raw);
}

/* Build exact 3-edge convex corner bevel tetrahedron cutting off corner V along plane Δ(C0, C1, C2)! */
static u64 ff_build_corner_bevel_tet(BrepCtx *ctx, const BrepShell *src,
                                     BrepShell *out, const double V[3],
                                     const double C0[3], const double C1[3], const double C2[3]) {
    double e01[3] = { C1[0] - C0[0], C1[1] - C0[1], C1[2] - C0[2] };
    double e02[3] = { C2[0] - C0[0], C2[1] - C0[1], C2[2] - C0[2] };
    double n[3]; ff_cross3(e01, e02, n);
    if (!ff_unit3(n, n)) return BREP_ERR_DEGENERATE;
    double dv[3] = { V[0] - C0[0], V[1] - C0[1], V[2] - C0[2] };
    double h = ff_dot3(dv, n);
    if (fabs(h) < 1e-9) return BREP_ERR_DEGENERATE;
    /* Orient n so it points from triangle TOWARD corner V (h > 0) */
    double p0[3], p1[3], p2[3];
    memcpy(p0, C0, 3u * sizeof(double));
    if (h > 0.0) { memcpy(p1, C1, 3u * sizeof(double)); memcpy(p2, C2, 3u * sizeof(double)); }
    else {
        h = -h;
        for (int c = 0; c < 3; c++) n[c] = -n[c];
        memcpy(p1, C2, 3u * sizeof(double)); memcpy(p2, C1, 3u * sizeof(double));
    }
    /* P1-9: Clearance-bounded tetrahedron expansion */
    double ext_n = ff_safe_tool_ext(ctx, src, V, n, fmin(0.2, 0.1 * h));
    double ctr[3] = { (p0[0]+p1[0]+p2[0])/3.0, (p0[1]+p1[1]+p2[1])/3.0, (p0[2]+p1[2]+p2[2])/3.0 };
    double q[4][3];
    const double *src_p[3] = { p0, p1, p2 };
    double sc = (ext_n > 1e-4) ? 1.05 : 1.0;
    for (int i = 0; i < 3; i++) {
        for (int c = 0; c < 3; c++) q[i][c] = ctr[c] + sc * (src_p[i][c] - ctr[c]);
    }
    for (int c = 0; c < 3; c++) q[3][c] = V[c] + ext_n * n[c];

    BrepBigRat qr[4][3];
    for (int i = 0; i < 4; i++)
        for (int c = 0; c < 3; c++) { br_init(&qr[i][c]); ff_br_snap(&qr[i][c], q[i][c], 100000LL); }

    BrepShell raw;
    brep_shell_init(&raw, BREP_NF_Q);
    /* 4 outward-oriented triangles: base (q0, q2, q1) outward -n; 3 sides (q0, q1, q3), (q1, q2, q3), (q2, q0, q3) */
    const int idx[4][3] = { {0, 2, 1}, {0, 1, 3}, {1, 2, 3}, {2, 0, 3} };
    bool ok = true;
    for (int f = 0; f < 4 && ok; f++) {
        BrepBigRat tri[3][3];
        for (int k = 0; k < 3; k++)
            for (int c = 0; c < 3; c++) { br_init(&tri[k][c]); br_copy(&tri[k][c], &qr[idx[f][k]][c]); }
        ok &= ff_raw_add_planar_poly_q(&raw, tri, 3u);
        for (int k = 0; k < 3; k++) for (int c = 0; c < 3; c++) br_clear(&tri[k][c]);
    }
    for (int i = 0; i < 4; i++) for (int c = 0; c < 3; c++) br_clear(&qr[i][c]);
    if (!ok) { brep_shell_free(&raw); return BREP_ERR_DEGENERATE; }
    return ff_raw_finalize_certified(out, &raw);
}

u64 brep_chamfer_edges(BrepCtx *ctx,
                       BrepShell *out,
                       const BrepShell *src,
                       const BrepFfEdgeSel *edges,
                       u32 n_edges,
                       double d1,
                       double d2,
                       BrepFfReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!ctx || !out || !src || !edges || n_edges == 0u ||
        !isfinite(d1) || !isfinite(d2) || d1 <= 1e-7 || d2 <= 1e-7) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid chamfer parameters"); }
        return BREP_ERR_DEGENERATE;
    }

    FfEdgeInfo *einfos = (FfEdgeInfo *)ff_xcalloc(n_edges, sizeof(FfEdgeInfo));
    u32 n_uniq = 0u;
    for (u32 i = 0; i < n_edges; i++) {
        u32 te_idx = UINT32_MAX;
        if (!ff_match_edge_sel(src, &edges[i], &te_idx)) {
            free(einfos);
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "selected edge %u not found", i); }
            return BREP_ERR_DEGENERATE;
        }
        bool dup = false;
        for (u32 j = 0; j < n_uniq; j++) if (einfos[j].te_idx == te_idx) { dup = true; break; }
        if (dup) continue;
        if (!ff_extract_edge_info(src, te_idx, &einfos[n_uniq])) {
            free(einfos);
            if (rep) { rep->status = BREP_ERR_UNSUPPORTED; snprintf(rep->detail, sizeof(rep->detail), "edge %u is not a sharp planar edge", i); }
            return BREP_ERR_UNSUPPORTED;
        }
        /* Fail-closed local clearance check */
        if (d1 >= einfos[n_uniq].max_d1 - 1e-5 || d2 >= einfos[n_uniq].max_d2 - 1e-5) {
            free(einfos);
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "chamfer distance exceeds adjacent face width"); }
            return BREP_ERR_DEGENERATE;
        }
        n_uniq++;
    }
    if (n_uniq == 0u) { free(einfos); return BREP_ERR_DEGENERATE; }

    /* Fail-closed check for opposing parallel chamfered edges on the same face */
    for (u32 i = 0; i < n_uniq; i++) {
        for (u32 j = i + 1u; j < n_uniq; j++) {
            u32 shared_f = UINT32_MAX;
            double ti[3], tj[3], di_f = 0.0, dj_f = 0.0;
            if (einfos[i].fa == einfos[j].fa) { shared_f = einfos[i].fa; memcpy(ti, einfos[i].t1, 24); memcpy(tj, einfos[j].t1, 24); di_f = d1; dj_f = d1; }
            else if (einfos[i].fa == einfos[j].fb) { shared_f = einfos[i].fa; memcpy(ti, einfos[i].t1, 24); memcpy(tj, einfos[j].t2, 24); di_f = d1; dj_f = d2; }
            else if (einfos[i].fb == einfos[j].fa) { shared_f = einfos[i].fb; memcpy(ti, einfos[i].t2, 24); memcpy(tj, einfos[j].t1, 24); di_f = d2; dj_f = d1; }
            else if (einfos[i].fb == einfos[j].fb) { shared_f = einfos[i].fb; memcpy(ti, einfos[i].t2, 24); memcpy(tj, einfos[j].t2, 24); di_f = d2; dj_f = d2; }
            if (shared_f != UINT32_MAX && ff_dot3(ti, tj) < -0.999) {
                double dp[3] = { einfos[j].p0[0]-einfos[i].p0[0], einfos[j].p0[1]-einfos[i].p0[1], einfos[j].p0[2]-einfos[i].p0[2] };
                double gap = ff_dot3(dp, ti);
                if (di_f + dj_f >= gap - 1e-5) {
                    free(einfos);
                    if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "opposing chamfers consume shared face"); }
                    return BREP_ERR_DEGENERATE;
                }
            }
        }
    }

    BrepShell acc;
    u64 rc = ff_shell_clone(&acc, src);
    if (rc != BREP_OK) { free(einfos); return rc; }
    u32 n_cert = 0u;

    /* 1. Apply each selected edge chamfer wedge via certified Boolean */
    for (u32 i = 0; i < n_uniq && rc == BREP_OK; i++) {
        BrepShell wedge;
        memset(&wedge, 0, sizeof(wedge));
        rc = ff_build_chamfer_wedge(ctx, &wedge, src, &einfos[i], d1, d2);
        if (rc != BREP_OK) break;
        BrepShell next;
        u64 op = einfos[i].is_convex ? BREP_OP_DIFFERENCE : BREP_OP_UNION;
        rc = ff_certified_bool(ctx, &next, &acc, &wedge, op, &n_cert);
        brep_shell_free(&wedge);
        if (rc == BREP_OK) {
            brep_shell_free(&acc);
            acc = next;
        }
    }

    /* 2. Detect 3-edge convex corner vertices & cut exact planar corner bevel triangle! */
    for (u32 v = 0; v < src->n_gverts && rc == BREP_OK; v++) {
        u32 inc[4];
        u32 n_inc = 0u;
        for (u32 i = 0; i < n_uniq; i++) {
            if (einfos[i].is_convex && (einfos[i].v0 == v || einfos[i].v1 == v)) {
                if (n_inc < 4u) inc[n_inc++] = i;
            }
        }
        if (n_inc != 3u) continue;
        double V[3] = { src->gverts[v].dx, src->gverts[v].dy, src->gverts[v].dz };
        /* Compute the 3 corner setback points C0, C1, C2 on the 3 shared faces of pairs (0,1), (1,2), (2,0) */
        double C[3][3];
        bool corner_ok = true;
        const u32 pairs[3][2] = { {0, 1}, {1, 2}, {2, 0} };
        for (int p = 0; p < 3 && corner_ok; p++) {
            const FfEdgeInfo *ea = &einfos[inc[pairs[p][0]]];
            const FfEdgeInfo *eb = &einfos[inc[pairs[p][1]]];
            double ta[3], tb[3], da_s = 0.0, db_s = 0.0;
            if (ea->fa == eb->fa)      { memcpy(ta, ea->t1, 24); memcpy(tb, eb->t1, 24); da_s = d1; db_s = d1; }
            else if (ea->fa == eb->fb) { memcpy(ta, ea->t1, 24); memcpy(tb, eb->t2, 24); da_s = d1; db_s = d2; }
            else if (ea->fb == eb->fa) { memcpy(ta, ea->t2, 24); memcpy(tb, eb->t1, 24); da_s = d2; db_s = d1; }
            else if (ea->fb == eb->fb) { memcpy(ta, ea->t2, 24); memcpy(tb, eb->t2, 24); da_s = d2; db_s = d2; }
            else { corner_ok = false; break; }
            /* Solve (C - V) . ta = da_s, (C - V) . tb = db_s inside span(ta, tb) */
            double c_ab = ff_dot3(ta, tb);
            double det = 1.0 - c_ab * c_ab;
            if (fabs(det) < 1e-8) { corner_ok = false; break; }
            double s_a = (da_s - c_ab * db_s) / det;
            double s_b = (db_s - c_ab * da_s) / det;
            for (int c = 0; c < 3; c++) C[p][c] = V[c] + s_a * ta[c] + s_b * tb[c];
        }
        if (corner_ok) {
            BrepShell tet;
            memset(&tet, 0, sizeof(tet));
            rc = ff_build_corner_bevel_tet(ctx, src, &tet, V, C[0], C[1], C[2]);
            if (rc == BREP_OK) {
                BrepShell next;
                rc = ff_certified_bool(ctx, &next, &acc, &tet, BREP_OP_DIFFERENCE, &n_cert);
                brep_shell_free(&tet);
                if (rc == BREP_OK) { brep_shell_free(&acc); acc = next; }
            }
        }
    }
    free(einfos);

    if (rc != BREP_OK || acc.n_faces == 0u) {
        brep_shell_free(&acc);
        if (rep && rep->status == 0ULL) rep->status = rc ? rc : BREP_ERR_DEGENERATE;
        return rc ? rc : BREP_ERR_DEGENERATE;
    }

    u64 vrc = ff_verify_shell_into_report(ctx, &acc, n_cert, rep);
    if (vrc != BREP_OK) {
        brep_shell_free(&acc);
        return vrc;
    }
    *out = acc;
    return BREP_OK;
}

/* ============================================================================
 * 3. Op 2a: `brep_fillet_edges` (`GroupFillet` -> Exact Watertight BrepShell)
 * ============================================================================ */

static bool ff_shell_bbox_rat(const BrepShell *sh, BrepBigRat bmin[3], BrepBigRat bmax[3]) {
    if (!sh || sh->nf.deg != 1u || sh->n_gverts == 0u) return false;
    for (u32 i = 0; i < sh->n_gverts; i++) {
        if (!sh->gverts[i].x.is_nf || !sh->gverts[i].y.is_nf || !sh->gverts[i].z.is_nf) return false;
        const BrepBigRat *v[3] = { &sh->gverts[i].x.val.c[0], &sh->gverts[i].y.val.c[0], &sh->gverts[i].z.val.c[0] };
        for (int c = 0; c < 3; c++) {
            if (i == 0u || br_cmp(v[c], &bmin[c]) < 0) br_copy(&bmin[c], v[c]);
            if (i == 0u || br_cmp(v[c], &bmax[c]) > 0) br_copy(&bmax[c], v[c]);
        }
    }
    return true;
}

static bool ff_detect_axis_box_rat(const BrepShell *sh, BrepBigRat lo[3], BrepBigRat hi[3]) {
    if (!sh || sh->nf.deg != 1u || sh->n_sheets != 1u || sh->n_faces < 6u || sh->n_gverts < 8u) return false;
    for (u32 f = 0; f < sh->n_faces; f++) {
        u32 sid = sh->faces[f].surf_id;
        if (sid >= sh->n_surfs || sh->surfs[sid].kind != BREP_SURF_PLANE) return false;
    }
    if (!ff_shell_bbox_rat(sh, lo, hi)) return false;
    for (int c = 0; c < 3; c++) if (br_cmp(&lo[c], &hi[c]) >= 0) return false;
    bool seen[6] = { false, false, false, false, false, false };
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepSurf *s = &sh->surfs[sh->faces[fi].surf_id];
        i32 sg = s->orient * sh->faces[fi].orient;
        i32 sx = nfe_sgn(&sh->nf, &s->axis.x) * sg;
        i32 sy = nfe_sgn(&sh->nf, &s->axis.y) * sg;
        i32 sz = nfe_sgn(&sh->nf, &s->axis.z) * sg;
        if (((sx != 0) + (sy != 0) + (sz != 0)) != 1) return false;
        if (sx != 0) {
            bool pos = (sx > 0);
            if (br_cmp(&s->origin.x.c[0], pos ? &hi[0] : &lo[0]) != 0) return false;
            seen[pos ? 1 : 0] = true;
        } else if (sy != 0) {
            bool pos = (sy > 0);
            if (br_cmp(&s->origin.y.c[0], pos ? &hi[1] : &lo[1]) != 0) return false;
            seen[pos ? 3 : 2] = true;
        } else {
            bool pos = (sz > 0);
            if (br_cmp(&s->origin.z.c[0], pos ? &hi[2] : &lo[2]) != 0) return false;
            seen[pos ? 5 : 4] = true;
        }
    }
    return seen[0] && seen[1] && seen[2] && seen[3] && seen[4] && seen[5];
}

/* Build exact cylindrical fillet cutter (convex) or gusset (concave) for a single sharp edge via brep_profiles! */
static u64 ff_build_edge_fillet_tool(BrepCtx *ctx, BrepShell *out,
                                     const BrepShell *src, const FfEdgeInfo *e, double r) {
    /* Right-handed orthonormal workplane (u_w, v_w, w_dir) at p0 with w_dir = e->dir */
    double u_w[3], v_w[3], w_d[3];
    memcpy(w_d, e->dir, 3u * sizeof(double));
    memcpy(u_w, e->t1, 3u * sizeof(double));
    ff_cross3(w_d, u_w, v_w);
    if (!ff_unit3(v_w, v_w)) return BREP_ERR_DEGENERATE;
    ff_cross3(v_w, w_d, u_w);
    ff_unit3(u_w, u_w);

    /* Ensure v_w points along the same side as e->t2 (project t1, t2 into (u_w, v_w)) */
    double t1_2[2] = { ff_dot3(e->t1, u_w), ff_dot3(e->t1, v_w) };
    double t2_2[2] = { ff_dot3(e->t2, u_w), ff_dot3(e->t2, v_w) };
    double n1_2[2] = { ff_dot3(e->n1, u_w), ff_dot3(e->n1, v_w) };
    double n2_2[2] = { ff_dot3(e->n2, u_w), ff_dot3(e->n2, v_w) };

    /* Exact rolling-ball center C in 2D:
     *   Convex edge: C satisfies C . n1 = -r and C . n2 = -r (inside solid wedge!)
     *   Concave edge: C satisfies C . n1 = +r and C . n2 = +r (inside void wedge!) */
    double rhs = e->is_convex ? -r : r;
    double det = n1_2[0] * n2_2[1] - n1_2[1] * n2_2[0];
    if (fabs(det) < 1e-8) return BREP_ERR_DEGENERATE;
    double cu = ( rhs * n2_2[1] - n1_2[1] * rhs) / det;
    double cv = (n1_2[0] * rhs -  rhs * n2_2[0]) / det;
    /* Contact points on F1 and F2 */
    double p1u = cu - rhs * n1_2[0], p1v = cv - rhs * n1_2[1];
    double p2u = cu - rhs * n2_2[0], p2v = cv - rhs * n2_2[1];
    double s1 = p1u * t1_2[0] + p1v * t1_2[1];
    double s2 = p2u * t2_2[0] + p2v * t2_2[1];
    if (s1 <= 1e-7 || s2 <= 1e-7 || s1 >= e->max_d1 - 1e-5 || s2 >= e->max_d2 - 1e-5) {
        return BREP_ERR_DEGENERATE;
    }

    /* P1-9: Clearance-bounded outward reach `ext` for convex fillet cutter (5-seg perpendicular-exit
     * profile eliminates grazing angles at T1/T2 while NEVER chopping nearby walls across narrow gaps!) */
    double ext = 0.0;
    if (e->is_convex) {
        double want_ext = fmin(0.5, 0.25 * r);
        double out_d[3] = { -(e->t1[0] + e->t2[0]), -(e->t1[1] + e->t2[1]), -(e->t1[2] + e->t2[2]) };
        double nt1[3] = { -e->t1[0], -e->t1[1], -e->t1[2] };
        double nt2[3] = { -e->t2[0], -e->t2[1], -e->t2[2] };
        double pm[3] = { 0.5 * (e->p0[0] + e->p1[0]), 0.5 * (e->p0[1] + e->p1[1]), 0.5 * (e->p0[2] + e->p1[2]) };
        if (ff_unit3(out_d, out_d)) {
            double c0 = ff_safe_tool_ext(ctx, src, e->p0, out_d, want_ext);
            double cm = ff_safe_tool_ext(ctx, src, pm,    out_d, want_ext);
            double c1 = ff_safe_tool_ext(ctx, src, e->p1, out_d, want_ext);
            double g1 = fmin(ff_ray_clearance_shell(src, e->p0, nt1, want_ext * 4.0),
                             ff_ray_clearance_shell(src, pm,    nt1, want_ext * 4.0));
            double g2 = fmin(ff_ray_clearance_shell(src, e->p0, nt2, want_ext * 4.0),
                             ff_ray_clearance_shell(src, pm,    nt2, want_ext * 4.0));
            ext = fmin(fmin(c0, fmin(cm, c1)), 0.25 * fmin(g1, g2));
        }
    }

    /* Orient arc (P1 -> P2) so the closed cutter loop is strictly CCW in (u_w, v_w)! */
    double ku = e->is_convex ? (-ext * (t1_2[0] + t2_2[0])) : 0.0;
    double kv = e->is_convex ? (-ext * (t1_2[1] + t2_2[1])) : 0.0;
    double tri_area = (p2u - p1u) * (kv - p1v) - (p2v - p1v) * (ku - p1u);
    double a1 = atan2(p1v - cv, p1u - cu);
    double a2 = atan2(p2v - cv, p2u - cu);
    double da = a2 - a1;
    while (da >  BREP_FF_PI) da -= 2.0 * BREP_FF_PI;
    while (da < -BREP_FF_PI) da += 2.0 * BREP_FF_PI;
    bool arc_ccw_12 = (da > 0.0);

    bool use_12 = (tri_area > 0.0);
    double s_u0 = use_12 ? p1u : p2u, s_v0 = use_12 ? p1v : p2v;
    double s_u1 = use_12 ? p2u : p1u, s_v1 = use_12 ? p2v : p1v;
    bool arc_ccw = use_12 ? arc_ccw_12 : !arc_ccw_12;

    BrepProfSeg2D segs[5];
    for (int k = 0; k < 5; k++) brep_prof_seg_init(&segs[k]);
    bool snap_ok = brep_prof_snap_arc_f64(&segs[0], s_u0, s_v0, s_u1, s_v1, cu, cv, arc_ccw, 100ULL, 1000000LL, 1e-9);
    u32 n_segs = 3u;
    if (e->is_convex && ext > 1e-5) {
        /* 5-segment perpendicular-exit cutter: ARC(s0->s1) -> q_end -> K -> q_start -> s0! */
        double n_end[2]   = { use_12 ? n2_2[0] : n1_2[0], use_12 ? n2_2[1] : n1_2[1] };
        double n_start[2] = { use_12 ? n1_2[0] : n2_2[0], use_12 ? n1_2[1] : n2_2[1] };
        double qeu = s_u1 + ext * n_end[0],   qev = s_v1 + ext * n_end[1];
        double qsu = s_u0 + ext * n_start[0], qsv = s_v0 + ext * n_start[1];
        BrepBigRat rqe_u, rqe_v, rk_u, rk_v, rqs_u, rqs_v;
        br_init(&rqe_u); br_init(&rqe_v); br_init(&rk_u); br_init(&rk_v); br_init(&rqs_u); br_init(&rqs_v);
        ff_br_snap(&rqe_u, qeu, 100000LL); ff_br_snap(&rqe_v, qev, 100000LL);
        ff_br_snap(&rk_u,  ku,  100000LL); ff_br_snap(&rk_v,  kv,  100000LL);
        ff_br_snap(&rqs_u, qsu, 100000LL); ff_br_snap(&rqs_v, qsv, 100000LL);
        brep_prof_seg_set_line_rat(&segs[1], &segs[0].u1, &segs[0].v1, &rqe_u, &rqe_v, 101ULL);
        brep_prof_seg_set_line_rat(&segs[2], &rqe_u, &rqe_v, &rk_u,  &rk_v,  102ULL);
        brep_prof_seg_set_line_rat(&segs[3], &rk_u,  &rk_v,  &rqs_u, &rqs_v, 103ULL);
        brep_prof_seg_set_line_rat(&segs[4], &rqs_u, &rqs_v, &segs[0].u0, &segs[0].v0, 104ULL);
        br_clear(&rqe_u); br_clear(&rqe_v); br_clear(&rk_u); br_clear(&rk_v); br_clear(&rqs_u); br_clear(&rqs_v);
        n_segs = 5u;
    } else {
        BrepBigRat rku, rkv;
        br_init(&rku); br_init(&rkv);
        ff_br_snap(&rku, ku, 100000LL); ff_br_snap(&rkv, kv, 100000LL);
        brep_prof_seg_set_line_rat(&segs[1], &segs[0].u1, &segs[0].v1, &rku, &rkv, 101ULL);
        brep_prof_seg_set_line_rat(&segs[2], &rku, &rkv, &segs[0].u0, &segs[0].v0, 102ULL);
        br_clear(&rku); br_clear(&rkv);
        n_segs = 3u;
    }

    double pad0 = 0.0, pad1 = 0.0;
    if (e->is_convex) {
        double max_pad = fmin(0.5, 0.25 * r);
        double neg_dir[3] = { -e->dir[0], -e->dir[1], -e->dir[2] };
        double pr0[3], pr1[3];
        for (int c = 0; c < 3; c++) {
            pr0[c] = e->p0[c] + 0.25 * s1 * e->t1[c] + 0.25 * s2 * e->t2[c];
            pr1[c] = e->p1[c] + 0.25 * s1 * e->t1[c] + 0.25 * s2 * e->t2[c];
        }
        pad0 = fmin(ff_safe_tool_ext(ctx, src, e->p0, neg_dir, max_pad),
                    ff_safe_tool_ext(ctx, src, pr0,   neg_dir, max_pad));
        pad1 = fmin(ff_safe_tool_ext(ctx, src, e->p1, e->dir, max_pad),
                    ff_safe_tool_ext(ctx, src, pr1,   e->dir, max_pad));
    }

    BrepProfLoop2D lp;
    brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
    lp.n_segs = n_segs; lp.segs = segs;

    BrepBigRat o[3], uq[3], vq[3], nq[3], tb[3], tt[3];
    for (int c = 0; c < 3; c++) {
        br_init(&o[c]); br_init(&uq[c]); br_init(&vq[c]); br_init(&nq[c]); br_init(&tb[c]); br_init(&tt[c]);
        ff_br_snap(&o[c], e->p0[c], 100000LL);
        ff_br_snap(&uq[c], u_w[c], 100000LL);
        ff_br_snap(&vq[c], v_w[c], 100000LL);
        ff_br_snap(&nq[c], w_d[c], 100000LL);
        ff_br_snap(&tb[c], -pad0 * w_d[c], 100000LL);
        ff_br_snap(&tt[c], (e->len + pad1) * w_d[c], 100000LL);
    }
    u64 rc = snap_ok
             ? brep_make_extrude_profile_rat(out, o, uq, vq, nq, tb, tt, &lp, 1u, 105ULL, 106ULL, 0u, 1u)
             : BREP_ERR_DEGENERATE;
    brep_prof_loop_clear(&lp);
    for (int k = 0; k < 5; k++) brep_prof_seg_clear(&segs[k]);
    for (int c = 0; c < 3; c++) {
        br_clear(&o[c]); br_clear(&uq[c]); br_clear(&vq[c]); br_clear(&nq[c]); br_clear(&tb[c]); br_clear(&tt[c]);
    }
    return rc;
}

u64 brep_fillet_edges(BrepCtx *ctx,
                      BrepShell *out,
                      const BrepShell *src,
                      const BrepFfEdgeSel *edges,
                      u32 n_edges,
                      double radius,
                      BrepFfReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!ctx || !out || !src || !edges || n_edges == 0u || !isfinite(radius) || radius <= 1e-7) {
        if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "invalid fillet parameters"); }
        return BREP_ERR_DEGENERATE;
    }

    FfEdgeInfo *einfos = (FfEdgeInfo *)ff_xcalloc(n_edges, sizeof(FfEdgeInfo));
    u32 n_uniq = 0u;
    for (u32 i = 0; i < n_edges; i++) {
        u32 te_idx = UINT32_MAX;
        if (!ff_match_edge_sel(src, &edges[i], &te_idx)) {
            free(einfos);
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "selected edge %u not found", i); }
            return BREP_ERR_DEGENERATE;
        }
        bool dup = false;
        for (u32 j = 0; j < n_uniq; j++) if (einfos[j].te_idx == te_idx) { dup = true; break; }
        if (dup) continue;
        if (!ff_extract_edge_info(src, te_idx, &einfos[n_uniq])) {
            free(einfos);
            if (rep) { rep->status = BREP_ERR_UNSUPPORTED; snprintf(rep->detail, sizeof(rep->detail), "edge %u is not a sharp planar edge", i); }
            return BREP_ERR_UNSUPPORTED;
        }
        if (radius >= einfos[n_uniq].max_d1 - 1e-5 || radius >= einfos[n_uniq].max_d2 - 1e-5) {
            free(einfos);
            if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "fillet radius exceeds adjacent face extent"); }
            return BREP_ERR_DEGENERATE;
        }
        n_uniq++;
    }
    /* P2-4: Opposing parallel filleted edges on the same face guard (2*r >= gap -> fail closed!) */
    for (u32 i = 0; i < n_uniq; i++) {
        for (u32 j = i + 1u; j < n_uniq; j++) {
            u32 shared_f = UINT32_MAX;
            double ti[3], tj[3];
            if (einfos[i].fa == einfos[j].fa)      { shared_f = einfos[i].fa; memcpy(ti, einfos[i].t1, 24); memcpy(tj, einfos[j].t1, 24); }
            else if (einfos[i].fa == einfos[j].fb) { shared_f = einfos[i].fa; memcpy(ti, einfos[i].t1, 24); memcpy(tj, einfos[j].t2, 24); }
            else if (einfos[i].fb == einfos[j].fa) { shared_f = einfos[i].fb; memcpy(ti, einfos[i].t2, 24); memcpy(tj, einfos[j].t1, 24); }
            else if (einfos[i].fb == einfos[j].fb) { shared_f = einfos[i].fb; memcpy(ti, einfos[i].t2, 24); memcpy(tj, einfos[j].t2, 24); }
            if (shared_f != UINT32_MAX && ff_dot3(ti, tj) < -0.999) {
                double dp[3] = { einfos[j].p0[0]-einfos[i].p0[0], einfos[j].p0[1]-einfos[i].p0[1], einfos[j].p0[2]-einfos[i].p0[2] };
                double gap = ff_dot3(dp, ti);
                if (2.0 * radius >= gap - 1e-5) {
                    free(einfos);
                    if (rep) { rep->status = BREP_ERR_DEGENERATE; snprintf(rep->detail, sizeof(rep->detail), "opposing fillets consume shared face"); }
                    return BREP_ERR_DEGENERATE;
                }
            }
        }
    }

    BrepBigRat r_rat; br_init(&r_rat); ff_br_snap(&r_rat, radius, 100000LL);
    u32 n_cert = 0u;

    /* Fast Path A: Exact 3-edge orthogonal convex corner spherical blend (Box INTERSECT shifted RoundedBox)! */
    BrepBigRat blo[3], bhi[3];
    for (int c = 0; c < 3; c++) { br_init(&blo[c]); br_init(&bhi[c]); }
    bool is_box = ff_detect_axis_box_rat(src, blo, bhi);

    if (is_box && n_uniq == 12u) {
        /* All 12 edges of an axis-aligned box -> exact brep_minkowski_open_rat! */
        BrepMinkowskiReport mrep; memset(&mrep, 0, sizeof(mrep));
        u64 rc = brep_minkowski_open_rat(ctx, out, src, r_rat, &mrep);
        br_clear(&r_rat);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        free(einfos);
        if (rc != BREP_OK) return rc;
        return ff_verify_shell_into_report(ctx, out, mrep.n_cert_passed, rep);
    }

    if (is_box && n_uniq == 3u) {
        /* Check if all 3 selected edges meet at a single box corner V! */
        u32 common_v = UINT32_MAX;
        for (u32 v = 0; v < src->n_gverts; v++) {
            u32 cnt = 0u;
            for (u32 i = 0; i < 3u; i++) if (einfos[i].v0 == v || einfos[i].v1 == v) cnt++;
            if (cnt == 3u) { common_v = v; break; }
        }
        if (common_v != UINT32_MAX) {
            double V[3] = { src->gverts[common_v].dx, src->gverts[common_v].dy, src->gverts[common_v].dz };
            double box_lo[3] = { br_to_double(&blo[0]), br_to_double(&blo[1]), br_to_double(&blo[2]) };
            double box_hi[3] = { br_to_double(&bhi[0]), br_to_double(&bhi[1]), br_to_double(&bhi[2]) };
            bool r_ok = true;
            for (int c = 0; c < 3; c++) if (radius >= (box_hi[c] - box_lo[c]) - 1e-5) r_ok = false;
            if (r_ok) {
                /* Shift the 3 opposite box faces outward so ONLY corner V and its 3 edges are rounded! */
                BrepBigRat rlo[3], rhi[3], pad;
                br_init(&pad); br_set_i64(&pad, 4, 1);
                for (int c = 0; c < 3; c++) {
                    br_init(&rlo[c]); br_init(&rhi[c]);
                    bool v_is_hi = (fabs(V[c] - box_hi[c]) < fabs(V[c] - box_lo[c]));
                    if (v_is_hi) {
                        br_sub(&rlo[c], &blo[c], &pad);
                        br_sub(&rhi[c], &bhi[c], &r_rat);
                    } else {
                        br_add(&rlo[c], &blo[c], &r_rat);
                        br_add(&rhi[c], &bhi[c], &pad);
                    }
                }
                BrepShell rb; memset(&rb, 0, sizeof(rb));
                u64 rc = brep_minkowski_make_rounded_box_rat(&rb, rlo[0], rlo[1], rlo[2],
                                                             rhi[0], rhi[1], rhi[2], r_rat);
                br_clear(&pad);
                for (int c = 0; c < 3; c++) { br_clear(&rlo[c]); br_clear(&rhi[c]); br_clear(&blo[c]); br_clear(&bhi[c]); }
                br_clear(&r_rat);
                free(einfos);
                if (rc != BREP_OK) { brep_shell_free(&rb); return rc; }
                BrepShell res; memset(&res, 0, sizeof(res));
                rc = ff_certified_bool(ctx, &res, src, &rb, BREP_OP_INTERSECTION, &n_cert);
                brep_shell_free(&rb);
                if (rc != BREP_OK) return rc;
                u64 vrc = ff_verify_shell_into_report(ctx, &res, n_cert, rep);
                if (vrc != BREP_OK) { brep_shell_free(&res); return vrc; }
                *out = res;
                return BREP_OK;
            }
        }
    }
    for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
    br_clear(&r_rat);

    /* General Path B: Per-edge exact cylindrical rolling-ball fillet via brep_profiles + certified Booleans! */
    BrepShell acc;
    u64 rc = ff_shell_clone(&acc, src);
    if (rc != BREP_OK) { free(einfos); return rc; }

    for (u32 i = 0; i < n_uniq && rc == BREP_OK; i++) {
        BrepShell tool; memset(&tool, 0, sizeof(tool));
        rc = ff_build_edge_fillet_tool(ctx, &tool, src, &einfos[i], radius);
        if (rc != BREP_OK) break;
        BrepShell next;
        u64 op = einfos[i].is_convex ? BREP_OP_DIFFERENCE : BREP_OP_UNION;
        rc = ff_certified_bool(ctx, &next, &acc, &tool, op, &n_cert);
        brep_shell_free(&tool);
        if (rc == BREP_OK) { brep_shell_free(&acc); acc = next; }
    }
    free(einfos);

    if (rc != BREP_OK || acc.n_faces == 0u) {
        brep_shell_free(&acc);
        if (rep && rep->status == 0ULL) rep->status = rc ? rc : BREP_ERR_DEGENERATE;
        return rc ? rc : BREP_ERR_DEGENERATE;
    }
    u64 vrc = ff_verify_shell_into_report(ctx, &acc, n_cert, rep);
    if (vrc != BREP_OK) { brep_shell_free(&acc); return vrc; }
    *out = acc;
    return BREP_OK;
}

/* ============================================================================
 * 4. Op 2b: `brep_fillet_nonconvex_notch` (Production Pure-C11 Track-6 M14d!)
 *    Maximal-box overlapping cover closing:
 *      Close(A, r) = B_outer \ union_i Open(P_i^max, r)
 * ============================================================================ */

static bool ff_box_fits_in_container(BrepCtx *ctx, const BrepShell *container,
                                     const BrepBigRat lo[3], const BrepBigRat hi[3]) {
    BrepShell cand; memset(&cand, 0, sizeof(cand));
    if (brep_make_box_rat(&cand, lo[0], lo[1], lo[2], hi[0], hi[1], hi[2]) != BREP_OK) {
        brep_shell_free(&cand);
        return false;
    }
    BrepShell diff; memset(&diff, 0, sizeof(diff));
    BrepBoolWitness w; brep_witness_init(&w);
    u64 rc = brep_boolean_exec(ctx, &diff, &w, &cand, container, BREP_OP_DIFFERENCE);
    brep_witness_free(&w);
    brep_shell_free(&cand);
    bool ok = (rc == BREP_OK && diff.n_faces == 0u);
    brep_shell_free(&diff);
    return ok;
}

u64 brep_fillet_nonconvex_notch(BrepCtx *ctx,
                                BrepShell *out,
                                const BrepShell *src,
                                double radius,
                                BrepFfReport *rep) {
    if (out) memset(out, 0, sizeof(*out));
    if (rep) memset(rep, 0, sizeof(*rep));
    if (!ctx || !out || !src || !isfinite(radius) || radius <= 1e-7) return BREP_ERR_DEGENERATE;

    BrepBigRat r_rat, blo[3], bhi[3];
    br_init(&r_rat); ff_br_snap(&r_rat, radius, 100000LL);
    for (int c = 0; c < 3; c++) { br_init(&blo[c]); br_init(&bhi[c]); }
    if (!ff_shell_bbox_rat(src, blo, bhi)) {
        br_clear(&r_rat); for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return BREP_ERR_UNSUPPORTED;
    }

    BrepShell b_outer; memset(&b_outer, 0, sizeof(b_outer));
    u64 rc = brep_make_box_rat(&b_outer, blo[0], blo[1], blo[2], bhi[0], bhi[1], bhi[2]);
    if (rc != BREP_OK) {
        brep_shell_free(&b_outer); br_clear(&r_rat);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc;
    }

    u32 n_cert = 0u;
    BrepShell notch; memset(&notch, 0, sizeof(notch));
    rc = ff_certified_bool(ctx, &notch, &b_outer, src, BREP_OP_DIFFERENCE, &n_cert);
    if (rc != BREP_OK || notch.n_faces == 0u) {
        brep_shell_free(&notch); brep_shell_free(&b_outer); br_clear(&r_rat);
        for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return (rc == BREP_OK) ? ff_shell_clone(out, src) : rc;
    }

    BrepShell *nparts = NULL;
    u32 n_nparts = 0u;
    rc = brep_minkowski_decompose_convex(ctx, &notch, &nparts, &n_nparts);
    brep_shell_free(&notch);
    if (rc != BREP_OK || n_nparts == 0u) {
        brep_shell_free(&b_outer); brep_minkowski_free_parts(nparts, n_nparts);
        br_clear(&r_rat); for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }
        return rc ? rc : BREP_ERR_DEGENERATE;
    }

    typedef struct { BrepBigRat lo[3], hi[3]; } BoxR;
    BoxR *ext = (BoxR *)ff_xcalloc(n_nparts, sizeof(BoxR));
    BrepBigRat margin, two;
    br_init(&margin); br_init(&two); br_set_i64(&two, 2, 1);
    br_mul(&margin, &two, &r_rat); br_add(&margin, &margin, &two);

    bool all_boxes = true;
    for (u32 i = 0; i < n_nparts; i++) {
        for (int c = 0; c < 3; c++) { br_init(&ext[i].lo[c]); br_init(&ext[i].hi[c]); }
        if (!ff_detect_axis_box_rat(&nparts[i], ext[i].lo, ext[i].hi)) {
            all_boxes = false;
        } else {
            for (int c = 0; c < 3; c++) {
                if (br_cmp(&ext[i].lo[c], &blo[c]) == 0) br_sub(&ext[i].lo[c], &ext[i].lo[c], &margin);
                if (br_cmp(&ext[i].hi[c], &bhi[c]) == 0) br_add(&ext[i].hi[c], &ext[i].hi[c], &margin);
            }
        }
    }
    brep_minkowski_free_parts(nparts, n_nparts);
    br_clear(&margin); br_clear(&two);
    for (int c = 0; c < 3; c++) { br_clear(&blo[c]); br_clear(&bhi[c]); }

    if (!all_boxes) {
        for (u32 i = 0; i < n_nparts; i++) for (int c = 0; c < 3; c++) { br_clear(&ext[i].lo[c]); br_clear(&ext[i].hi[c]); }
        free(ext); brep_shell_free(&b_outer); br_clear(&r_rat);
        return BREP_ERR_UNSUPPORTED;
    }

    /* Union all extended notch boxes -> n_ext */
    BrepShell n_ext; memset(&n_ext, 0, sizeof(n_ext));
    bool have_next = false;
    for (u32 i = 0; i < n_nparts && rc == BREP_OK; i++) {
        BrepShell bi; memset(&bi, 0, sizeof(bi));
        rc = brep_make_box_rat(&bi, ext[i].lo[0], ext[i].lo[1], ext[i].lo[2],
                               ext[i].hi[0], ext[i].hi[1], ext[i].hi[2]);
        if (rc != BREP_OK) { brep_shell_free(&bi); break; }
        if (!have_next) { n_ext = bi; have_next = true; }
        else {
            BrepShell tmp;
            rc = ff_certified_bool(ctx, &tmp, &n_ext, &bi, BREP_OP_UNION, &n_cert);
            brep_shell_free(&n_ext); brep_shell_free(&bi);
            have_next = (rc == BREP_OK);
            if (rc == BREP_OK) n_ext = tmp;
        }
    }

    /* Collect sorted unique candidate axis coords */
    BrepBigRat *cands[3];
    u32 n_cands[3] = { 0u, 0u, 0u };
    for (int c = 0; c < 3; c++) {
        cands[c] = (BrepBigRat *)ff_xcalloc(2u * n_nparts, sizeof(BrepBigRat));
        u32 raw_n = 0u;
        for (u32 i = 0; i < n_nparts; i++) {
            br_init(&cands[c][raw_n]); br_copy(&cands[c][raw_n++], &ext[i].lo[c]);
            br_init(&cands[c][raw_n]); br_copy(&cands[c][raw_n++], &ext[i].hi[c]);
        }
        /* Insertion sort */
        for (u32 a = 1u; a < raw_n; a++) {
            BrepBigRat key; br_init(&key); br_copy(&key, &cands[c][a]);
            u32 b = a;
            while (b > 0u && br_cmp(&cands[c][b - 1u], &key) > 0) {
                br_copy(&cands[c][b], &cands[c][b - 1u]);
                b--;
            }
            br_copy(&cands[c][b], &key);
            br_clear(&key);
        }
        u32 u = 0u;
        for (u32 a = 0; a < raw_n; a++) {
            if (u == 0u || br_cmp(&cands[c][a], &cands[c][u - 1u]) != 0) {
                if (u != a) br_copy(&cands[c][u], &cands[c][a]);
                u++;
            }
        }
        for (u32 a = u; a < raw_n; a++) br_clear(&cands[c][a]);
        n_cands[c] = u;
    }

    /* Maximize each piece inside n_ext & deduplicate contained boxes */
    BoxR *maxb = (BoxR *)ff_xcalloc(n_nparts, sizeof(BoxR));
    u32 n_maxb = 0u;
    for (u32 i = 0; i < n_nparts && rc == BREP_OK && have_next; i++) {
        BoxR cur;
        for (int c = 0; c < 3; c++) {
            br_init(&cur.lo[c]); br_copy(&cur.lo[c], &ext[i].lo[c]);
            br_init(&cur.hi[c]); br_copy(&cur.hi[c], &ext[i].hi[c]);
        }
        for (int c = 0; c < 3; c++) {
            for (u32 k = 0; k < n_cands[c]; k++) {
                if (br_cmp(&cands[c][k], &cur.lo[c]) >= 0) break;
                BrepBigRat sv; br_init(&sv); br_copy(&sv, &cur.lo[c]);
                br_copy(&cur.lo[c], &cands[c][k]);
                if (ff_box_fits_in_container(ctx, &n_ext, cur.lo, cur.hi)) { br_clear(&sv); break; }
                br_copy(&cur.lo[c], &sv); br_clear(&sv);
            }
            for (int k = (int)n_cands[c] - 1; k >= 0; k--) {
                if (br_cmp(&cands[c][k], &cur.hi[c]) <= 0) break;
                BrepBigRat sv; br_init(&sv); br_copy(&sv, &cur.hi[c]);
                br_copy(&cur.hi[c], &cands[c][k]);
                if (ff_box_fits_in_container(ctx, &n_ext, cur.lo, cur.hi)) { br_clear(&sv); break; }
                br_copy(&cur.hi[c], &sv); br_clear(&sv);
            }
        }
        bool contained = false;
        for (u32 j = 0; j < n_maxb; j++) {
            bool sub = true;
            for (int c = 0; c < 3; c++) {
                if (br_cmp(&cur.lo[c], &maxb[j].lo[c]) < 0 || br_cmp(&cur.hi[c], &maxb[j].hi[c]) > 0) {
                    sub = false; break;
                }
            }
            if (sub) { contained = true; break; }
        }
        if (!contained) {
            maxb[n_maxb++] = cur;
        } else {
            for (int c = 0; c < 3; c++) { br_clear(&cur.lo[c]); br_clear(&cur.hi[c]); }
        }
    }
    if (have_next) brep_shell_free(&n_ext);
    for (int c = 0; c < 3; c++) { for (u32 k = 0; k < n_cands[c]; k++) br_clear(&cands[c][k]); free(cands[c]); }
    for (u32 i = 0; i < n_nparts; i++) for (int c = 0; c < 3; c++) { br_clear(&ext[i].lo[c]); br_clear(&ext[i].hi[c]); }
    free(ext);

    /* Subtract Open(P_i^max, r_rat) from b_outer */
    BrepShell acc = b_outer;
    bool have_acc = true;
    for (u32 i = 0; i < n_maxb && rc == BREP_OK; i++) {
        BrepBigRat ilo[3], ihi[3];
        bool non_empty = true;
        for (int c = 0; c < 3; c++) {
            br_init(&ilo[c]); br_init(&ihi[c]);
            br_add(&ilo[c], &maxb[i].lo[c], &r_rat);
            br_sub(&ihi[c], &maxb[i].hi[c], &r_rat);
            if (br_cmp(&ilo[c], &ihi[c]) >= 0) non_empty = false;
        }
        if (non_empty) {
            BrepShell open_ni; memset(&open_ni, 0, sizeof(open_ni));
            rc = brep_minkowski_make_rounded_box_rat(&open_ni, ilo[0], ilo[1], ilo[2],
                                                     ihi[0], ihi[1], ihi[2], r_rat);
            if (rc == BREP_OK) {
                BrepShell next_acc;
                rc = ff_certified_bool(ctx, &next_acc, &acc, &open_ni, BREP_OP_DIFFERENCE, &n_cert);
                brep_shell_free(&acc); brep_shell_free(&open_ni);
                have_acc = (rc == BREP_OK);
                if (rc == BREP_OK) acc = next_acc;
            }
        }
        for (int c = 0; c < 3; c++) { br_clear(&ilo[c]); br_clear(&ihi[c]); }
    }
    for (u32 i = 0; i < n_maxb; i++) for (int c = 0; c < 3; c++) { br_clear(&maxb[i].lo[c]); br_clear(&maxb[i].hi[c]); }
    free(maxb);
    br_clear(&r_rat);

    if (rc != BREP_OK || !have_acc) {
        if (have_acc) brep_shell_free(&acc);
        return rc ? rc : BREP_ERR_DEGENERATE;
    }
    u64 vrc = ff_verify_shell_into_report(ctx, &acc, n_cert, rep);
    if (vrc != BREP_OK) { brep_shell_free(&acc); return vrc; }
    *out = acc;
    return BREP_OK;
}
