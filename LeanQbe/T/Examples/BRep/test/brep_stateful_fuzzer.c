/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stateful Degeneracy-Biased CSG + Float-Sketch Fuzzer for LeanQbe B-Rep.
 *
 * Generates deterministic multi-step (2-6 op) Boolean, profile/arc/revolve,
 * mirror/polar-array/transform, and Minkowski chains specifically biased toward
 * CAD degeneracies:
 *   - Coplanar face-face overlaps & shared recesses (box, cyl, cone, wedge)
 *   - Coaxial & internally/externally tangent quadrics (r_cone == r_cyl, etc.)
 *   - Thin slits & narrow gaps (1e-1 down to 1e-5 mm) across 0/90/180/270 seams
 *   - Non-90 deg circular profile arcs (15..345 deg) & partial revolves +
 *     float-sketch snapping + Householder mirrors (det=-1) + cyclotomic arrays
 *   - Cross-field joins (Q, Q(sqrt2), Q(sqrt3), Q(sqrt2,sqrt3), deg-4 PRIMITIVE)
 *
 * Runs live verified x86-64 brep_cert_check, leanqbe_brep_check_sheet_topo,
 * brep_x64_verify_mesh_out_watertight, positive & monotonic volume checks,
 * Moller-Trumbore self-intersection checks, and AP214 STEP export for the
 * OCCT 7.9.2 / FreeCAD 1.1.3 differential oracle.
 */
#define _POSIX_C_SOURCE 200809L

#include "brep_stateful_fuzzer_ir.h"

/* ============================================================================
 * 5. Exact Oracle: x64 CertCheck + SheetTopo + MeshWatertight + Volume + MT
 * ============================================================================ */
static bool verify_sheet_topo_x64(BrepCtx *ctx, const BrepShell *sh, char *err, size_t esz) {
    if (sh->n_sheets == 0u) {
        if (sh->n_faces == 0u) return true;
        snprintf(err, esz, "sheet_topo fail: n_sheets=0 but n_faces=%u", sh->n_faces);
        return false;
    }
    for (u32 i = 0; i < sh->n_surfs; i++) {
        if (!sh->surfs[i].certified) {
            snprintf(err, esz, "surf %u (kind=%d) uncertified", i, (int)sh->surfs[i].kind);
            return false;
        }
    }
    for (u32 s = 0; s < sh->n_sheets; s++) {
        i32 chi = sh->sheets[s].euler_chi;
        if (chi > 2 || (chi & 1) != 0) {
            snprintf(err, esz, "sheet %u invalid Euler chi=%d", s, chi);
            return false;
        }
        u32 n_he_s = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;
        u32 *he_loc = (u32 *)malloc((sh->n_hes ? sh->n_hes : 1u) * sizeof(u32));
        u32 *tv_loc = (u32 *)malloc((sh->n_tverts ? sh->n_tverts : 1u) * sizeof(u32));
        u32 *te_loc = (u32 *)malloc((sh->n_tedges ? sh->n_tedges : 1u) * sizeof(u32));
        u32 *fa_loc = (u32 *)malloc((sh->n_faces ? sh->n_faces : 1u) * sizeof(u32));
        if (!he_loc || !tv_loc || !te_loc || !fa_loc) {
            free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
            snprintf(err, esz, "OOM in verify_sheet_topo_x64");
            return false;
        }
        for (u32 i = 0; i < sh->n_hes; i++) he_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_tverts; i++) tv_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_tedges; i++) te_loc[i] = UINT32_MAX;
        for (u32 i = 0; i < sh->n_faces; i++) fa_loc[i] = UINT32_MAX;

        for (u32 f = 0; f < sh->n_faces; f++) if (sh->faces[f].sheet_id == s) fa_loc[f] = l_fa++;
        for (u32 h = 0; h < sh->n_hes; h++) {
            u32 f = sh->hes[h].face_id;
            if (f < sh->n_faces && fa_loc[f] != UINT32_MAX) he_loc[h] = n_he_s++;
        }
        for (u32 v = 0; v < sh->n_tverts; v++) if (sh->tverts[v].sheet_id == s) tv_loc[v] = l_tv++;
        for (u32 e = 0; e < sh->n_tedges; e++) {
            u32 h0 = sh->tedges[e].he0;
            if (h0 < sh->n_hes && he_loc[h0] != UINT32_MAX) te_loc[e] = l_te++;
        }
        BrepX64HalfEdge *shes = (BrepX64HalfEdge *)calloc(n_he_s ? n_he_s : 1u, sizeof(BrepX64HalfEdge));
        if (!shes) {
            free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
            snprintf(err, esz, "OOM BrepX64HalfEdge");
            return false;
        }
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
        u64 rc = BREP_OK;
#ifdef BREP_LINK_VERIFIED_X64
        rc = leanqbe_brep_check_sheet_topo(
            shes, (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa, (u64)sh->sheets[s].n_hole_rings);
        brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
#else
        (void)ctx;
        if (n_he_s == 0u) rc = BREP_ERR_CERT_FAIL;
        for (u32 h = 0; h < n_he_s && rc == BREP_OK; h++) {
            if (shes[h].is_pole) continue;
            u32 tw = shes[h].twin;
            if (tw >= n_he_s || tw == h || shes[tw].twin != h) rc = BREP_ERR_CERT_FAIL;
        }
#endif
        free(shes); free(he_loc); free(tv_loc); free(te_loc); free(fa_loc);
        if (rc != BREP_OK) {
            snprintf(err, esz, "x64_sheet_topo fail on sheet %u (H=%u V=%u E=%u F=%u R=%u)",
                     s, n_he_s, l_tv, l_te, l_fa, sh->sheets[s].n_hole_rings);
            return false;
        }
    }
    return true;
}

static bool pt_same_mt(const double a[3], const double b[3]) {
    double dx = a[0] - b[0], dy = a[1] - b[1], dz = a[2] - b[2];
    return (dx * dx + dy * dy + dz * dz) < 1e-22;
}

static u32 count_mt_piercings_bounded(const BrepMeshOut *m, u32 max_tris) {
    u32 n = m->n_tris;
    if (n == 0u || n > max_tris) return 0u;
    typedef struct { double x0, x1, y0, y1, z0, z1; } Box;
    Box *boxes = (Box *)malloc((size_t)n * sizeof(Box));
    if (!boxes) return 0u;
    for (u32 i = 0; i < n; i++) {
        const BrepTri *t = &m->tris[i];
        double x0 = fmin(t->a[0], fmin(t->b[0], t->c[0]));
        double x1 = fmax(t->a[0], fmax(t->b[0], t->c[0]));
        double y0 = fmin(t->a[1], fmin(t->b[1], t->c[1]));
        double y1 = fmax(t->a[1], fmax(t->b[1], t->c[1]));
        double z0 = fmin(t->a[2], fmin(t->b[2], t->c[2]));
        double z1 = fmax(t->a[2], fmax(t->b[2], t->c[2]));
        boxes[i] = (Box){ x0 - 1e-9, x1 + 1e-9, y0 - 1e-9, y1 + 1e-9, z0 - 1e-9, z1 + 1e-9 };
    }
    u32 hits = 0u;
    for (u32 i = 0; i < n && hits == 0u; i++) {
        const Box bi = boxes[i];
        const BrepTri *ti = &m->tris[i];
        const double *v[3] = { ti->a, ti->b, ti->c };
        for (u32 j = 0; j < n && hits == 0u; j++) {
            if (i == j) continue;
            const Box bj = boxes[j];
            if (bi.x1 < bj.x0 || bj.x1 < bi.x0 ||
                bi.y1 < bj.y0 || bj.y1 < bi.y0 ||
                bi.z1 < bj.z0 || bj.z1 < bi.z0) continue;
            const BrepTri *tj = &m->tris[j];
            double e1[3] = { tj->b[0] - tj->a[0], tj->b[1] - tj->a[1], tj->b[2] - tj->a[2] };
            double e2[3] = { tj->c[0] - tj->a[0], tj->c[1] - tj->a[1], tj->c[2] - tj->a[2] };
            double e1m = sqrt(e1[0]*e1[0] + e1[1]*e1[1] + e1[2]*e1[2]);
            double e2m = sqrt(e2[0]*e2[0] + e2[1]*e2[1] + e2[2]*e2[2]);
            for (int e = 0; e < 3; e++) {
                const double *p0 = v[e], *p1 = v[(e + 1) % 3];
                if (pt_same_mt(p0, tj->a) || pt_same_mt(p0, tj->b) || pt_same_mt(p0, tj->c) ||
                    pt_same_mt(p1, tj->a) || pt_same_mt(p1, tj->b) || pt_same_mt(p1, tj->c)) continue;
                double dir[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };
                double dm = sqrt(dir[0]*dir[0] + dir[1]*dir[1] + dir[2]*dir[2]);
                double h[3] = {
                    dir[1]*e2[2] - dir[2]*e2[1],
                    dir[2]*e2[0] - dir[0]*e2[2],
                    dir[0]*e2[1] - dir[1]*e2[0]
                };
                double a = e1[0]*h[0] + e1[1]*h[1] + e1[2]*h[2];
                if (fabs(a) < 1e-11 * e1m * e2m * dm + 1e-16) continue;
                double f = 1.0 / a;
                double s[3] = { p0[0] - tj->a[0], p0[1] - tj->a[1], p0[2] - tj->a[2] };
                double u = f * (s[0]*h[0] + s[1]*h[1] + s[2]*h[2]);
                if (u <= 1e-9 || u >= 1.0 - 1e-9) continue;
                double q[3] = {
                    s[1]*e1[2] - s[2]*e1[1],
                    s[2]*e1[0] - s[0]*e1[2],
                    s[0]*e1[1] - s[1]*e1[0]
                };
                double vv = f * (dir[0]*q[0] + dir[1]*q[1] + dir[2]*q[2]);
                if (vv <= 1e-9 || u + vv >= 1.0 - 1e-9) continue;
                double t = f * (e2[0]*q[0] + e2[1]*q[1] + e2[2]*q[2]);
                if (t > 1e-9 && t < 1.0 - 1e-9) { hits++; break; }
            }
        }
    }
    free(boxes);
    return hits;
}

static bool shell_has_curved(const BrepShell *sh) {
    for (u32 i = 0; i < sh->n_surfs; i++) {
        if (sh->surfs[i].kind != BREP_SURF_PLANE) return true;
    }
    return false;
}

static u32 shell_surf_mask(const BrepShell *sh) {
    u32 m = 0u;
    for (u32 i = 0; i < sh->n_surfs; i++) {
        u32 k = (u32)sh->surfs[i].kind;
        if (k < 16u) m |= (1u << k);
    }
    return m;
}

static bool verify_shell_step(BrepCtx *ctx, const BrepShell *sh,
                              bool is_bool, const BrepBoolWitness *wit,
                              const BrepShell *shA, const BrepShell *shB,
                              OpKind op, double vol_a, double vol_b,
                              double *vol_sh_out, double *vol_m_out, u32 *n_tris_out,
                              char *err, size_t esz) {
    *vol_sh_out = 0.0;
    *vol_m_out = 0.0;
    *n_tris_out = 0u;

    if (is_bool && wit && shA && shB) {
        BrepCertReport rep;
        memset(&rep, 0, sizeof(rep));
        u64 crc = brep_cert_check(ctx, &rep, wit, sh, shA, shB);
        if (crc != BREP_OK ||
            !rep.cond1_uv_partition_ok || !rep.cond2_cross_disjoint_ok ||
            !rep.cond3_selection_bijection_ok || !rep.cond4_manifold_embedded_ok ||
            !rep.cond5_infinity_orient_ok) {
            snprintf(err, esz, "brep_cert_check rc=%s (%.180s)",
                     rc_name(crc), rep.fail_reason[0] ? rep.fail_reason : "cond_fail");
            return false;
        }
#ifdef BREP_LINK_VERIFIED_X64
        if (!rep.verified_x64_active) {
            snprintf(err, esz, "verified_x64_active=false");
            return false;
        }
#endif
    }

    char topo_err[200] = "";
    if (!verify_sheet_topo_x64(ctx, sh, topo_err, sizeof(topo_err))) {
        snprintf(err, esz, "%s", topo_err);
        return false;
    }

    double vsh = brep_shell_exact_volume(sh);
    *vol_sh_out = vsh;
    if (!isfinite(vsh)) {
        snprintf(err, esz, "exact_volume is non-finite");
        return false;
    }

    if (sh->n_faces == 0u) {
        if (sh->n_sheets != 0u || fabs(vsh) > 1e-9) {
            snprintf(err, esz, "empty faces but sheets=%u vol=%.6g", sh->n_sheets, vsh);
            return false;
        }
        bool forbid_empty =
            (op == OP_INIT) ||
            (op == OP_UNION && (vol_a > 0.0 || vol_b > 0.0)) ||
            (op == OP_MIRROR) || (op == OP_POLAR_ARRAY) ||
            (op == OP_LINEAR_ARRAY) || (op == OP_TRANSFORM) ||
            (op == OP_MINK_DILATE) || (op == OP_MINK_CLOSE);
        if (forbid_empty) {
            snprintf(err, esz, "unexpected empty output shell for %s (vol_a=%.4f vol_b=%.4f)",
                     op_name(op), vol_a, vol_b);
            return false;
        }
        if (is_bool && (op == OP_DIFF || op == OP_RDIFF) &&
            vol_a >= 0.0 && vol_b >= 0.0 && (vol_a > 0.0 || vol_b > 0.0)) {
            bool curved = shell_has_curved(sh) || (shA && shell_has_curved(shA)) || (shB && shell_has_curved(shB));
            double vtol = curved ? fmax(0.08 * (vol_a + vol_b), 1.0) : fmax(1e-3 * (vol_a + vol_b), 1e-2);
            double lo = (op == OP_DIFF)
                            ? (fmax(0.0, vol_a - vol_b) - vtol)
                            : (fmax(0.0, vol_b - vol_a) - vtol);
            if (0.0 < lo) {
                snprintf(err, esz, "%s empty output violates vol monotonicity: V=0.0000 < %.4f",
                         (op == OP_DIFF) ? "DIFF" : "RDIFF", lo);
                return false;
            }
        }
        return true;
    }

    if (vsh <= 0.0) {
        snprintf(err, esz, "non-positive exact_volume=%.6g (F=%u S=%u)", vsh, sh->n_faces, sh->n_sheets);
        return false;
    }

    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(ctx, &mesh, sh, 8u, 0ULL);
    if (mrc != BREP_OK || mesh.n_tris == 0u) {
        snprintf(err, esz, "brep_export_mesh failed rc=%s tris=%u", rc_name(mrc), mesh.n_tris);
        brep_mesh_free(&mesh);
        return false;
    }
    *n_tris_out = mesh.n_tris;

    u64 wrc = brep_x64_verify_mesh_out_watertight(ctx, &mesh);
    if (wrc != BREP_OK) {
        snprintf(err, esz, "x64_mesh_watertight failed rc=%s (F=%u T=%u)",
                 rc_name(wrc), sh->n_faces, mesh.n_tris);
        brep_mesh_free(&mesh);
        return false;
    }

    double vm = brep_mesh_signed_volume(&mesh);
    *vol_m_out = vm;
    if (!isfinite(vm) || vm <= 0.0) {
        snprintf(err, esz, "non-positive mesh_volume=%.6g (exact=%.6g)", vm, vsh);
        brep_mesh_free(&mesh);
        return false;
    }

    bool curved = shell_has_curved(sh) || (shA && shell_has_curved(shA)) || (shB && shell_has_curved(shB));
    double mv_tol = curved ? fmax(0.20 * fabs(vsh), 1.0) : fmax(0.01 * fabs(vsh), 1e-2);
    if (fabs(vm - vsh) > mv_tol) {
        snprintf(err, esz, "mesh/exact volume mismatch (mesh=%.4f exact=%.4f)", vm, vsh);
        brep_mesh_free(&mesh);
        return false;
    }

    /* Planar Moller-Trumbore self-intersection guard on compact meshes */
    if (!curved && mesh.n_tris <= 600u) {
        u32 hits = count_mt_piercings_bounded(&mesh, 600u);
        if (hits > 0u) {
            snprintf(err, esz, "planar Moller-Trumbore self-intersection (%u piercing(s))", hits);
            brep_mesh_free(&mesh);
            return false;
        }
    }
    brep_mesh_free(&mesh);

    /* Exact Boolean volume monotonicity inequalities */
    if (is_bool && vol_a > 0.0 && vol_b > 0.0) {
        double vtol = curved ? fmax(0.08 * (vol_a + vol_b), 1.0) : fmax(1e-3 * (vol_a + vol_b), 1e-2);
        if (op == OP_UNION) {
            double lo = fmax(vol_a, vol_b) - vtol;
            double hi = vol_a + vol_b + vtol;
            if (vsh < lo || vsh > hi) {
                snprintf(err, esz, "UNION vol monotonicity violation: V=%.4f not in [%.4f, %.4f]", vsh, lo, hi);
                return false;
            }
        } else if (op == OP_INTERSECT) {
            double hi = fmin(vol_a, vol_b) + vtol;
            if (vsh > hi) {
                snprintf(err, esz, "INTERSECT vol monotonicity violation: V=%.4f > min(%.4f,%.4f)", vsh, vol_a, vol_b);
                return false;
            }
        } else if (op == OP_DIFF) {
            double lo = fmax(0.0, vol_a - vol_b) - vtol;
            double hi = vol_a + vtol;
            if (vsh < lo || vsh > hi) {
                snprintf(err, esz, "DIFF vol monotonicity violation: V=%.4f not in [%.4f, %.4f]", vsh, lo, hi);
                return false;
            }
        } else if (op == OP_RDIFF) {
            double lo = fmax(0.0, vol_b - vol_a) - vtol;
            double hi = vol_b + vtol;
            if (vsh < lo || vsh > hi) {
                snprintf(err, esz, "RDIFF vol monotonicity violation: V=%.4f not in [%.4f, %.4f]", vsh, lo, hi);
                return false;
            }
        }
    }
    return true;
}

/* ============================================================================
 * 6. Degeneracy-Biased Stateful Program Generator
 * ============================================================================ */
typedef struct {
    i64 x0, x1, y0, y1, z0, z1;
    bool has_cyl;
    i64 cx, cy, cr;
    FieldTag cur_field;
} Landmarks;


static RatVal pick_thin_gap(Rng *rng) {
    static const i64 dens[5] = { 10, 100, 1000, 10000, 100000 };
    return rv_mk(1, dens[rng_u32(rng, 5u)]);
}

static void generate_program(u64 seed, u32 fixed_steps, FuzzProgram *prog) {
    memset(prog, 0, sizeof(*prog));
    prog->seed = seed;
    Rng rng = { seed ^ 0x243f6a8885a308d3ULL };
    (void)rng_next(&rng);

    u32 n_steps = (fixed_steps >= 2u && fixed_steps <= FUZZ_MAX_STEPS)
                      ? fixed_steps
                      : (2u + rng_u32(&rng, 5u)); /* 2..6 ops */
    prog->n_steps = n_steps;

    Landmarks lm;
    lm.x0 = -10; lm.x1 = 10; lm.y0 = -10; lm.y1 = 10; lm.z0 = 0; lm.z1 = 12;
    lm.has_cyl = false; lm.cx = 0; lm.cy = 0; lm.cr = 6;
    lm.cur_field = FT_Q;

    /* Step 0: Initial solid (diverse base across all surface & profile families) */
    FuzzStep *s0 = &prog->steps[0];
    s0->op = OP_INIT;
    s0->bias = BIAS_GENERAL_OVERLAP;
    init_shape_defaults(&s0->shape);
    for (int c = 0; c < 3; c++) { s0->p[c] = rv_mk(0, 1); s0->n[c] = rv_mk(c == 0 ? 1 : 0, 1); }
    s0->param = rv_mk(1, 1);

    u32 base_roll = rng_u32(&rng, 100u);
    if (base_roll < 32u) {
        s0->shape.kind = SHAPE_BOX;
        lm.x0 = rng_i64(&rng, -12, 0); lm.x1 = lm.x0 + rng_i64(&rng, 10, 22);
        lm.y0 = rng_i64(&rng, -12, 0); lm.y1 = lm.y0 + rng_i64(&rng, 10, 22);
        lm.z0 = rng_i64(&rng, -4, 0);  lm.z1 = lm.z0 + rng_i64(&rng, 8, 16);
        s0->shape.x0 = rv_mk(lm.x0, 1); s0->shape.y0 = rv_mk(lm.y0, 1); s0->shape.z0 = rv_mk(lm.z0, 1);
        s0->shape.x1 = rv_mk(lm.x1, 1); s0->shape.y1 = rv_mk(lm.y1, 1); s0->shape.z1 = rv_mk(lm.z1, 1);
        if (rng_u32(&rng, 5u) == 0u) {
            s0->shape.use_f64 = true;
            s0->shape.f64_eps = 1e-7 * (double)rng_i64(&rng, -5, 5);
            s0->bias = BIAS_FLOAT_SKETCH_SNAP;
        }
    } else if (base_roll < 48u) {
        s0->shape.kind = SHAPE_CYL;
        lm.cx = rng_i64(&rng, -2, 2); lm.cy = rng_i64(&rng, -2, 2);
        lm.cr = rng_i64(&rng, 5, 10); lm.z0 = 0; lm.z1 = rng_i64(&rng, 10, 18);
        lm.x0 = lm.cx - lm.cr; lm.x1 = lm.cx + lm.cr;
        lm.y0 = lm.cy - lm.cr; lm.y1 = lm.cy + lm.cr;
        lm.has_cyl = true;
        s0->shape.x0 = rv_mk(lm.cx, 1); s0->shape.y0 = rv_mk(lm.cy, 1);
        s0->shape.z0 = rv_mk(lm.z0, 1); s0->shape.z1 = rv_mk(lm.z1, 1);
        s0->shape.r0 = rv_mk(lm.cr, 1);
        if (rng_u32(&rng, 3u) == 0u) s0->shape.rot_deg15 = (i32)rng_i64(&rng, 1, 5);
    } else if (base_roll < 60u) {
        s0->shape.kind = SHAPE_CONE;
        lm.cx = 0; lm.cy = 0; lm.cr = rng_i64(&rng, 6, 10); lm.z0 = 0; lm.z1 = rng_i64(&rng, 12, 20);
        lm.x0 = -lm.cr; lm.x1 = lm.cr; lm.y0 = -lm.cr; lm.y1 = lm.cr; lm.has_cyl = true;
        s0->shape.x0 = rv_mk(0, 1); s0->shape.y0 = rv_mk(0, 1);
        s0->shape.z0 = rv_mk(lm.z0, 1); s0->shape.z1 = rv_mk(lm.z1, 1);
        s0->shape.r0 = rv_mk(lm.cr, 1);
        s0->shape.r1 = rv_mk(rng_u32(&rng, 2u) ? 0 : rng_i64(&rng, 2, lm.cr - 2), 1);
    } else if (base_roll < 70u) {
        s0->shape.kind = SHAPE_SPHERE;
        lm.cx = 0; lm.cy = 0; lm.cr = rng_i64(&rng, 6, 10);
        lm.x0 = -lm.cr; lm.x1 = lm.cr; lm.y0 = -lm.cr; lm.y1 = lm.cr;
        lm.z0 = -lm.cr; lm.z1 = lm.cr; lm.has_cyl = true;
        s0->shape.x0 = rv_mk(0, 1); s0->shape.y0 = rv_mk(0, 1); s0->shape.z0 = rv_mk(0, 1);
        s0->shape.r0 = rv_mk(lm.cr, 1);
    } else if (base_roll < 80u) {
        s0->shape.kind = SHAPE_PROFILE_ARC;
        s0->bias = BIAS_FLOAT_SKETCH_SNAP;
        s0->shape.subkind = (i32)rng_u32(&rng, 4u);
        lm.x0 = -8; lm.x1 = 8; lm.y0 = -8; lm.y1 = 8; lm.z0 = 0; lm.z1 = 8;
        s0->shape.x0 = rv_mk(lm.x0, 1); s0->shape.y0 = rv_mk(lm.y0, 1);
        s0->shape.x1 = rv_mk(lm.x1, 1); s0->shape.y1 = rv_mk(lm.y1, 1);
        s0->shape.z0 = rv_mk(lm.z0, 1); s0->shape.z1 = rv_mk(lm.z1, 1);
        s0->shape.r0 = rv_mk(rng_i64(&rng, 2, 5), 1);
        s0->shape.r1 = rv_mk(1, 2);
        s0->shape.arc_deg = (double)rng_i64(&rng, 15, 345);
        s0->shape.f64_eps = 1e-10 * (double)rng_i64(&rng, -9, 9);
        s0->shape.rot_deg15 = (i32)rng_u32(&rng, 8u);
    } else if (base_roll < 88u) {
        s0->shape.kind = SHAPE_REVOLVE;
        s0->bias = BIAS_FLOAT_SKETCH_SNAP;
        s0->shape.subkind = (i32)rng_u32(&rng, 4u);
        s0->shape.x0 = rv_mk(0, 1); s0->shape.y0 = rv_mk(0, 1); s0->shape.z0 = rv_mk(0, 1);
        s0->shape.r0 = rv_mk(rng_i64(&rng, 4, 6), 1);
        s0->shape.r1 = rv_mk(rng_i64(&rng, 1, 2), 1);
        s0->shape.arc_deg = (rng_u32(&rng, 3u) == 0u) ? 360.0 : (double)(15 * rng_i64(&rng, 1, 23));
        if (rng_u32(&rng, 2u) == 0u && s0->shape.arc_deg < 359.0) {
            s0->shape.arc_deg = (double)rng_i64(&rng, 20, 340); /* Cayley float-snapped angle! */
        }
        lm.x0 = -6; lm.x1 = 6; lm.y0 = -6; lm.y1 = 6; lm.z0 = 0; lm.z1 = 8;
        lm.has_cyl = true; lm.cx = 0; lm.cy = 0; lm.cr = 5;
    } else if (base_roll < 94u) {
        s0->shape.kind = SHAPE_WEDGE;
        s0->shape.subkind = (i32)rng_u32(&rng, 4u);
        lm.x0 = -8; lm.x1 = 8; lm.y0 = -8; lm.y1 = 8; lm.z0 = 0; lm.z1 = 10;
        s0->shape.x0 = rv_mk(lm.x0, 1); s0->shape.y0 = rv_mk(lm.y0, 1);
        s0->shape.x1 = rv_mk(lm.x1, 1); s0->shape.y1 = rv_mk(lm.y1, 1);
        s0->shape.z0 = rv_mk(lm.z0, 1); s0->shape.z1 = rv_mk(lm.z1, 1);
        s0->shape.r0 = rv_mk(8, 1);
        if (s0->shape.subkind == 3) {
            s0->shape.field = FT_PRIM5;
            s0->shape.x0 = rv_mk(0, 1); s0->shape.y0 = rv_mk(0, 1);
            s0->bias = BIAS_CROSS_FIELD_JOIN;
            lm.cur_field = FT_PRIM5;
        }
    } else {
        s0->shape.kind = rng_u32(&rng, 2u) ? SHAPE_ROUNDED_BOX : SHAPE_TORUS;
        s0->bias = BIAS_MINKOWSKI_OP;
        lm.x0 = -6; lm.x1 = 6; lm.y0 = -6; lm.y1 = 6; lm.z0 = -4; lm.z1 = 4;
        s0->shape.x0 = rv_mk(-5, 1); s0->shape.y0 = rv_mk(-5, 1); s0->shape.z0 = rv_mk(-3, 1);
        s0->shape.x1 = rv_mk(5, 1);  s0->shape.y1 = rv_mk(5, 1);  s0->shape.z1 = rv_mk(3, 1);
        s0->shape.r0 = rv_mk((s0->shape.kind == SHAPE_TORUS) ? 6 : 1, 1);
        s0->shape.r1 = rv_mk(2, 1);
        if (s0->shape.kind == SHAPE_TORUS) {
            s0->shape.x0 = rv_mk(0, 1); s0->shape.y0 = rv_mk(0, 1); s0->shape.z0 = rv_mk(0, 1);
        }
    }

    /* Steps 1..n_steps-1: Degeneracy-biased stateful mutations */
    for (u32 st = 1u; st < n_steps; st++) {
        FuzzStep *cur = &prog->steps[st];
        init_shape_defaults(&cur->shape);
        for (int c = 0; c < 3; c++) { cur->p[c] = rv_mk(0, 1); cur->n[c] = rv_mk(c == 0 ? 1 : 0, 1); }
        cur->param = rv_mk(1, 2);
        cur->count = 2u;

        u32 mode = rng_u32(&rng, 100u);
        if (mode < 22u) {
            /* 1. Coplanar face-face overlap / shared recess */
            cur->bias = BIAS_COPLANAR_FLUSH;
            u32 bop = rng_u32(&rng, 10u);
            cur->op = (bop < 5u) ? OP_DIFF : ((bop < 8u) ? OP_UNION : OP_INTERSECT);
            u32 sk = rng_u32(&rng, 5u);
            if (sk == 0u) {
                cur->shape.kind = SHAPE_BOX;
                i64 mx = (lm.x0 + lm.x1) / 2, my = (lm.y0 + lm.y1) / 2, mz = (lm.z0 + lm.z1) / 2;
                cur->shape.x0 = rv_mk(rng_u32(&rng, 2u) ? lm.x0 : mx, 1);
                cur->shape.x1 = rv_mk(rng_u32(&rng, 2u) ? lm.x1 : (lm.x1 + 4), 1);
                cur->shape.y0 = rv_mk(rng_u32(&rng, 2u) ? lm.y0 : my - 3, 1);
                cur->shape.y1 = rv_mk(rng_u32(&rng, 2u) ? lm.y1 : my + 3, 1);
                cur->shape.z0 = rv_mk(rng_u32(&rng, 2u) ? lm.z0 : mz, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1); /* flush top cap! */
            } else if (sk == 1u) {
                cur->shape.kind = SHAPE_CYL;
                cur->shape.x0 = rv_mk((lm.x0 + lm.x1) / 2 + rng_i64(&rng, -2, 2), 1);
                cur->shape.y0 = rv_mk((lm.y0 + lm.y1) / 2 + rng_i64(&rng, -2, 2), 1);
                cur->shape.z0 = rv_mk(rng_u32(&rng, 2u) ? lm.z0 : (lm.z0 + lm.z1) / 2, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1); /* flush cap! */
                cur->shape.r0 = rv_mk(rng_i64(&rng, 2, 6), 1);
            } else if (sk == 2u) {
                cur->shape.kind = SHAPE_CONE;
                cur->shape.x0 = rv_mk(lm.cx, 1); cur->shape.y0 = rv_mk(lm.cy, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1); cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_mk(rng_i64(&rng, 4, 8), 1);
                cur->shape.r1 = rv_mk(rng_u32(&rng, 2u) ? 0 : 2, 1);
            } else if (sk == 3u) {
                cur->shape.kind = SHAPE_WEDGE;
                cur->shape.subkind = (i32)rng_u32(&rng, 3u);
                cur->shape.x0 = rv_mk(lm.x0, 1); cur->shape.y0 = rv_mk(lm.y0, 1);
                cur->shape.x1 = rv_mk(lm.x1, 1); cur->shape.y1 = rv_mk(lm.y1, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1); cur->shape.z1 = rv_mk(lm.z1, 1);
            } else {
                cur->shape.kind = SHAPE_TORUS;
                cur->shape.x0 = rv_mk((lm.x0 + lm.x1) / 2, 1);
                cur->shape.y0 = rv_mk((lm.y0 + lm.y1) / 2, 1);
                cur->shape.z0 = rv_mk(rng_u32(&rng, 2u) ? lm.z0 : lm.z1, 1); /* equatorial coplanar! */
                cur->shape.r0 = rv_mk(rng_i64(&rng, 4, 7), 1);
                cur->shape.r1 = rv_mk(rng_i64(&rng, 1, 2), 1);
            }
        } else if (mode < 38u) {
            /* 2. Coaxial & internally/externally tangent quadrics (r_cone == r_cyl, etc.) */
            cur->bias = BIAS_COAXIAL_TANGENT;
            cur->op = (rng_u32(&rng, 2u) == 0u) ? OP_DIFF : OP_UNION;
            i64 r_base = lm.has_cyl ? lm.cr : 6;
            i64 sub_r = (r_base >= 4) ? (r_base / 2) : 2;
            u32 sub = rng_u32(&rng, 5u);
            if (sub == 0u) {
                /* Internally tangent cylinder on +X/+Y/-X/-Y quadrant seam! */
                cur->shape.kind = SHAPE_CYL;
                i64 off = r_base - sub_r;
                u32 q = rng_u32(&rng, 4u);
                i64 dx = (q == 0u) ? off : ((q == 2u) ? -off : 0);
                i64 dy = (q == 1u) ? off : ((q == 3u) ? -off : 0);
                cur->shape.x0 = rv_mk(lm.cx + dx, 1);
                cur->shape.y0 = rv_mk(lm.cy + dy, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_mk(sub_r, 1);
            } else if (sub == 1u) {
                /* Coaxial cone with r_cone == r_cyl */
                cur->shape.kind = SHAPE_CONE;
                cur->shape.x0 = rv_mk(lm.cx, 1);
                cur->shape.y0 = rv_mk(lm.cy, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.z1 = rv_mk(lm.z1 + rng_i64(&rng, 0, 6), 1);
                cur->shape.r0 = rv_mk(r_base, 1);
                cur->shape.r1 = rv_mk(rng_u32(&rng, 2u) ? 0 : (r_base / 2), 1);
            } else if (sub == 2u) {
                /* Externally or internally tangent sphere on seam or cap */
                cur->shape.kind = SHAPE_SPHERE;
                i64 sr = rng_i64(&rng, 3, 6);
                bool ext = (rng_u32(&rng, 2u) == 0u);
                i64 dx = ext ? (r_base + sr) : (r_base - sr);
                cur->shape.x0 = rv_mk(lm.cx + dx, 1);
                cur->shape.y0 = rv_mk(lm.cy, 1);
                cur->shape.z0 = rv_mk((lm.z0 + lm.z1) / 2, 1);
                cur->shape.r0 = rv_mk(sr, 1);
            } else if (sub == 3u) {
                /* Coaxial stepped counterbore cylinder */
                cur->shape.kind = SHAPE_CYL;
                cur->shape.x0 = rv_mk(lm.cx, 1);
                cur->shape.y0 = rv_mk(lm.cy, 1);
                cur->shape.z0 = rv_mk((lm.z0 + lm.z1) / 2, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_mk(r_base, 1);
            } else {
                /* Tangent cylinder meeting box face exactly at x = lm.x1 */
                cur->shape.kind = SHAPE_CYL;
                i64 r = rng_i64(&rng, 2, 5);
                cur->shape.x0 = rv_mk(lm.x1 - r, 1);
                cur->shape.y0 = rv_mk((lm.y0 + lm.y1) / 2, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_mk(r, 1);
            }
        } else if (mode < 52u) {
            /* 3. Thin slits & narrow gaps (1e-1..1e-5 mm) crossing 0/90/180/270 seams */
            cur->bias = BIAS_THIN_SLIT_GAP;
            cur->op = (rng_u32(&rng, 3u) < 2u) ? OP_DIFF : OP_UNION;
            RatVal gap = pick_thin_gap(&rng);
            if (rng_u32(&rng, 2u) == 0u) {
                /* Narrow slit box straddling x=0 or y=0 quadrant seam */
                cur->shape.kind = SHAPE_BOX;
                bool along_x = (rng_u32(&rng, 2u) == 0u);
                if (along_x) {
                    cur->shape.x0 = rv_mk(lm.x0 - 1, 1);
                    cur->shape.x1 = rv_mk(lm.x1 + 1, 1);
                    cur->shape.y0 = rv_mk(0, 1);
                    cur->shape.y1 = gap;
                } else {
                    cur->shape.x0 = rv_mk(0, 1);
                    cur->shape.x1 = gap;
                    cur->shape.y0 = rv_mk(lm.y0 - 1, 1);
                    cur->shape.y1 = rv_mk(lm.y1 + 1, 1);
                }
                cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1);
            } else {
                /* Concentric thin-gap cylinder r = lm.cr - gap */
                cur->shape.kind = SHAPE_CYL;
                i64 r_ref = lm.has_cyl ? lm.cr : 5;
                cur->shape.x0 = rv_mk(lm.cx, 1);
                cur->shape.y0 = rv_mk(lm.cy, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_add_frac(rv_mk(r_ref, 1), -gap.num, gap.den);
            }
        } else if (mode < 64u) {
            /* 4. Non-90 deg profile arcs (15..345) / partial revolves / float-sketch snap */
            cur->bias = BIAS_FLOAT_SKETCH_SNAP;
            cur->op = (rng_u32(&rng, 2u) == 0u) ? OP_UNION : OP_DIFF;
            if (rng_u32(&rng, 2u) == 0u) {
                cur->shape.kind = SHAPE_PROFILE_ARC;
                cur->shape.subkind = (i32)rng_u32(&rng, 4u);
                cur->shape.x0 = rv_mk(lm.x0 + 1, 1); cur->shape.y0 = rv_mk(lm.y0 + 1, 1);
                cur->shape.x1 = rv_mk(lm.x1 - 1, 1); cur->shape.y1 = rv_mk(lm.y1 - 1, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1);     cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_mk(rng_i64(&rng, 2, 5), 1);
                cur->shape.r1 = rv_mk(1, 2);
                cur->shape.arc_deg = (double)rng_i64(&rng, 15, 345);
                cur->shape.f64_eps = 1e-10 * (double)rng_i64(&rng, -9, 9);
                cur->shape.rot_deg15 = (i32)rng_u32(&rng, 8u);
            } else {
                cur->shape.kind = SHAPE_REVOLVE;
                cur->shape.subkind = (i32)rng_u32(&rng, 4u);
                cur->shape.x0 = rv_mk(lm.cx, 1); cur->shape.y0 = rv_mk(lm.cy, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.r0 = rv_mk(rng_i64(&rng, 3, 6), 1);
                cur->shape.r1 = rv_mk(rng_i64(&rng, 1, 2), 1);
                cur->shape.arc_deg = (double)rng_i64(&rng, 15, 345);
            }
        } else if (mode < 76u) {
            /* 5. Cross-field joins (Q, SQRT2, SQRT3, SQRT2_SQRT3, PRIMITIVE_5) */
            cur->bias = BIAS_CROSS_FIELD_JOIN;
            cur->op = (rng_u32(&rng, 3u) == 0u) ? OP_INTERSECT
                      : ((rng_u32(&rng, 2u) == 0u) ? OP_UNION : OP_DIFF);
            u32 fm = rng_u32(&rng, 5u);
            if (fm == 4u) {
                /* Deg-4 BREP_NF_PRIMITIVE pentagon or 72-deg rotated spoke */
                cur->shape.kind = rng_u32(&rng, 2u) ? SHAPE_BOX : SHAPE_WEDGE;
                cur->shape.subkind = 3;
                cur->shape.field = FT_PRIM5;
                cur->shape.x0 = rv_mk(-2, 1); cur->shape.y0 = rv_mk(0, 1); cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.x1 = rv_mk(2, 1);  cur->shape.y1 = rv_mk(12, 1); cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_mk(7, 1);
                if (cur->shape.kind == SHAPE_BOX) {
                    cur->shape.rot_axis = 3;
                    cur->shape.rot_mode = 3;
                    cur->shape.rot_deg15 = (i32)rng_i64(&rng, 1, 4);
                }
                lm.cur_field = FT_PRIM5;
            } else {
                static const i32 degs[6] = { 2, 3, 4, 1, 5, 7 }; /* 30, 45, 60, 15, 75, 105 deg */
                i32 d15 = degs[rng_u32(&rng, 6u)];
                cur->shape.kind = (rng_u32(&rng, 3u) == 0u) ? SHAPE_CYL : SHAPE_BOX;
                cur->shape.x0 = rv_mk(lm.x0 / 2, 1); cur->shape.y0 = rv_mk(lm.y0 / 2, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.x1 = rv_mk(lm.x1 / 2 + 3, 1); cur->shape.y1 = rv_mk(lm.y1 / 2 + 3, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_mk(rng_i64(&rng, 2, 4), 1);
                cur->shape.rot_axis = (i32)rng_i64(&rng, 1, 3);
                cur->shape.rot_mode = 1;
                cur->shape.rot_deg15 = d15;
            }
        } else if (mode < 86u) {
            /* 6. Householder mirror (det=-1), cyclotomic polar array, linear array */
            cur->bias = BIAS_MIRROR_ARRAY;
            u32 sub = rng_u32(&rng, 10u);
            if (sub < 5u) {
                cur->op = OP_MIRROR;
                cur->include_orig = (rng_u32(&rng, 2u) == 0u);
                cur->flags = BREP_ARRAY_AUTO_UNION;
                u32 plane_kind = rng_u32(&rng, 5u);
                if (plane_kind == 0u) {
                    /* Flush plane x = lm.x1 */
                    cur->p[0] = rv_mk(lm.x1, 1); cur->n[0] = rv_mk(1, 1);
                } else if (plane_kind == 1u) {
                    /* Cutting plane x = (lm.x0 + lm.x1)/2 */
                    cur->p[0] = rv_mk((lm.x0 + lm.x1) / 2, 1); cur->n[0] = rv_mk(1, 1);
                } else if (plane_kind == 2u) {
                    /* Oblique plane x + y = 2 */
                    cur->p[0] = rv_mk(2, 1); cur->n[0] = rv_mk(1, 1); cur->n[1] = rv_mk(1, 1);
                } else if (plane_kind == 3u) {
                    /* Oblique plane x + y + z = 4 */
                    cur->p[0] = rv_mk(4, 1);
                    cur->n[0] = rv_mk(1, 1); cur->n[1] = rv_mk(1, 1); cur->n[2] = rv_mk(1, 1);
                } else {
                    /* Skew plane 2x - y = 0 */
                    cur->n[0] = rv_mk(2, 1); cur->n[1] = rv_mk(-1, 1);
                }
            } else if (sub < 8u) {
                cur->op = OP_POLAR_ARRAY;
                static const u32 ns[5] = { 2u, 3u, 4u, 5u, 6u };
                cur->count = ns[rng_u32(&rng, 5u)];
                cur->flags = BREP_ARRAY_AUTO_UNION;
                cur->p[0] = rv_mk(rng_i64(&rng, -2, 2), 1);
                cur->p[1] = rv_mk(rng_i64(&rng, -2, 2), 1);
                cur->n[0] = rv_mk(0, 1); cur->n[1] = rv_mk(0, 1); cur->n[2] = rv_mk(1, 1);
            } else {
                cur->op = OP_LINEAR_ARRAY;
                cur->count = 2u + rng_u32(&rng, 2u);
                cur->flags = BREP_ARRAY_AUTO_UNION;
                i64 dx = lm.x1 - lm.x0;
                u32 sp_kind = rng_u32(&rng, 3u);
                cur->p[0] = (sp_kind == 0u) ? rv_mk(dx, 1) /* flush-touching! */
                            : ((sp_kind == 1u) ? rv_mk(dx / 2, 1) /* overlapping! */
                                               : rv_add_frac(rv_mk(dx, 1), 1, 100)); /* 0.01 gap */
            }
        } else if (mode < 92u) {
            /* 7. Tilted Cayley rational slice / infinitesimal tilt sliver */
            cur->bias = BIAS_TILTED_CUT;
            cur->op = (rng_u32(&rng, 2u) == 0u) ? OP_DIFF : OP_INTERSECT;
            cur->shape.kind = SHAPE_BOX;
            cur->shape.x0 = rv_mk(lm.x0 - 2, 1); cur->shape.y0 = rv_mk(lm.y0 - 2, 1);
            cur->shape.z0 = rv_mk((lm.z0 + lm.z1) / 2, 1);
            cur->shape.x1 = rv_mk(lm.x1 + 2, 1); cur->shape.y1 = rv_mk(lm.y1 + 2, 1);
            cur->shape.z1 = rv_mk(lm.z1 + 6, 1);
            cur->shape.rot_axis = (i32)rng_i64(&rng, 1, 3);
            cur->shape.rot_mode = 2; /* Cayley rational! */
            static const i64 c_dens[4] = { 3, 10, 100, 10000 };
            cur->shape.cayley_t = rv_mk(1, c_dens[rng_u32(&rng, 4u)]);
        } else if (mode < 96u) {
            /* 8. Pinch 1D knife-edge or 0D pinch vertex touching cubes */
            cur->bias = BIAS_PINCH_EDGE_VERTEX;
            cur->op = OP_UNION;
            cur->shape.kind = SHAPE_BOX;
            bool pinch_0d = (rng_u32(&rng, 2u) == 0u);
            cur->shape.x0 = rv_mk(lm.x1, 1); cur->shape.x1 = rv_mk(lm.x1 + 6, 1);
            cur->shape.y0 = rv_mk(lm.y1, 1); cur->shape.y1 = rv_mk(lm.y1 + 6, 1);
            cur->shape.z0 = rv_mk(pinch_0d ? lm.z1 : lm.z0, 1);
            cur->shape.z1 = rv_mk(pinch_0d ? (lm.z1 + 6) : lm.z1, 1);
        } else {
            /* 9. Minkowski op (dilate/open/close/shell) or capsule/rounded_box Boolean */
            cur->bias = BIAS_MINKOWSKI_OP;
            u32 mk = rng_u32(&rng, 6u);
            if (mk == 0u) {
                cur->op = OP_MINK_DILATE;
                cur->param = rv_mk(1, 2);
            } else if (mk == 1u) {
                cur->op = OP_MINK_OPEN;
                cur->param = rv_mk(1, 2);
            } else if (mk == 2u) {
                cur->op = OP_MINK_CLOSE;
                cur->param = rv_mk(1, 2);
            } else if (mk == 3u) {
                cur->op = OP_MINK_SHELL;
                cur->param = rv_mk(1, 2);
                cur->flags = rng_u32(&rng, 3u); /* closed / +Z / -Z open */
            } else {
                cur->op = (rng_u32(&rng, 2u) == 0u) ? OP_DIFF : OP_UNION;
                cur->shape.kind = (mk == 4u) ? SHAPE_CAPSULE : SHAPE_ROUNDED_BOX;
                cur->shape.x0 = rv_mk(lm.x0 + 2, 1); cur->shape.y0 = rv_mk(lm.y0 + 2, 1);
                cur->shape.z0 = rv_mk(lm.z0, 1);
                cur->shape.x1 = rv_mk(lm.x1 - 2, 1); cur->shape.y1 = rv_mk(lm.y1 - 2, 1);
                cur->shape.z1 = rv_mk(lm.z1, 1);
                cur->shape.r0 = rv_mk(1, 1);
            }
        }
        /* Keep landmarks loosely bounded when expanding */
        if (cur->op == OP_UNION && cur->shape.kind == SHAPE_BOX) {
            i64 nx1 = (i64)rv_dbl(cur->shape.x1);
            if (nx1 > lm.x1 && nx1 < 40) lm.x1 = nx1;
        }
    }
}

/* ============================================================================
 * 8. Program Executor (Runs Stateful Chain + Oracle + Optional AP214 STEP)
 * ============================================================================ */
static bool is_fail_closed_rc(u64 rc) {
    return (rc == BREP_ERR_UNSUPPORTED || rc == BREP_ERR_DEGENERATE ||
            rc == BREP_ERR_BUDGET || rc == BREP_ERR_CAPACITY);
}

static void record_field_mask(u32 *mask, const BrepNumField *nf) {
    switch (nf->kind) {
        case BREP_NF_Q:           *mask |= (1u << FT_Q); break;
        case BREP_NF_SQRT2:       *mask |= (1u << FT_SQRT2); break;
        case BREP_NF_SQRT3:       *mask |= (1u << FT_SQRT3); break;
        case BREP_NF_SQRT2_SQRT3: *mask |= (1u << FT_SQRT2_SQRT3); break;
        default:                  *mask |= (1u << FT_PRIM5); break;
    }
}

static void execute_program_inproc(const FuzzProgram *prog, bool export_step_on_ok,
                                   const char *step_path_opt, SeedResult *res) {
    memset(res, 0, sizeof(*res));
    res->seed = prog->seed;
    res->cls = CLS_VERIFIED_OK;
    res->fail_step = -1;
    res->last_rc = BREP_OK;

    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    BrepShell acc;
    memset(&acc, 0, sizeof(acc));
    double acc_vol = 0.0;

    for (u32 i = 0; i < prog->n_steps; i++) {
        const FuzzStep *st = &prog->steps[i];
        res->bias_mask |= (1u << (u32)st->bias);
        res->op_mask   |= (1u << (u32)st->op);
        res->last_bias = (u32)st->bias;
        res->last_op   = (u32)st->op;

        BrepShell next;
        memset(&next, 0, sizeof(next));
        char oerr[256] = "";
        double v_sh = 0.0, v_m = 0.0;
        u32 n_tr = 0u;

        if (i == 0u || st->op == OP_INIT) {
            u64 rc = build_shape(&st->shape, &next);
            res->last_rc = rc;
            if (rc != BREP_OK) {
                res->fail_step = (i32)i;
                res->cls = is_fail_closed_rc(rc) ? CLS_FAIL_CLOSED_UNSUPPORTED : CLS_CERT_CAUGHT_BUG;
                snprintf(res->fail_reason, sizeof(res->fail_reason),
                         "step %u init(%s) rc=%s", i, shape_name(st->shape.kind), rc_name(rc));
                brep_shell_free(&next);
                break;
            }
            res->surf_mask |= shell_surf_mask(&next);
            record_field_mask(&res->field_mask, &next.nf);
            if (!verify_shell_step(&ctx, &next, false, NULL, NULL, NULL, OP_INIT,
                                   0.0, 0.0, &v_sh, &v_m, &n_tr, oerr, sizeof(oerr))) {
                res->fail_step = (i32)i;
                res->cls = CLS_CERT_CAUGHT_BUG;
                snprintf(res->fail_reason, sizeof(res->fail_reason),
                         "step %u init(%s): %s", i, shape_name(st->shape.kind), oerr);
                brep_shell_free(&acc);
                acc = next;
                acc_vol = v_sh;
                res->exact_vol = v_sh; res->mesh_vol = v_m; res->n_tris = n_tr;
                break;
            }
            brep_shell_free(&acc);
            acc = next;
            acc_vol = v_sh;
            res->exact_vol = v_sh; res->mesh_vol = v_m; res->n_tris = n_tr;
            continue;
        }

        if (acc.n_faces == 0u) {
            /* Accumulator became empty on an earlier step; clean early stop */
            break;
        }

        if (st->op == OP_UNION || st->op == OP_INTERSECT || st->op == OP_DIFF || st->op == OP_RDIFF) {
            BrepShell rhs;
            memset(&rhs, 0, sizeof(rhs));
            u64 rrc = build_shape(&st->shape, &rhs);
            if (rrc != BREP_OK) {
                res->last_rc = rrc;
                res->fail_step = (i32)i;
                res->cls = is_fail_closed_rc(rrc) ? CLS_FAIL_CLOSED_UNSUPPORTED : CLS_CERT_CAUGHT_BUG;
                snprintf(res->fail_reason, sizeof(res->fail_reason),
                         "step %u rhs(%s) rc=%s", i, shape_name(st->shape.kind), rc_name(rrc));
                brep_shell_free(&rhs);
                break;
            }
            res->surf_mask |= shell_surf_mask(&rhs);
            record_field_mask(&res->field_mask, &rhs.nf);
            double rhs_vol = brep_shell_exact_volume(&rhs);
            double dummy_m = 0.0, dummy_s = 0.0; u32 dummy_t = 0u;
            if (!verify_shell_step(&ctx, &rhs, false, NULL, NULL, NULL, OP_INIT,
                                   0.0, 0.0, &dummy_s, &dummy_m, &dummy_t, oerr, sizeof(oerr))) {
                res->fail_step = (i32)i;
                res->cls = CLS_CERT_CAUGHT_BUG;
                snprintf(res->fail_reason, sizeof(res->fail_reason),
                         "step %u rhs_oracle(%s): %s", i, shape_name(st->shape.kind), oerr);
                brep_shell_free(&acc);
                acc = rhs;
                res->exact_vol = dummy_s; res->mesh_vol = dummy_m; res->n_tris = dummy_t;
                break;
            }

            const BrepShell *a_ptr = (st->op == OP_RDIFF) ? &rhs : &acc;
            const BrepShell *b_ptr = (st->op == OP_RDIFF) ? &acc : &rhs;
            u64 bflag = (st->op == OP_UNION) ? BREP_OP_UNION
                        : ((st->op == OP_INTERSECT) ? BREP_OP_INTERSECTION : BREP_OP_DIFFERENCE);
            BrepBoolWitness wit;
            brep_witness_init(&wit);
            u64 brc = brep_boolean_exec(&ctx, &next, &wit, a_ptr, b_ptr, bflag);
            res->last_rc = brc;
            if (brc != BREP_OK) {
                res->fail_step = (i32)i;
                res->cls = is_fail_closed_rc(brc) ? CLS_FAIL_CLOSED_UNSUPPORTED : CLS_CERT_CAUGHT_BUG;
                snprintf(res->fail_reason, sizeof(res->fail_reason),
                         "step %u %s(%s) exec rc=%s",
                         i, op_name(st->op), shape_name(st->shape.kind), rc_name(brc));
                brep_witness_free(&wit);
                brep_shell_free(&next);
                brep_shell_free(&rhs);
                break;
            }
            res->surf_mask |= shell_surf_mask(&next);
            record_field_mask(&res->field_mask, &next.nf);
            if (!verify_shell_step(&ctx, &next, true, &wit, a_ptr, b_ptr, st->op,
                                   acc_vol, rhs_vol, &v_sh, &v_m, &n_tr, oerr, sizeof(oerr))) {
                res->fail_step = (i32)i;
                res->cls = CLS_CERT_CAUGHT_BUG;
                snprintf(res->fail_reason, sizeof(res->fail_reason),
                         "step %u %s(%s): %s", i, op_name(st->op), shape_name(st->shape.kind), oerr);
                brep_witness_free(&wit);
                brep_shell_free(&rhs);
                brep_shell_free(&acc);
                acc = next;
                acc_vol = v_sh;
                res->exact_vol = v_sh; res->mesh_vol = v_m; res->n_tris = n_tr;
                break;
            }
            brep_witness_free(&wit);
            brep_shell_free(&rhs);
            brep_shell_free(&acc);
            acc = next;
            acc_vol = v_sh;
            res->exact_vol = v_sh; res->mesh_vol = v_m; res->n_tris = n_tr;
            continue;
        }

        /* Unary / Multi-body ops: Mirror, PolarArray, LinearArray, Transform, Minkowski */
        u64 urc = BREP_ERR_UNSUPPORTED;
        if (st->op == OP_MIRROR) {
            BrepBigRat pt[3] = { br_from_rv(st->p[0]), br_from_rv(st->p[1]), br_from_rv(st->p[2]) };
            BrepBigRat nm[3] = { br_from_rv(st->n[0]), br_from_rv(st->n[1]), br_from_rv(st->n[2]) };
            urc = brep_make_mirror_plane_rat(&ctx, &next, &acc, pt, nm, st->include_orig, (u64)st->flags);
            for (int c = 0; c < 3; c++) { br_clear(&pt[c]); br_clear(&nm[c]); }
        } else if (st->op == OP_POLAR_ARRAY) {
            BrepBigRat pt[3] = { br_from_rv(st->p[0]), br_from_rv(st->p[1]), br_from_rv(st->p[2]) };
            BrepBigRat ax[3] = { br_from_rv(st->n[0]), br_from_rv(st->n[1]), br_from_rv(st->n[2]) };
            urc = brep_make_polar_array_n_rat(&ctx, &next, &acc, pt, ax, st->count ? st->count : 3u, (u64)st->flags);
            for (int c = 0; c < 3; c++) { br_clear(&pt[c]); br_clear(&ax[c]); }
        } else if (st->op == OP_LINEAR_ARRAY) {
            BrepBigRat stepv[3] = { br_from_rv(st->p[0]), br_from_rv(st->p[1]), br_from_rv(st->p[2]) };
            urc = brep_make_linear_array_rat(&ctx, &next, &acc, st->count ? st->count : 2u, stepv, (u64)st->flags);
            for (int c = 0; c < 3; c++) br_clear(&stepv[c]);
        } else if (st->op == OP_TRANSFORM) {
            urc = apply_rigid_xform(&next, &acc, st->shape.rot_axis, st->shape.rot_mode,
                                    st->shape.rot_deg15, st->shape.cayley_t, st->p, st->shape.field);
        } else if (st->op == OP_MINK_DILATE || st->op == OP_MINK_OPEN ||
                   st->op == OP_MINK_CLOSE || st->op == OP_MINK_SHELL) {
            BrepBigRat pr = br_from_rv(st->param);
            BrepMinkowskiReport mrep;
            memset(&mrep, 0, sizeof(mrep));
            if (st->op == OP_MINK_DILATE) urc = brep_minkowski_dilate_rat(&ctx, &next, &acc, pr, &mrep);
            else if (st->op == OP_MINK_OPEN) urc = brep_minkowski_open_rat(&ctx, &next, &acc, pr, &mrep);
            else if (st->op == OP_MINK_CLOSE) urc = brep_minkowski_close_rat(&ctx, &next, &acc, pr, &mrep);
            else urc = brep_minkowski_shell_rat(&ctx, &next, &acc, pr, (BrepMinkShellOpenFace)st->flags, &mrep);
            br_clear(&pr);
        }

        res->last_rc = urc;
        if (urc != BREP_OK) {
            res->fail_step = (i32)i;
            res->cls = is_fail_closed_rc(urc) ? CLS_FAIL_CLOSED_UNSUPPORTED : CLS_CERT_CAUGHT_BUG;
            snprintf(res->fail_reason, sizeof(res->fail_reason),
                     "step %u %s rc=%s", i, op_name(st->op), rc_name(urc));
            brep_shell_free(&next);
            break;
        }
        res->surf_mask |= shell_surf_mask(&next);
        record_field_mask(&res->field_mask, &next.nf);
        if (!verify_shell_step(&ctx, &next, false, NULL, NULL, NULL, st->op,
                               acc_vol, 0.0, &v_sh, &v_m, &n_tr, oerr, sizeof(oerr))) {
            res->fail_step = (i32)i;
            res->cls = CLS_CERT_CAUGHT_BUG;
            snprintf(res->fail_reason, sizeof(res->fail_reason),
                     "step %u %s: %s", i, op_name(st->op), oerr);
            brep_shell_free(&acc);
            acc = next;
            acc_vol = v_sh;
            res->exact_vol = v_sh; res->mesh_vol = v_m; res->n_tris = n_tr;
            break;
        }
        brep_shell_free(&acc);
        acc = next;
        acc_vol = v_sh;
        res->exact_vol = v_sh; res->mesh_vol = v_m; res->n_tris = n_tr;
    }

    /* Record final shell summary & optionally export AP214 STEP */
    res->n_faces = acc.n_faces;
    res->n_sheets = acc.n_sheets;
    res->has_curved = shell_has_curved(&acc);
    res->chi_sum = 0;
    for (u32 s = 0; s < acc.n_sheets; s++) res->chi_sum += acc.sheets[s].euler_chi;
    if (res->cls != CLS_CERT_CAUGHT_BUG && res->exact_vol == 0.0 && acc.n_faces > 0u) {
        res->exact_vol = brep_shell_exact_volume(&acc);
    }
    res->x64_stats = ctx.x64_stats;

    bool should_step = (step_path_opt && step_path_opt[0] && acc.n_faces > 0u) &&
                       ((res->cls == CLS_VERIFIED_OK && export_step_on_ok) ||
                        (res->cls == CLS_CERT_CAUGHT_BUG));
    if (should_step) {
        char mname[64];
        snprintf(mname, sizeof(mname), "fuzz_seed_%llu", (unsigned long long)prog->seed);
        u64 src = brep_minkowski_export_step_ap214(&acc, step_path_opt, mname);
        if (src != BREP_OK) src = brep_export_step_ap214(&acc, step_path_opt, mname);
        if (src == BREP_OK) {
            res->step_exported = true;
            snprintf(res->step_path, sizeof(res->step_path), "%.380s", step_path_opt);
        }
    }
    brep_shell_free(&acc);
}

static bool write_all(int fd, const void *buf, size_t len) {
    const unsigned char *p = (const unsigned char *)buf;
    size_t sent = 0u;
    while (sent < len) {
        ssize_t n = write(fd, p + sent, len - sent);
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) return false;
        sent += (size_t)n;
    }
    return true;
}

static size_t read_all(int fd, void *buf, size_t len) {
    unsigned char *p = (unsigned char *)buf;
    size_t got = 0u;
    while (got < len) {
        ssize_t n = read(fd, p + got, len - got);
        if (n < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (n == 0) break;
        got += (size_t)n;
    }
    return got;
}

static pid_t waitpid_retry(pid_t pid, int *status, int options) {
    pid_t r;
    do {
        r = waitpid(pid, status, options);
    } while (r < 0 && errno == EINTR);
    return r;
}

static void fill_prog_fallback_masks(const FuzzProgram *prog, SeedResult *res) {
    for (u32 i = 0; i < prog->n_steps; i++) {
        res->bias_mask |= (1u << (u32)prog->steps[i].bias);
        res->op_mask   |= (1u << (u32)prog->steps[i].op);
        res->last_bias = (u32)prog->steps[i].bias;
        res->last_op   = (u32)prog->steps[i].op;
        ShapeKind sk = prog->steps[i].shape.kind;
        if (sk == SHAPE_BOX || sk == SHAPE_WEDGE) res->surf_mask |= (1u << BREP_SURF_PLANE);
        else if (sk == SHAPE_CYL || sk == SHAPE_PROFILE_ARC) res->surf_mask |= (1u << BREP_SURF_CYLINDER);
        else if (sk == SHAPE_CONE) res->surf_mask |= (1u << BREP_SURF_CONE);
        else if (sk == SHAPE_SPHERE) res->surf_mask |= (1u << BREP_SURF_SPHERE);
        else if (sk == SHAPE_TORUS || sk == SHAPE_REVOLVE) res->surf_mask |= (1u << BREP_SURF_TORUS);
        else if (sk == SHAPE_ROUNDED_BOX || sk == SHAPE_CAPSULE) res->surf_mask |= (1u << BREP_SURF_CYLINDER) | (1u << BREP_SURF_SPHERE);
    }
}

/* Fork-isolated runner with hard wall-clock timeout (protects against hangs & SIGSEGV) */
static void execute_program_isolated(const FuzzProgram *prog, u32 timeout_sec,
                                     bool export_step_on_ok, const char *step_path_opt,
                                     SeedResult *res) {
    if (timeout_sec == 0u) {
        execute_program_inproc(prog, export_step_on_ok, step_path_opt, res);
        return;
    }
    int pfd[2];
    if (pipe(pfd) != 0) {
        execute_program_inproc(prog, export_step_on_ok, step_path_opt, res);
        return;
    }
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) {
        close(pfd[0]); close(pfd[1]);
        execute_program_inproc(prog, export_step_on_ok, step_path_opt, res);
        return;
    }
    if (pid == 0) {
        close(pfd[0]);
        SeedResult child_res;
        execute_program_inproc(prog, export_step_on_ok, step_path_opt, &child_res);
        (void)write_all(pfd[1], &child_res, sizeof(child_res));
        close(pfd[1]);
        _exit(0);
    }
    close(pfd[1]);

    struct timespec t0, now;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    int wstatus = 0;
    bool exited = false;
    int wait_err = 0;
    for (;;) {
        pid_t r = waitpid_retry(pid, &wstatus, WNOHANG);
        if (r == pid) { exited = true; break; }
        if (r < 0) {
            wait_err = errno;
            kill(pid, SIGKILL);
            (void)waitpid_retry(pid, &wstatus, 0);
            break;
        }
        clock_gettime(CLOCK_MONOTONIC, &now);
        double elapsed = (double)(now.tv_sec - t0.tv_sec) + 1e-9 * (double)(now.tv_nsec - t0.tv_nsec);
        if (elapsed >= (double)timeout_sec) {
            kill(pid, SIGKILL);
            (void)waitpid_retry(pid, &wstatus, 0);
            break;
        }
        struct timespec sl = { 0, 5000000L }; /* 5 ms */
        nanosleep(&sl, NULL);
    }

    memset(res, 0, sizeof(*res));
    res->seed = prog->seed;
    res->fail_step = -1;
    fill_prog_fallback_masks(prog, res);

    if (!exited) {
        close(pfd[0]);
        if (wait_err != 0) {
            res->last_rc = UINT64_MAX;
            res->cls = CLS_CRASH_ASAN;
            snprintf(res->fail_reason, sizeof(res->fail_reason),
                     "waitpid failed (errno=%d)", wait_err);
        } else {
            res->last_rc = BREP_ERR_BUDGET;
            res->cls = CLS_TIMEOUT_HANG;
            snprintf(res->fail_reason, sizeof(res->fail_reason),
                     "seed exceeded %us timeout (hang/blowup)", timeout_sec);
        }
        return;
    }
    if (WIFSIGNALED(wstatus)) {
        close(pfd[0]);
        res->last_rc = UINT64_MAX;
        res->cls = CLS_CRASH_ASAN;
        snprintf(res->fail_reason, sizeof(res->fail_reason),
                 "killed by signal %d", WTERMSIG(wstatus));
        return;
    }
    if (!WIFEXITED(wstatus) || WEXITSTATUS(wstatus) != 0) {
        close(pfd[0]);
        res->last_rc = UINT64_MAX;
        res->cls = CLS_CRASH_ASAN;
        snprintf(res->fail_reason, sizeof(res->fail_reason),
                 "abnormal child exit %d", WIFEXITED(wstatus) ? WEXITSTATUS(wstatus) : -1);
        return;
    }

    SeedResult pipe_res;
    size_t got = read_all(pfd[0], &pipe_res, sizeof(pipe_res));
    close(pfd[0]);
    if (got == sizeof(pipe_res)) {
        *res = pipe_res;
    } else {
        res->last_rc = UINT64_MAX;
        res->cls = CLS_CRASH_ASAN;
        snprintf(res->fail_reason, sizeof(res->fail_reason), "truncated IPC result (%zu bytes)", got);
    }
}

/* ============================================================================
 * 9. CLI & Campaign Driver
 * ============================================================================ */
static void cov_bump(CovCell *c, SeedClass cls) {
    if (cls == CLS_VERIFIED_OK) c->verified_ok++;
    else if (cls == CLS_FAIL_CLOSED_UNSUPPORTED) c->fail_closed++;
    else if (cls == CLS_CERT_CAUGHT_BUG) c->cert_bug++;
    else if (cls == CLS_TIMEOUT_HANG) c->timeout_hang++;
    else c->crash_asan++;
}

typedef struct {
    bool            active;
    u32             idx;
    pid_t           pid;
    int             fd;
    struct timespec t0;
} WorkerSlot;

static void print_usage(const char *argv0) {
    fprintf(stderr,
            "Usage: %s [options]\n"
            "  --seed-start <u64>        Starting seed (default: 1)\n"
            "  --seeds <u32>             Number of seeds to fuzz (default: 100)\n"
            "  --steps <u32>             Fixed steps per seed 2..8 (default: 0 = random 2..6)\n"
            "  --out-dir <dir>           Output dir for traces/STEP/summary (default: /tmp/phase2_fuzz)\n"
            "  --replay <trace.json>     Replay a single trace JSON and emit REPLAY_RESULT_JSON\n"
            "  --step-sample-every <N>   Export AP214 STEP on every Nth VERIFIED_OK seed (default: 10)\n"
            "  --timeout-sec <N>         Per-seed fork timeout in seconds (0=in-process; default: 10)\n"
            "  --jobs <N>                Parallel forked workers 1..32 (requires timeout-sec>0; default: 1)\n"
            "  --quiet                   Suppress per-seed failure lines\n",
            argv0);
}

int main(int argc, char **argv) {
    u64 seed_start = 1ULL;
    u32 n_seeds = 100u;
    u32 fixed_steps = 0u;
    u32 step_every = 10u;
    u32 timeout_sec = 10u;
    u32 jobs = 1u;
    bool timeout_explicit = false;
    bool quiet = false;
    const char *out_dir = "/tmp/phase2_fuzz";
    const char *replay_path = NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--seed-start") == 0 && i + 1 < argc) {
            seed_start = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--seeds") == 0 && i + 1 < argc) {
            n_seeds = (u32)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--steps") == 0 && i + 1 < argc) {
            fixed_steps = (u32)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--out-dir") == 0 && i + 1 < argc) {
            out_dir = argv[++i];
        } else if (strcmp(argv[i], "--replay") == 0 && i + 1 < argc) {
            replay_path = argv[++i];
        } else if (strcmp(argv[i], "--step-sample-every") == 0 && i + 1 < argc) {
            step_every = (u32)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--timeout-sec") == 0 && i + 1 < argc) {
            timeout_sec = (u32)strtoul(argv[++i], NULL, 10);
            timeout_explicit = true;
        } else if (strcmp(argv[i], "--jobs") == 0 && i + 1 < argc) {
            jobs = (u32)strtoul(argv[++i], NULL, 10);
            if (jobs < 1u) jobs = 1u;
            if (jobs > 32u) jobs = 32u;
        } else if (strcmp(argv[i], "--quiet") == 0) {
            quiet = true;
        } else {
            print_usage(argv[0]);
            return 2;
        }
    }

    if (replay_path) {
        FuzzProgram prog;
        if (!load_trace_json(replay_path, &prog)) {
            fprintf(stderr, "ERROR: failed to parse trace JSON: %s\n", replay_path);
            return 2;
        }
        SeedResult res;
        u32 rto = timeout_explicit ? timeout_sec : 0u;
        char spath[512] = "";
        if (out_dir && out_dir[0]) {
            ensure_dir_p(out_dir);
            snprintf(spath, sizeof(spath), "%s/replay_seed_%llu.step",
                     out_dir, (unsigned long long)prog.seed);
        }
        execute_program_isolated(&prog, rto, true, spath[0] ? spath : NULL, &res);
        printf("REPLAY_RESULT_JSON: {\"seed\":%llu,\"classification\":\"%s\",\"fail_step\":%d,"
               "\"last_rc\":\"%s\",\"n_faces\":%u,\"n_sheets\":%u,\"n_tris\":%u,\"chi_sum\":%d,"
               "\"exact_vol\":",
               (unsigned long long)res.seed, class_name(res.cls), res.fail_step,
               rc_name(res.last_rc), res.n_faces, res.n_sheets, res.n_tris, res.chi_sum);
        fprint_json_opt_dbl(stdout, res.exact_vol, "%.9g");
        printf(",\"mesh_vol\":");
        fprint_json_opt_dbl(stdout, res.mesh_vol, "%.9g");
        printf(",\"step_exported\":%s,\"fail_reason\":",
               res.step_exported ? "true" : "false");
        fprint_json_str(stdout, res.fail_reason);
        printf("}\n");
        if (res.cls == CLS_CERT_CAUGHT_BUG) return 10;
        if (res.cls == CLS_TIMEOUT_HANG) return 11;
        if (res.cls == CLS_CRASH_ASAN) return 12;
        return 0;
    }

    char trace_dir[320], step_dir[320];
    snprintf(trace_dir, sizeof(trace_dir), "%s/traces", out_dir);
    snprintf(step_dir, sizeof(step_dir), "%s/step", out_dir);
    ensure_dir_p(trace_dir);
    ensure_dir_p(step_dir);

    FuzzProgram *progs = (FuzzProgram *)calloc(n_seeds ? n_seeds : 1u, sizeof(FuzzProgram));
    SeedResult  *results = (SeedResult *)calloc(n_seeds ? n_seeds : 1u, sizeof(SeedResult));
    if (!progs || !results) {
        fprintf(stderr, "ERROR: OOM allocating seed arrays\n");
        free(progs); free(results);
        return 2;
    }
    for (u32 idx = 0; idx < n_seeds; idx++) {
        generate_program(seed_start + (u64)idx, fixed_steps, &progs[idx]);
    }

    struct timespec t_start, t_end;
    clock_gettime(CLOCK_MONOTONIC, &t_start);

    if (jobs <= 1u || timeout_sec == 0u) {
        for (u32 idx = 0; idx < n_seeds; idx++) {
            u64 seed = seed_start + (u64)idx;
            bool sample_step = (step_every > 0u) && ((idx % step_every) == 0u);
            char spath[384];
            snprintf(spath, sizeof(spath), "%.340s/seed_%llu.step", step_dir, (unsigned long long)seed);
            execute_program_isolated(&progs[idx], timeout_sec, sample_step, spath, &results[idx]);
        }
    } else {
        WorkerSlot slots[32];
        memset(slots, 0, sizeof(slots));
        for (u32 s = 0; s < 32u; s++) slots[s].fd = -1;
        u32 next_idx = 0u, active_cnt = 0u;
        while (next_idx < n_seeds || active_cnt > 0u) {
            while (active_cnt < jobs && next_idx < n_seeds) {
                u32 slot_i = 0u;
                while (slot_i < jobs && slots[slot_i].active) slot_i++;
                if (slot_i >= jobs) break;
                int pfd[2];
                if (pipe(pfd) != 0) {
                    if (active_cnt > 0u) break; /* reap an active worker to free FDs first */
                    u32 idx = next_idx++;
                    u64 seed = seed_start + (u64)idx;
                    bool sample_step = (step_every > 0u) && ((idx % step_every) == 0u);
                    char spath[384];
                    snprintf(spath, sizeof(spath), "%.340s/seed_%llu.step", step_dir, (unsigned long long)seed);
                    fprintf(stderr, "WARN: pipe() failed (errno=%d); running seed %llu in-process\n",
                            errno, (unsigned long long)seed);
                    execute_program_inproc(&progs[idx], sample_step, spath, &results[idx]);
                    continue;
                }
                u32 idx = next_idx++;
                u64 seed = seed_start + (u64)idx;
                bool sample_step = (step_every > 0u) && ((idx % step_every) == 0u);
                char spath[384];
                snprintf(spath, sizeof(spath), "%.340s/seed_%llu.step", step_dir, (unsigned long long)seed);
                fflush(NULL);
                pid_t pid = fork();
                if (pid == 0) {
                    close(pfd[0]);
                    for (u32 s = 0; s < jobs; s++) {
                        if (slots[s].active && slots[s].fd >= 0) close(slots[s].fd);
                    }
                    SeedResult cres;
                    execute_program_inproc(&progs[idx], sample_step, spath, &cres);
                    (void)write_all(pfd[1], &cres, sizeof(cres));
                    close(pfd[1]);
                    _exit(0);
                } else if (pid > 0) {
                    close(pfd[1]);
                    slots[slot_i].active = true;
                    slots[slot_i].idx = idx;
                    slots[slot_i].pid = pid;
                    slots[slot_i].fd = pfd[0];
                    clock_gettime(CLOCK_MONOTONIC, &slots[slot_i].t0);
                    active_cnt++;
                } else {
                    close(pfd[0]); close(pfd[1]);
                    execute_program_inproc(&progs[idx], sample_step, spath, &results[idx]);
                }
            }
            struct timespec now;
            clock_gettime(CLOCK_MONOTONIC, &now);
            bool any_reaped = false;
            for (u32 s = 0; s < jobs; s++) {
                if (!slots[s].active) continue;
                int wstatus = 0;
                pid_t r = waitpid_retry(slots[s].pid, &wstatus, WNOHANG);
                if (r == slots[s].pid) {
                    u32 idx = slots[s].idx;
                    SeedResult *dst = &results[idx];
                    memset(dst, 0, sizeof(*dst));
                    dst->seed = progs[idx].seed;
                    dst->fail_step = -1;
                    if (WIFSIGNALED(wstatus)) {
                        fill_prog_fallback_masks(&progs[idx], dst);
                        dst->last_rc = UINT64_MAX;
                        dst->cls = CLS_CRASH_ASAN;
                        snprintf(dst->fail_reason, sizeof(dst->fail_reason),
                                 "killed by signal %d", WTERMSIG(wstatus));
                    } else if (!WIFEXITED(wstatus) || WEXITSTATUS(wstatus) != 0) {
                        fill_prog_fallback_masks(&progs[idx], dst);
                        dst->last_rc = UINT64_MAX;
                        dst->cls = CLS_CRASH_ASAN;
                        snprintf(dst->fail_reason, sizeof(dst->fail_reason),
                                 "abnormal child exit %d", WIFEXITED(wstatus) ? WEXITSTATUS(wstatus) : -1);
                    } else {
                        SeedResult pipe_res;
                        size_t got = read_all(slots[s].fd, &pipe_res, sizeof(pipe_res));
                        if (got == sizeof(pipe_res)) {
                            *dst = pipe_res;
                        } else {
                            fill_prog_fallback_masks(&progs[idx], dst);
                            dst->last_rc = UINT64_MAX;
                            dst->cls = CLS_CRASH_ASAN;
                            snprintf(dst->fail_reason, sizeof(dst->fail_reason), "truncated IPC (%zu B)", got);
                        }
                    }
                    close(slots[s].fd);
                    slots[s].fd = -1;
                    slots[s].active = false;
                    active_cnt--;
                    any_reaped = true;
                } else if (r < 0) {
                    int werr = errno;
                    kill(slots[s].pid, SIGKILL);
                    (void)waitpid_retry(slots[s].pid, &wstatus, 0);
                    close(slots[s].fd);
                    slots[s].fd = -1;
                    u32 idx = slots[s].idx;
                    SeedResult *dst = &results[idx];
                    memset(dst, 0, sizeof(*dst));
                    dst->seed = progs[idx].seed;
                    dst->fail_step = -1;
                    dst->last_rc = UINT64_MAX;
                    fill_prog_fallback_masks(&progs[idx], dst);
                    dst->cls = CLS_CRASH_ASAN;
                    snprintf(dst->fail_reason, sizeof(dst->fail_reason),
                             "waitpid failed (errno=%d)", werr);
                    slots[s].active = false;
                    active_cnt--;
                    any_reaped = true;
                } else {
                    double el = (double)(now.tv_sec - slots[s].t0.tv_sec)
                                + 1e-9 * (double)(now.tv_nsec - slots[s].t0.tv_nsec);
                    if (el >= (double)timeout_sec) {
                        kill(slots[s].pid, SIGKILL);
                        (void)waitpid_retry(slots[s].pid, &wstatus, 0);
                        close(slots[s].fd);
                        slots[s].fd = -1;
                        u32 idx = slots[s].idx;
                        SeedResult *dst = &results[idx];
                        memset(dst, 0, sizeof(*dst));
                        dst->seed = progs[idx].seed;
                        dst->fail_step = -1;
                        dst->last_rc = BREP_ERR_BUDGET;
                        fill_prog_fallback_masks(&progs[idx], dst);
                        dst->cls = CLS_TIMEOUT_HANG;
                        snprintf(dst->fail_reason, sizeof(dst->fail_reason),
                                 "seed exceeded %us timeout (hang/blowup)", timeout_sec);
                        slots[s].active = false;
                        active_cnt--;
                        any_reaped = true;
                    }
                }
            }
            if (!any_reaped && active_cnt > 0u) {
                struct timespec sl = { 0, 5000000L };
                nanosleep(&sl, NULL);
            }
        }
    }

    u32 cnt_ok = 0u, cnt_fc = 0u, cnt_bug = 0u, cnt_to = 0u, cnt_crash = 0u;
    BrepX64CallStats total_x64;
    memset(&total_x64, 0, sizeof(total_x64));

    CovCell cov_bias[BIAS_COUNT];
    CovCell cov_op[OP_COUNT];
    CovCell cov_surf[8];
    CovCell cov_surf_contact[8][BIAS_COUNT];
    CovCell cov_contact_op[BIAS_COUNT][OP_COUNT];
    memset(cov_bias, 0, sizeof(cov_bias));
    memset(cov_op, 0, sizeof(cov_op));
    memset(cov_surf, 0, sizeof(cov_surf));
    memset(cov_surf_contact, 0, sizeof(cov_surf_contact));
    memset(cov_contact_op, 0, sizeof(cov_contact_op));

    SeedResult *fails = (SeedResult *)calloc(FUZZ_MAX_FAIL_LOG, sizeof(SeedResult));
    u32 n_fails = 0u;

    char manifest_path[512];
    snprintf(manifest_path, sizeof(manifest_path), "%s/occt_manifest.json", out_dir);
    FILE *mfp = fopen(manifest_path, "w");
    u32 n_manifest = 0u;
    if (mfp) fprintf(mfp, "{\n  \"cases\": [\n");

    for (u32 idx = 0; idx < n_seeds; idx++) {
        u64 seed = seed_start + (u64)idx;
        SeedResult *res = &results[idx];
        brep_x64_stats_merge(&total_x64, &res->x64_stats);

        if (res->cls == CLS_VERIFIED_OK) cnt_ok++;
        else if (res->cls == CLS_FAIL_CLOSED_UNSUPPORTED) cnt_fc++;
        else if (res->cls == CLS_CERT_CAUGHT_BUG) cnt_bug++;
        else if (res->cls == CLS_TIMEOUT_HANG) cnt_to++;
        else cnt_crash++;

        for (u32 b = 0; b < (u32)BIAS_COUNT; b++) {
            if (!(res->bias_mask & (1u << b))) continue;
            cov_bump(&cov_bias[b], res->cls);
            for (u32 o = 0; o < (u32)OP_COUNT; o++) {
                if (res->op_mask & (1u << o)) cov_bump(&cov_contact_op[b][o], res->cls);
            }
        }
        for (u32 o = 0; o < (u32)OP_COUNT; o++) {
            if (res->op_mask & (1u << o)) cov_bump(&cov_op[o], res->cls);
        }
        for (u32 sk = 1u; sk <= 6u; sk++) {
            if (!(res->surf_mask & (1u << sk))) continue;
            cov_bump(&cov_surf[sk], res->cls);
            for (u32 b = 0; b < (u32)BIAS_COUNT; b++) {
                if (res->bias_mask & (1u << b)) cov_bump(&cov_surf_contact[sk][b], res->cls);
            }
        }

        char tpath[384];
        snprintf(tpath, sizeof(tpath), "%.340s/seed_%llu.json", trace_dir, (unsigned long long)seed);
        bool save_trace = (res->cls == CLS_CERT_CAUGHT_BUG || res->cls == CLS_TIMEOUT_HANG ||
                           res->cls == CLS_CRASH_ASAN || res->step_exported);
        if (save_trace) {
            if (write_trace_json(tpath, &progs[idx], res)) {
                snprintf(res->trace_path, sizeof(res->trace_path), "%.380s", tpath);
            }
        }

        if (res->step_exported && mfp) {
            if (n_manifest > 0u) fprintf(mfp, ",\n");
            fprintf(mfp, "    {\"name\": \"seed_%llu\", \"seed\": %llu, \"classification\": \"%s\", "
                         "\"step_path\": ",
                    (unsigned long long)seed, (unsigned long long)seed, class_name(res->cls));
            fprint_json_str(mfp, res->step_path);
            fprintf(mfp, ", \"trace_path\": ");
            fprint_json_str(mfp, res->trace_path);
            fprintf(mfp, ", \"expected_shells\": %u, \"n_tris\": %u, \"exact_vol\": ",
                    res->n_sheets, res->n_tris);
            fprint_json_opt_dbl(mfp, res->exact_vol, "%.12f");
            fprintf(mfp, ", \"mesh_vol\": ");
            fprint_json_opt_dbl(mfp, res->mesh_vol, "%.12f");
            fprintf(mfp, ", \"has_curved\": %s, \"surf_mask\": %u, \"bias_mask\": %u}",
                    res->has_curved ? "true" : "false", res->surf_mask, res->bias_mask);
            n_manifest++;
        }

        if (res->cls == CLS_CERT_CAUGHT_BUG || res->cls == CLS_TIMEOUT_HANG || res->cls == CLS_CRASH_ASAN) {
            if (n_fails < FUZZ_MAX_FAIL_LOG && fails) fails[n_fails++] = *res;
            if (!quiet) {
                printf("[%s] seed=%llu step=%d | %s | trace=%s\n",
                       class_name(res->cls), (unsigned long long)seed, res->fail_step,
                       res->fail_reason, res->trace_path);
                fflush(stdout);
            }
        }
    }

    if (mfp) {
        fprintf(mfp, "\n  ]\n}\n");
        fclose(mfp);
    }

    clock_gettime(CLOCK_MONOTONIC, &t_end);
    double elapsed = (double)(t_end.tv_sec - t_start.tv_sec) + 1e-9 * (double)(t_end.tv_nsec - t_start.tv_nsec);

    char sum_path[512];
    snprintf(sum_path, sizeof(sum_path), "%s/summary.json", out_dir);
    FILE *sfp = fopen(sum_path, "w");
    if (sfp) {
        fprintf(sfp, "{\n");
        fprintf(sfp, "  \"seed_start\": %llu, \"seeds\": %u, \"jobs\": %u, \"elapsed_sec\": %.3f,\n",
                (unsigned long long)seed_start, n_seeds, jobs, json_safe_dbl(elapsed));
        fprintf(sfp, "  \"counts\": {\"VERIFIED_OK\": %u, \"FAIL_CLOSED_UNSUPPORTED\": %u, "
                     "\"CERT_CAUGHT_PRODUCER_BUG\": %u, \"TIMEOUT_HANG\": %u, \"CRASH_ASAN\": %u},\n",
                cnt_ok, cnt_fc, cnt_bug, cnt_to, cnt_crash);
        fprintf(sfp, "  \"step_exported_count\": %u,\n", n_manifest);
        fprintf(sfp, "  \"x64_stats\": {\"total_calls\": %llu, \"distinct_fns\": %u, "
                     "\"tier0\": %llu, \"cert_cond1\": %llu, \"cert_v2\": %llu, "
                     "\"point_in_face\": %llu, \"uv_arrange\": %llu, \"shell_export\": %llu},\n",
                (unsigned long long)brep_x64_stats_total(&total_x64),
                brep_x64_stats_distinct(&total_x64),
                (unsigned long long)total_x64.tier0,
                (unsigned long long)total_x64.cert_cond1,
                (unsigned long long)total_x64.cert_v2,
                (unsigned long long)total_x64.point_in_face,
                (unsigned long long)total_x64.uv_arrange,
                (unsigned long long)total_x64.shell_export);
        fprintf(sfp, "  \"coverage_by_bias\": {\n");
        for (u32 b = 0; b < (u32)BIAS_COUNT; b++) {
            fprintf(sfp, "    \"%s\": {\"ok\":%u,\"fail_closed\":%u,\"bug\":%u,\"timeout\":%u,\"crash\":%u}%s\n",
                    bias_name((ContactBias)b), cov_bias[b].verified_ok, cov_bias[b].fail_closed,
                    cov_bias[b].cert_bug, cov_bias[b].timeout_hang, cov_bias[b].crash_asan,
                    (b + 1u < (u32)BIAS_COUNT) ? "," : "");
        }
        fprintf(sfp, "  },\n  \"coverage_by_op\": {\n");
        for (u32 o = 0; o < (u32)OP_COUNT; o++) {
            fprintf(sfp, "    \"%s\": {\"ok\":%u,\"fail_closed\":%u,\"bug\":%u,\"timeout\":%u,\"crash\":%u}%s\n",
                    op_name((OpKind)o), cov_op[o].verified_ok, cov_op[o].fail_closed,
                    cov_op[o].cert_bug, cov_op[o].timeout_hang, cov_op[o].crash_asan,
                    (o + 1u < (u32)OP_COUNT) ? "," : "");
        }
        static const char *const snames[7] = { "none", "PLANE", "CYLINDER", "SPHERE", "CONE", "TORUS", "HYPERBOLOID" };
        fprintf(sfp, "  },\n  \"coverage_by_surface\": {\n");
        for (u32 sk = 1u; sk <= 6u; sk++) {
            fprintf(sfp, "    \"%s\": {\"ok\":%u,\"fail_closed\":%u,\"bug\":%u,\"timeout\":%u,\"crash\":%u}%s\n",
                    snames[sk], cov_surf[sk].verified_ok, cov_surf[sk].fail_closed,
                    cov_surf[sk].cert_bug, cov_surf[sk].timeout_hang, cov_surf[sk].crash_asan,
                    (sk < 6u) ? "," : "");
        }
        fprintf(sfp, "  },\n  \"coverage_surf_x_contact\": {\n");
        for (u32 sk = 1u; sk <= 6u; sk++) {
            fprintf(sfp, "    \"%s\": {", snames[sk]);
            for (u32 b = 0; b < (u32)BIAS_COUNT; b++) {
                const CovCell *cc = &cov_surf_contact[sk][b];
                fprintf(sfp, "\"%s\":[%u,%u,%u,%u,%u]%s",
                        bias_name((ContactBias)b), cc->verified_ok, cc->fail_closed,
                        cc->cert_bug, cc->timeout_hang, cc->crash_asan,
                        (b + 1u < (u32)BIAS_COUNT) ? "," : "");
            }
            fprintf(sfp, "}%s\n", (sk < 6u) ? "," : "");
        }
        fprintf(sfp, "  },\n  \"coverage_contact_x_op\": {\n");
        for (u32 b = 0; b < (u32)BIAS_COUNT; b++) {
            fprintf(sfp, "    \"%s\": {", bias_name((ContactBias)b));
            for (u32 o = 0; o < (u32)OP_COUNT; o++) {
                const CovCell *cc = &cov_contact_op[b][o];
                fprintf(sfp, "\"%s\":[%u,%u,%u,%u,%u]%s",
                        op_name((OpKind)o), cc->verified_ok, cc->fail_closed,
                        cc->cert_bug, cc->timeout_hang, cc->crash_asan,
                        (o + 1u < (u32)OP_COUNT) ? "," : "");
            }
            fprintf(sfp, "}%s\n", (b + 1u < (u32)BIAS_COUNT) ? "," : "");
        }
        fprintf(sfp, "  },\n  \"findings\": [\n");
        for (u32 i = 0; i < n_fails; i++) {
            const SeedResult *f = &fails[i];
            fprintf(sfp, "    {\"seed\":%llu,\"classification\":\"%s\",\"fail_step\":%d,"
                         "\"last_bias\":\"%s\",\"last_op\":\"%s\",\"trace_path\":",
                    (unsigned long long)f->seed, class_name(f->cls), f->fail_step,
                    bias_name((ContactBias)f->last_bias), op_name((OpKind)f->last_op));
            fprint_json_str(sfp, f->trace_path);
            fprintf(sfp, ",\"step_path\":");
            fprint_json_str(sfp, f->step_path);
            fprintf(sfp, ",\"fail_reason\":");
            fprint_json_str(sfp, f->fail_reason);
            fprintf(sfp, "}%s\n", (i + 1u < n_fails) ? "," : "");
        }
        fprintf(sfp, "  ]\n}\n");
        fclose(sfp);
    }

    char x64_buf[256];
    brep_x64_stats_snprint(&total_x64, x64_buf, sizeof(x64_buf));
    printf("\n=== Stateful CSG Fuzzer Summary (%u seeds, %u jobs, %.2fs) ===\n", n_seeds, jobs, elapsed);
    printf("  VERIFIED_OK             : %u\n", cnt_ok);
    printf("  FAIL_CLOSED_UNSUPPORTED : %u\n", cnt_fc);
    printf("  CERT_CAUGHT_PRODUCER_BUG: %u\n", cnt_bug);
    printf("  TIMEOUT_HANG            : %u\n", cnt_to);
    printf("  CRASH/ASAN              : %u\n", cnt_crash);
    printf("  STEP Exported (OCCT)    : %u -> %s\n", n_manifest, manifest_path);
    printf("  Live Verified x86-64    : %s\n", x64_buf);
    printf("  Summary JSON            : %s\n", sum_path);

    free(fails);
    free(progs);
    free(results);
    /* Exit non-zero only on CRASH/ASAN so CI reports bugs & OCCT diffs distinctly */
    return (cnt_crash > 0u) ? 1 : 0;
}
