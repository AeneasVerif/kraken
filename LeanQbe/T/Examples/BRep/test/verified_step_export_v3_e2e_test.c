/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage V4b — Live x86-64 Silicon E2E + Strict StepVerify + FreeCAD 1.1.3 Suite
 * for `NativeBRepStepExportV3` (33 pure-GPR fns / 15 exported symbols, <= std3, 0 sorry, 0 relocs):
 *
 * Exercises live verified SysV x86-64 machine code (`leanqbe_brep_stepv3_export` + all 14 helpers):
 *   1. Rectangular Box across ALL 4 `flags` combinations (`AP214 Ed.3` / `AP242` x `scale6` / `scale3`)
 *   2. Closed Analytic Cylinder (`CYLINDRICAL_SURFACE` + `PLANE` + `CIRCLE` + `LINE`, AP214 & AP242)
 *   3. Closed Analytic 8-Octant Sphere (`SPHERICAL_SURFACE` + 90-deg `CIRCLE` edges)
 *   4. Closed Analytic Conical Frustum (`CONICAL_SURFACE` + `PLANE` + `CIRCLE` + `LINE`)
 *   5. Closed Analytic Non-Spindle Torus (`TOROIDAL_SURFACE` 2x2 patches + `CIRCLE`)
 *   6. Oblique (7,24,25) Beveled Cylinder (12-arc `ELLIPSE` a=5.0 >= b=4.8 + `CYLINDRICAL_SURFACE` + `PLANE`)
 *   7. Exact Rational NURBS Cylinder (strictly ASCII-sorted `RATIONAL_B_SPLINE_CURVE` complex entity
 *      with Pythagorean (7,24,25) R=6, exact weight w=0.96 + `CIRCLE` + `LINE` + 2D `PCURVE`)
 *   8. Box with Exact Degree-3 `B_SPLINE_CURVE_WITH_KNOTS` + Dual 2D `PCURVE` + `SURFACE_CURVE`
 *   9. Quartic Curved SSI Boolean Solid: `Sphere(R=10) - OffcenterCyl(x0=4, r=2)` with 120 clamped
 *      cubic `B_SPLINE_CURVE_WITH_KNOTS` intersection arcs (`M=60` per loop) + 240 dual 2D `PCURVE`s
 *  10. Hollow Box Cavity via `BREP_WITH_VOIDS` + AIC 514 `WR5` (`ORIENTED_CLOSED_SHELL('',*,#c,.F.)`)
 *  11. Multi-Solid `ADVANCED_BREP_SHAPE_REPRESENTATION` (`MANIFOLD_SOLID_BREP` + `BREP_WITH_VOIDS`)
 *  12. Adversarial Fail-Closed Negative Suite (20 cases) + Direct Unit Checks of All 14 Helpers
 *
 * Every valid emitted STEP file is cross-checked on-disk by live verified x86-64
 * `NativeBRepStepVerify --strict` (`flags = BREP_STEPV_FLAG_STRICT = 1`) and registered in
 * `<step-dir>/manifest.json` for FreeCAD 1.1.3 / OCCT 7.9 `BRepCheck=OK + BOPCheck=OK`.
 */

#include "brep_step_export_v3_proto.h"
#ifndef BREP_EXPECT_WEAK_UNLINKED
#include "brep_step_v2_proto.h"
#endif

#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t  u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t  i64;

#define PI_C 3.14159265358979323846
#define S6(x) ((i64)llround((double)(x) * 1000000.0))
#define U6(x) ((u64)llround((double)(x) * 1000000.0))
#define S3(x) ((i64)llround((double)(x) * 1000.0))
#define U3(x) ((u64)llround((double)(x) * 1000.0))

static int g_pass = 0;
static int g_fail = 0;

static void check(bool cond, const char *msg) {
    if (cond) {
        g_pass++;
        printf("  [PASS] %s\n", msg);
    } else {
        g_fail++;
        fprintf(stderr, "  [FAIL] %s\n", msg);
    }
}

#if defined(BREP_EXPECT_WEAK_UNLINKED)
int main(void) {
    printf("=== Stage V4b NativeBRepStepExportV3 Weak-Link Unlinked Check ===\n");
    check(leanqbe_brep_stepv3_export == NULL, "weak leanqbe_brep_stepv3_export == NULL when unlinked");
    check(leanqbe_brep_stepv3_check_ax2 == NULL, "weak leanqbe_brep_stepv3_check_ax2 == NULL when unlinked");
    check(leanqbe_brep_stepv3_validate_bspline == NULL,
          "weak leanqbe_brep_stepv3_validate_bspline == NULL when unlinked");
    check(leanqbe_brep_stepv3_emit_solids_absr == NULL,
          "weak leanqbe_brep_stepv3_emit_solids_absr == NULL when unlinked");
    printf("Weak-link summary: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
#else

typedef struct {
    char   name[128];
    char   fname[128];
    double exp_vol;
    double rel_tol;
    int    exp_solids;
    int    exp_shells;
    int    exp_faces;
    double max_geom_tol;
} ManifestCase;

static ManifestCase g_cases[64];
static u32 g_n_cases = 0u;
static const char *g_step_dir = "/tmp/brep_v4b/e2e_step";

static void record_manifest(const char *name, const char *fname, double exp_vol,
                            double rel_tol, int exp_solids, int exp_shells,
                            int exp_faces, double max_geom_tol) {
    if (g_n_cases >= 64u) return;
    ManifestCase *c = &g_cases[g_n_cases++];
    snprintf(c->name, sizeof(c->name), "%s", name);
    snprintf(c->fname, sizeof(c->fname), "%s", fname);
    c->exp_vol = exp_vol;
    c->rel_tol = rel_tol;
    c->exp_solids = exp_solids;
    c->exp_shells = exp_shells;
    c->exp_faces = exp_faces;
    c->max_geom_tol = max_geom_tol;
}

static void write_manifest(void) {
    char mpath[512];
    snprintf(mpath, sizeof(mpath), "%s/manifest.json", g_step_dir);
    FILE *fp = fopen(mpath, "wb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot write manifest %s\n", mpath);
        g_fail++;
        return;
    }
    fprintf(fp, "{\n  \"cases\": [\n");
    for (u32 i = 0u; i < g_n_cases; i++) {
        const ManifestCase *c = &g_cases[i];
        fprintf(fp,
                "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.12f, "
                "\"rel_tol\": %.6g, \"expected_solids\": %d, \"expected_shells\": %d, "
                "\"expected_faces\": %d, \"max_geom_tol\": %.6g}%s\n",
                c->name, c->fname, c->exp_vol, c->rel_tol, c->exp_solids, c->exp_shells,
                c->exp_faces, c->max_geom_tol, (i + 1u < g_n_cases) ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    printf("Wrote FreeCAD manifest (%u STEP files) -> %s\n", g_n_cases, mpath);
}

/* ============================================================================
 * 1. Reusable Scene Builder (Guarantees Contiguous Partitions + Twin Involution)
 * ============================================================================ */

#define SB_MAX_VERTS   256u
#define SB_MAX_CTRL    1024u
#define SB_MAX_KNOTS   2048u
#define SB_MAX_P2      2048u
#define SB_MAX_PC      256u
#define SB_MAX_EDGES   256u
#define SB_MAX_HES     512u
#define SB_MAX_LOOPS   128u
#define SB_MAX_FACES   128u
#define SB_MAX_SHELLS  16u
#define SB_MAX_SOLIDS  16u

typedef struct {
    BrepStepV3Vert   verts[SB_MAX_VERTS];
    u32              n_verts;
    BrepStepV3CtrlPt ctrl_pts[SB_MAX_CTRL];
    u32              n_ctrl_pts;
    BrepStepV3Knot   knots[SB_MAX_KNOTS];
    u32              n_knots;
    BrepStepV3Pt2    pcurve_pts[SB_MAX_P2];
    u32              n_pcurve_pts;
    BrepStepV3Pcurve pcurves[SB_MAX_PC];
    u32              n_pcurves;
    BrepStepV3Edge   edges[SB_MAX_EDGES];
    u32              n_edges;
    BrepStepV3He     hes[SB_MAX_HES];
    u32              n_hes;
    BrepStepV3Loop   loops[SB_MAX_LOOPS];
    u32              n_loops;
    BrepStepV3Face   faces[SB_MAX_FACES];
    u32              n_faces;
    BrepStepV3Shell  shells[SB_MAX_SHELLS];
    u32              n_shells;
    BrepStepV3Solid  solids[SB_MAX_SOLIDS];
    u32              n_solids;
    u32              cur_solid;
    u32              cur_shell;
} SceneBuilder;

static BrepStepV3Vec3 mk_v3(i64 x, i64 y, i64 z) {
    BrepStepV3Vec3 v;
    v.x_s = x; v.y_s = y; v.z_s = z;
    return v;
}

static BrepStepV3Frame mk_fr(BrepStepV3Vec3 o, BrepStepV3Vec3 ax, BrepStepV3Vec3 ref) {
    BrepStepV3Frame fr;
    fr.orig = o; fr.ax = ax; fr.ref_dir = ref;
    return fr;
}

static void sb_init(SceneBuilder *sb) {
    memset(sb, 0, sizeof(*sb));
}

static u32 sb_vert(SceneBuilder *sb, i64 x, i64 y, i64 z) {
    u32 id = sb->n_verts++;
    sb->verts[id].geom_vert_id = (u64)id;
    sb->verts[id].pt = mk_v3(x, y, z);
    return id;
}

static u32 sb_edge_line(SceneBuilder *sb, u32 vs, u32 ve, i64 dx, i64 dy, i64 dz, u64 len_s) {
    u32 id = sb->n_edges++;
    BrepStepV3Edge *e = &sb->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_STEPV3_CURVE_LINE;
    e->v_start = vs;
    e->v_end = ve;
    e->frame.ax = mk_v3(dx, dy, dz);
    e->param0_s = len_s;
    return id;
}

static u32 sb_edge_line_auto(SceneBuilder *sb, u32 vs, u32 ve, u64 unit_s) {
    BrepStepV3Vec3 a = sb->verts[vs].pt;
    BrepStepV3Vec3 b = sb->verts[ve].pt;
    return sb_edge_line(sb, vs, ve, b.x_s - a.x_s, b.y_s - a.y_s, b.z_s - a.z_s, unit_s);
}

static u32 sb_edge_circle(SceneBuilder *sb, u32 vs, u32 ve, BrepStepV3Frame fr, u64 r_s) {
    u32 id = sb->n_edges++;
    BrepStepV3Edge *e = &sb->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_STEPV3_CURVE_CIRCLE;
    e->v_start = vs;
    e->v_end = ve;
    e->frame = fr;
    e->param0_s = r_s;
    return id;
}

static u32 sb_edge_ellipse(SceneBuilder *sb, u32 vs, u32 ve, BrepStepV3Frame fr,
                           u64 semi_a_s, u64 semi_b_s) {
    u32 id = sb->n_edges++;
    BrepStepV3Edge *e = &sb->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_STEPV3_CURVE_ELLIPSE;
    e->v_start = vs;
    e->v_end = ve;
    e->frame = fr;
    e->param0_s = semi_a_s;
    e->param1_s = semi_b_s;
    return id;
}

static u32 sb_edge_bspline(SceneBuilder *sb, u32 vs, u32 ve, u32 kind, u32 deg,
                           const BrepStepV3CtrlPt *cpts, u32 nc,
                           const BrepStepV3Knot *kns, u32 nk) {
    u32 id = sb->n_edges++;
    BrepStepV3Edge *e = &sb->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = kind;
    e->v_start = vs;
    e->v_end = ve;
    e->bs_deg = deg;
    e->bs_ctrl_st = sb->n_ctrl_pts;
    e->bs_ctrl_cnt = nc;
    e->bs_knot_st = sb->n_knots;
    e->bs_knot_cnt = nk;
    for (u32 i = 0u; i < nc; i++) sb->ctrl_pts[sb->n_ctrl_pts++] = cpts[i];
    for (u32 j = 0u; j < nk; j++) sb->knots[sb->n_knots++] = kns[j];
    return id;
}

static void sb_edge_add_pcurve(SceneBuilder *sb, u32 eid, u32 face_id, u32 deg,
                               const BrepStepV3Pt2 *pts2, u32 np,
                               const BrepStepV3Knot *kns, u32 nk) {
    BrepStepV3Edge *e = &sb->edges[eid];
    u32 pid = sb->n_pcurves++;
    if (e->pc_cnt == 0u) e->pc_start = pid;
    e->pc_cnt++;
    BrepStepV3Pcurve *pc = &sb->pcurves[pid];
    memset(pc, 0, sizeof(*pc));
    pc->face_id = face_id;
    pc->deg = deg;
    pc->pt_start = sb->n_pcurve_pts;
    pc->pt_cnt = np;
    pc->knot_start = sb->n_knots;
    pc->knot_cnt = nk;
    for (u32 i = 0u; i < np; i++) sb->pcurve_pts[sb->n_pcurve_pts++] = pts2[i];
    for (u32 j = 0u; j < nk; j++) sb->knots[sb->n_knots++] = kns[j];
}

static u32 sb_begin_solid(SceneBuilder *sb) {
    u32 id = sb->n_solids++;
    sb->solids[id].solid_id = id;
    sb->solids[id].shell_start = sb->n_shells;
    sb->solids[id].shell_cnt = 0u;
    sb->solids[id].pad = 0u;
    sb->cur_solid = id;
    return id;
}

static u32 sb_begin_shell(SceneBuilder *sb, u32 is_void) {
    u32 id = sb->n_shells++;
    sb->shells[id].shell_id = id;
    sb->shells[id].solid_id = sb->cur_solid;
    sb->shells[id].is_void = is_void;
    sb->shells[id].face_start = sb->n_faces;
    sb->shells[id].face_cnt = 0u;
    sb->shells[id].pad0 = 0u;
    sb->shells[id].pad1 = 0ULL;
    sb->solids[sb->cur_solid].shell_cnt++;
    sb->cur_shell = id;
    return id;
}

/* Signed edge encoding: +(eid+1) -> sense=1 (.T.), -(eid+1) -> sense=0 (.F.). */
static u32 sb_add_face_1loop(SceneBuilder *sb, u32 surf_kind, u32 orient,
                             BrepStepV3Frame fr, u64 rmaj, u64 rmin,
                             const int *signed_edges, u32 n_se) {
    u32 fid = sb->n_faces++;
    BrepStepV3Face *f = &sb->faces[fid];
    memset(f, 0, sizeof(*f));
    f->face_id = fid;
    f->shell_id = sb->cur_shell;
    f->surf_kind = surf_kind;
    f->orient = orient;
    f->loop_start = sb->n_loops;
    f->loop_cnt = 1u;
    f->frame = fr;
    f->r_major_s = rmaj;
    f->r_minor_s = rmin;
    sb->shells[sb->cur_shell].face_cnt++;

    u32 lid = sb->n_loops++;
    u32 hs = sb->n_hes;
    sb->loops[lid].he_start = hs;
    sb->loops[lid].he_cnt = n_se;
    sb->loops[lid].is_outer = 1u;
    sb->loops[lid].face_id = fid;

    for (u32 k = 0u; k < n_se; k++) {
        int se = signed_edges[k];
        u32 eid = (u32)((se > 0 ? se : -se) - 1);
        u32 sense = (se > 0) ? 1u : 0u;
        u32 h = sb->n_hes++;
        sb->hes[h].geom_edge_id = eid;
        sb->hes[h].sense = sense;
        sb->hes[h].loop_id = lid;
        sb->hes[h].twin = 0u;
        sb->hes[h].next = hs + ((k + 1u) % n_se);
        sb->hes[h].prev = hs + ((k + n_se - 1u) % n_se);
        sb->hes[h].shell_id = sb->cur_shell;
        sb->hes[h].pad = 0u;
    }
    return fid;
}

static BrepStepV3Desc sb_finalize(SceneBuilder *sb, u64 flags) {
    for (u32 h = 0u; h < sb->n_hes; h++) {
        u32 eid = sb->hes[h].geom_edge_id;
        if (sb->hes[h].sense == 1u) sb->edges[eid].he_pos = h;
        else                        sb->edges[eid].he_neg = h;
    }
    for (u32 e = 0u; e < sb->n_edges; e++) {
        u32 hp = sb->edges[e].he_pos;
        u32 hn = sb->edges[e].he_neg;
        sb->hes[hp].twin = hn;
        sb->hes[hn].twin = hp;
    }
    BrepStepV3Desc d;
    memset(&d, 0, sizeof(d));
    d.verts = sb->verts;           d.n_verts = sb->n_verts;
    d.ctrl_pts = sb->ctrl_pts;     d.n_ctrl_pts = sb->n_ctrl_pts;
    d.knots = sb->knots;           d.n_knots = sb->n_knots;
    d.pcurve_pts = sb->pcurve_pts; d.n_pcurve_pts = sb->n_pcurve_pts;
    d.pcurves = sb->pcurves;       d.n_pcurves = sb->n_pcurves;
    d.edges = sb->edges;           d.n_edges = sb->n_edges;
    d.hes = sb->hes;               d.n_hes = sb->n_hes;
    d.loops = sb->loops;           d.n_loops = sb->n_loops;
    d.faces = sb->faces;           d.n_faces = sb->n_faces;
    d.shells = sb->shells;         d.n_shells = sb->n_shells;
    d.solids = sb->solids;         d.n_solids = sb->n_solids;
    d.flags = flags;
    return d;
}

/* ============================================================================
 * 2. Common Export + Strict StepVerify Cross-Check Helper
 * ============================================================================ */

static u8 g_step_buf[512 * 1024];
static BrepStepVSlot g_vslots[65536];

static u64 export_verify_and_save(const BrepStepV3Desc *desc, const char *name,
                                  const char *fname, double exp_vol, double rel_tol,
                                  int exp_solids, int exp_shells, int exp_faces,
                                  double max_geom_tol, const char *must_contain) {
    u64 out_len = 0ULL;
    u64 rc = leanqbe_brep_stepv3_export(desc, g_step_buf, sizeof(g_step_buf), &out_len);
    bool ok = (rc == BREP_STEPV3_OK && out_len > 100ULL && out_len < sizeof(g_step_buf));

    /* Check exact schema string matches flags bit 0 */
    bool is_ap242 = ((desc->flags & 1ULL) != 0ULL);
    g_step_buf[out_len < sizeof(g_step_buf) ? out_len : sizeof(g_step_buf) - 1u] = 0u;
    const char *want_schema = is_ap242
        ? "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }"
        : "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }";
    bool schema_ok = ok && (strstr((const char *)g_step_buf, want_schema) != NULL);
    bool pat_ok = ok && (!must_contain || strstr((const char *)g_step_buf, must_contain) != NULL);

    /* Cross-verify emitted raw bytes with live verified x86-64 NativeBRepStepVerify --strict! */
    BrepStepVerifyDesc vd;
    memset(&vd, 0, sizeof(vd));
    vd.buf = g_step_buf;
    vd.len = out_len;
    vd.slots = g_vslots;
    vd.max_slots = 65536ULL;
    vd.flags = BREP_STEPV_FLAG_STRICT;
    u64 vrc = ok ? leanqbe_brep_step_verify_bytes(&vd) : 0ULL;
    bool ver_ok = (vrc == 1ULL && vd.err_code == 0ULL);

    /* Write on-disk .step file for FreeCAD 1.1.3 / OCCT 7.9 */
    char path[512];
    snprintf(path, sizeof(path), "%s/%s", g_step_dir, fname);
    bool io_ok = false;
    if (ok) {
        FILE *fp = fopen(path, "wb");
        if (fp) {
            io_ok = (fwrite(g_step_buf, 1u, (size_t)out_len, fp) == (size_t)out_len);
            if (fclose(fp) != 0) io_ok = false;
        }
    }

    char msg[256];
    snprintf(msg, sizeof(msg), "%s (%s, s%d, %" PRIu64 " B, StepVerify --strict err=%" PRIu64 ")",
             name, is_ap242 ? "AP242" : "AP214",
             ((desc->flags & 2ULL) != 0ULL) ? 3 : 6, out_len, vd.err_code);
    if (!(ok && schema_ok && pat_ok && ver_ok && io_ok)) {
        fprintf(stderr, "    detail: rc=%" PRIu64 " len=%" PRIu64 " schema=%d pat=%d vrc=%" PRIu64
                " verr=%" PRIu64 " io=%d\n",
                rc, out_len, schema_ok ? 1 : 0, pat_ok ? 1 : 0, vrc, vd.err_code, io_ok ? 1 : 0);
    }
    check(ok && schema_ok && pat_ok && ver_ok && io_ok, msg);

    if (ok && io_ok) {
        record_manifest(name, fname, exp_vol, rel_tol, exp_solids, exp_shells,
                        exp_faces, max_geom_tol);
    }
    return out_len;
}

/* ============================================================================
 * 3. Parametric Solid Builders
 * ============================================================================ */

/* Append an outward-pointing closed box shell [x0,x1] x [y0,y1] x [z0,z1] into current solid. */
static void sb_append_box_shell(SceneBuilder *sb, i64 x0, i64 y0, i64 z0,
                                i64 x1, i64 y1, i64 z1, i64 unit_s, u32 is_void,
                                u32 *out_e0, u32 *out_f_bot, u32 *out_f_front) {
    sb_begin_shell(sb, is_void);
    u32 v0 = sb_vert(sb, x0, y0, z0);
    u32 v1 = sb_vert(sb, x1, y0, z0);
    u32 v2 = sb_vert(sb, x1, y1, z0);
    u32 v3 = sb_vert(sb, x0, y1, z0);
    u32 v4 = sb_vert(sb, x0, y0, z1);
    u32 v5 = sb_vert(sb, x1, y0, z1);
    u32 v6 = sb_vert(sb, x1, y1, z1);
    u32 v7 = sb_vert(sb, x0, y1, z1);

    /* 12 edges */
    u32 e0  = sb_edge_line_auto(sb, v0, v1, (u64)unit_s); /* bottom front  +x */
    u32 e1  = sb_edge_line_auto(sb, v1, v2, (u64)unit_s); /* bottom right  +y */
    u32 e2  = sb_edge_line_auto(sb, v2, v3, (u64)unit_s); /* bottom back   -x */
    u32 e3  = sb_edge_line_auto(sb, v3, v0, (u64)unit_s); /* bottom left   -y */
    u32 e4  = sb_edge_line_auto(sb, v4, v5, (u64)unit_s); /* top front     +x */
    u32 e5  = sb_edge_line_auto(sb, v5, v6, (u64)unit_s); /* top right     +y */
    u32 e6  = sb_edge_line_auto(sb, v6, v7, (u64)unit_s); /* top back      -x */
    u32 e7  = sb_edge_line_auto(sb, v7, v4, (u64)unit_s); /* top left      -y */
    u32 e8  = sb_edge_line_auto(sb, v0, v4, (u64)unit_s); /* vert (x0,y0)  +z */
    u32 e9  = sb_edge_line_auto(sb, v1, v5, (u64)unit_s); /* vert (x1,y0)  +z */
    u32 e10 = sb_edge_line_auto(sb, v2, v6, (u64)unit_s); /* vert (x1,y1)  +z */
    u32 e11 = sb_edge_line_auto(sb, v3, v7, (u64)unit_s); /* vert (x0,y1)  +z */
    if (out_e0) *out_e0 = e0;

    /* 6 outward-facing planar faces (CCW viewed from outside) */
    int l_bot[4]   = { -(int)(e3+1), -(int)(e2+1), -(int)(e1+1), -(int)(e0+1) };
    int l_top[4]   = {  (int)(e4+1),  (int)(e5+1),  (int)(e6+1),  (int)(e7+1) };
    int l_front[4] = {  (int)(e0+1),  (int)(e9+1), -(int)(e4+1), -(int)(e8+1) };
    int l_back[4]  = {  (int)(e2+1),  (int)(e11+1),-(int)(e6+1), -(int)(e10+1)};
    int l_left[4]  = {  (int)(e3+1),  (int)(e8+1), -(int)(e7+1), -(int)(e11+1)};
    int l_right[4] = {  (int)(e1+1),  (int)(e10+1),-(int)(e5+1), -(int)(e9+1) };

    u32 f_bot = sb_add_face_1loop(
        sb, BREP_STEPV3_SURF_PLANE, 1u,
        mk_fr(mk_v3(x0, y0, z0), mk_v3(0, 0, -unit_s), mk_v3(unit_s, 0, 0)),
        0ULL, 0ULL, l_bot, 4u);
    sb_add_face_1loop(
        sb, BREP_STEPV3_SURF_PLANE, 1u,
        mk_fr(mk_v3(x0, y0, z1), mk_v3(0, 0, unit_s), mk_v3(unit_s, 0, 0)),
        0ULL, 0ULL, l_top, 4u);
    u32 f_front = sb_add_face_1loop(
        sb, BREP_STEPV3_SURF_PLANE, 1u,
        mk_fr(mk_v3(x0, y0, z0), mk_v3(0, -unit_s, 0), mk_v3(unit_s, 0, 0)),
        0ULL, 0ULL, l_front, 4u);
    sb_add_face_1loop(
        sb, BREP_STEPV3_SURF_PLANE, 1u,
        mk_fr(mk_v3(x0, y1, z0), mk_v3(0, unit_s, 0), mk_v3(-unit_s, 0, 0)),
        0ULL, 0ULL, l_back, 4u);
    sb_add_face_1loop(
        sb, BREP_STEPV3_SURF_PLANE, 1u,
        mk_fr(mk_v3(x0, y0, z0), mk_v3(-unit_s, 0, 0), mk_v3(0, -unit_s, 0)),
        0ULL, 0ULL, l_left, 4u);
    sb_add_face_1loop(
        sb, BREP_STEPV3_SURF_PLANE, 1u,
        mk_fr(mk_v3(x1, y0, z0), mk_v3(unit_s, 0, 0), mk_v3(0, unit_s, 0)),
        0ULL, 0ULL, l_right, 4u);
    if (out_f_bot) *out_f_bot = f_bot;
    if (out_f_front) *out_f_front = f_front;
}

/* ============================================================================
 * 4. Test Suites (All 5 Surfaces, All 5 Curve Kinds, PCURVE, Voids, Multi-Solid)
 * ============================================================================ */

static void test_box_all_modes(void) {
    printf("\n=== [1/11] Box (10x20x30) across all 4 flags (AP214/AP242 x scale6/scale3) ===\n");
    const u64 flag_list[4] = {
        BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6,
        BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6,
        BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE3,
        BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE3
    };
    const char *names[4] = {
        "v3_box_ap214_s6", "v3_box_ap242_s6", "v3_box_ap214_s3", "v3_box_ap242_s3"
    };
    for (int i = 0; i < 4; i++) {
        SceneBuilder sb;
        sb_init(&sb);
        sb_begin_solid(&sb);
        i64 u = ((flag_list[i] & 2ULL) != 0ULL) ? 1000LL : 1000000LL;
        sb_append_box_shell(&sb, 0, 0, 0, 10 * u, 20 * u, 30 * u, u, 0u, NULL, NULL, NULL);
        BrepStepV3Desc d = sb_finalize(&sb, flag_list[i]);
        char fname[128];
        snprintf(fname, sizeof(fname), "%s.step", names[i]);
        export_verify_and_save(&d, names[i], fname, 6000.0, 1e-6, 1, 1, 6, 1e-7,
                               "PARAMETRIC_REPRESENTATION_CONTEXT");
    }
}

static void test_analytic_cylinder(void) {
    printf("\n=== [2/11] Analytic Cylinder (R=8, H=15, CYLINDRICAL_SURFACE + CIRCLE) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    sb_begin_shell(&sb, 0u);
    i64 R = S6(8.0), H = S6(15.0), U = S6(1.0);
    u32 vb0 = sb_vert(&sb,  R, 0, 0);
    u32 vb1 = sb_vert(&sb, -R, 0, 0);
    u32 vt0 = sb_vert(&sb,  R, 0, H);
    u32 vt1 = sb_vert(&sb, -R, 0, H);

    BrepStepV3Frame fr_bot = mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    BrepStepV3Frame fr_top = mk_fr(mk_v3(0, 0, H), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    /* Bottom & top circles split at x = +/-R, CCW around +Z */
    u32 eb_pos = sb_edge_circle(&sb, vb0, vb1, fr_bot, (u64)R);
    u32 eb_neg = sb_edge_circle(&sb, vb1, vb0, fr_bot, (u64)R);
    u32 et_pos = sb_edge_circle(&sb, vt0, vt1, fr_top, (u64)R);
    u32 et_neg = sb_edge_circle(&sb, vt1, vt0, fr_top, (u64)R);
    u32 ev0    = sb_edge_line_auto(&sb, vb0, vt0, (u64)U);
    u32 ev1    = sb_edge_line_auto(&sb, vb1, vt1, (u64)U);

    int l_bot[2]  = { -(int)(eb_neg+1), -(int)(eb_pos+1) };
    int l_top[2]  = {  (int)(et_pos+1),  (int)(et_neg+1) };
    int l_cpos[4] = {  (int)(eb_pos+1),  (int)(ev1+1), -(int)(et_pos+1), -(int)(ev0+1) };
    int l_cneg[4] = {  (int)(eb_neg+1),  (int)(ev0+1), -(int)(et_neg+1), -(int)(ev1+1) };

    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_PLANE, 1u,
                      mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, -U), mk_v3(U, 0, 0)),
                      0ULL, 0ULL, l_bot, 2u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_PLANE, 1u,
                      mk_fr(mk_v3(0, 0, H), mk_v3(0, 0, U), mk_v3(U, 0, 0)),
                      0ULL, 0ULL, l_top, 2u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CYLINDER, 1u, fr_bot, (u64)R, 0ULL, l_cpos, 4u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CYLINDER, 1u, fr_bot, (u64)R, 0ULL, l_cneg, 4u);

    double vol = PI_C * 8.0 * 8.0 * 15.0;
    BrepStepV3Desc d1 = sb_finalize(&sb, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d1, "v3_cyl_ap214", "v3_cyl_ap214.step", vol, 1e-6, 1, 1, 4, 1e-7,
                           "CYLINDRICAL_SURFACE");
    BrepStepV3Desc d2 = sb_finalize(&sb, BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d2, "v3_cyl_ap242", "v3_cyl_ap242.step", vol, 1e-6, 1, 1, 4, 1e-7,
                           "CYLINDRICAL_SURFACE");
}

static void test_analytic_sphere(void) {
    printf("\n=== [3/11] Analytic 8-Octant Sphere (R=10, SPHERICAL_SURFACE + 12 CIRCLE arcs) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    sb_begin_shell(&sb, 0u);
    i64 R = S6(10.0), U = S6(1.0);
    u32 vpx = sb_vert(&sb,  R, 0, 0);
    u32 vpy = sb_vert(&sb, 0,  R, 0);
    u32 vnx = sb_vert(&sb, -R, 0, 0);
    u32 vny = sb_vert(&sb, 0, -R, 0);
    u32 vpz = sb_vert(&sb, 0, 0,  R);
    u32 vnz = sb_vert(&sb, 0, 0, -R);

    BrepStepV3Vec3 o = mk_v3(0, 0, 0);
    BrepStepV3Frame f_eq  = mk_fr(o, mk_v3(0, 0, U), mk_v3(U, 0, 0));
    /* Equator quarter-circles CCW around +Z */
    u32 eq0 = sb_edge_circle(&sb, vpx, vpy, f_eq, (u64)R);
    u32 eq1 = sb_edge_circle(&sb, vpy, vnx, f_eq, (u64)R);
    u32 eq2 = sb_edge_circle(&sb, vnx, vny, f_eq, (u64)R);
    u32 eq3 = sb_edge_circle(&sb, vny, vpx, f_eq, (u64)R);

    /* Upper meridians: from equator (+x,+y,-x,-y) UP to +z (CCW around ax = ref x +z) */
    /* +x -> +z: ax = (+1,0,0) x (0,0,1) = (0,-1,0) */
    BrepStepV3Frame fm_px = mk_fr(o, mk_v3(0, -U, 0), mk_v3(U, 0, 0));
    /* +y -> +z: ax = (0,+1,0) x (0,0,1) = (+1,0,0) */
    BrepStepV3Frame fm_py = mk_fr(o, mk_v3(U, 0, 0), mk_v3(0, U, 0));
    /* -x -> +z: ax = (-1,0,0) x (0,0,1) = (0,+1,0) */
    BrepStepV3Frame fm_nx = mk_fr(o, mk_v3(0, U, 0), mk_v3(-U, 0, 0));
    /* -y -> +z: ax = (0,-1,0) x (0,0,1) = (-1,0,0) */
    BrepStepV3Frame fm_ny = mk_fr(o, mk_v3(-U, 0, 0), mk_v3(0, -U, 0));

    u32 mu0 = sb_edge_circle(&sb, vpx, vpz, fm_px, (u64)R);
    u32 mu1 = sb_edge_circle(&sb, vpy, vpz, fm_py, (u64)R);
    u32 mu2 = sb_edge_circle(&sb, vnx, vpz, fm_nx, (u64)R);
    u32 mu3 = sb_edge_circle(&sb, vny, vpz, fm_ny, (u64)R);

    /* Lower meridians: from -z UP to equator (+x,+y,-x,-y) using same frames (t in [-pi/2, 0]) */
    u32 ml0 = sb_edge_circle(&sb, vnz, vpx, fm_px, (u64)R);
    u32 ml1 = sb_edge_circle(&sb, vnz, vpy, fm_py, (u64)R);
    u32 ml2 = sb_edge_circle(&sb, vnz, vnx, fm_nx, (u64)R);
    u32 ml3 = sb_edge_circle(&sb, vnz, vny, fm_ny, (u64)R);

    /* 4 upper octants (CCW viewed from outside: eq_i -> +mu_{i+1} -> -mu_i) */
    u32 eqs[4] = { eq0, eq1, eq2, eq3 };
    u32 mus[4] = { mu0, mu1, mu2, mu3 };
    u32 mls[4] = { ml0, ml1, ml2, ml3 };
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lu[3] = {  (int)(eqs[i]+1),  (int)(mus[j]+1), -(int)(mus[i]+1) };
        sb_add_face_1loop(&sb, BREP_STEPV3_SURF_SPHERE, 1u, f_eq, (u64)R, 0ULL, lu, 3u);
    }
    /* 4 lower octants (CCW viewed from outside: -eq_i -> -ml_i -> +ml_{i+1}) */
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int ll[3] = { -(int)(eqs[i]+1), -(int)(mls[i]+1),  (int)(mls[j]+1) };
        sb_add_face_1loop(&sb, BREP_STEPV3_SURF_SPHERE, 1u, f_eq, (u64)R, 0ULL, ll, 3u);
    }

    double vol = (4.0 / 3.0) * PI_C * 1000.0;
    BrepStepV3Desc d = sb_finalize(&sb, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d, "v3_sphere_ap214", "v3_sphere_ap214.step", vol, 1e-6,
                           1, 1, 8, 1e-7, "SPHERICAL_SURFACE");
}

static void test_analytic_cone_frustum(void) {
    printf("\n=== [4/11] Analytic Conical Frustum (R0=5, H=4, alpha=0.5 rad, CONICAL_SURFACE) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    sb_begin_shell(&sb, 0u);
    double r0_d = 5.0, h_d = 4.0, alpha_d = 0.5;
    double r1_d = r0_d + h_d * tan(alpha_d); /* 7.185209959... -> rounds to 7.185210 (err 4.06e-8) */
    i64 R0 = S6(r0_d), R1 = S6(r1_d), H = S6(h_d), U = S6(1.0);
    u64 ANG = U6(alpha_d);

    u32 vb0 = sb_vert(&sb,  R0, 0, 0);
    u32 vb1 = sb_vert(&sb, -R0, 0, 0);
    u32 vt0 = sb_vert(&sb,  R1, 0, H);
    u32 vt1 = sb_vert(&sb, -R1, 0, H);

    BrepStepV3Frame fr_bot = mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    BrepStepV3Frame fr_top = mk_fr(mk_v3(0, 0, H), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    u32 eb_pos = sb_edge_circle(&sb, vb0, vb1, fr_bot, (u64)R0);
    u32 eb_neg = sb_edge_circle(&sb, vb1, vb0, fr_bot, (u64)R0);
    u32 et_pos = sb_edge_circle(&sb, vt0, vt1, fr_top, (u64)R1);
    u32 et_neg = sb_edge_circle(&sb, vt1, vt0, fr_top, (u64)R1);
    u32 ev0    = sb_edge_line_auto(&sb, vb0, vt0, (u64)U);
    u32 ev1    = sb_edge_line_auto(&sb, vb1, vt1, (u64)U);

    int l_bot[2]  = { -(int)(eb_neg+1), -(int)(eb_pos+1) };
    int l_top[2]  = {  (int)(et_pos+1),  (int)(et_neg+1) };
    int l_cpos[4] = {  (int)(eb_pos+1),  (int)(ev1+1), -(int)(et_pos+1), -(int)(ev0+1) };
    int l_cneg[4] = {  (int)(eb_neg+1),  (int)(ev0+1), -(int)(et_neg+1), -(int)(ev1+1) };

    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_PLANE, 1u,
                      mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, -U), mk_v3(U, 0, 0)),
                      0ULL, 0ULL, l_bot, 2u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_PLANE, 1u,
                      mk_fr(mk_v3(0, 0, H), mk_v3(0, 0, U), mk_v3(U, 0, 0)),
                      0ULL, 0ULL, l_top, 2u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CONE, 1u, fr_bot, (u64)R0, ANG, l_cpos, 4u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CONE, 1u, fr_bot, (u64)R0, ANG, l_cneg, 4u);

    double vol = (PI_C * h_d / 3.0) * (r0_d * r0_d + r0_d * r1_d + r1_d * r1_d);
    BrepStepV3Desc d = sb_finalize(&sb, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d, "v3_cone_frustum_ap214", "v3_cone_frustum_ap214.step", vol, 1e-6,
                           1, 1, 4, 1e-7, "CONICAL_SURFACE");
}

static void test_analytic_torus(void) {
    printf("\n=== [5/11] Analytic Non-Spindle Torus (R=10, r=3, TOROIDAL_SURFACE 2x2) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    sb_begin_shell(&sb, 0u);
    i64 Rm = S6(10.0), rm = S6(3.0), U = S6(1.0);
    i64 Ro = Rm + rm, Ri = Rm - rm; /* 13 and 7 */

    u32 v00 = sb_vert(&sb,  Ro, 0, 0); /* u=0,  v=0  */
    u32 v01 = sb_vert(&sb,  Ri, 0, 0); /* u=0,  v=pi */
    u32 v10 = sb_vert(&sb, -Ro, 0, 0); /* u=pi, v=0  */
    u32 v11 = sb_vert(&sb, -Ri, 0, 0); /* u=pi, v=pi */

    BrepStepV3Frame fr_z = mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    /* Minor circle at u=0: center (10,0,0), ref=(+1,0,0), ydir=(0,0,+1) -> ax=(0,-1,0) */
    BrepStepV3Frame fr_m0 = mk_fr(mk_v3(Rm, 0, 0), mk_v3(0, -U, 0), mk_v3(U, 0, 0));
    /* Minor circle at u=pi: center (-10,0,0), ref=(-1,0,0), ydir=(0,0,+1) -> ax=(0,+1,0) */
    BrepStepV3Frame fr_m1 = mk_fr(mk_v3(-Rm, 0, 0), mk_v3(0, U, 0), mk_v3(-U, 0, 0));

    /* 4 major semicircle edges (CCW around +Z) */
    u32 eu0_v0 = sb_edge_circle(&sb, v00, v10, fr_z, (u64)Ro); /* u: 0->pi,  v=0  */
    u32 eu1_v0 = sb_edge_circle(&sb, v10, v00, fr_z, (u64)Ro); /* u: pi->2pi,v=0  */
    u32 eu0_v1 = sb_edge_circle(&sb, v01, v11, fr_z, (u64)Ri); /* u: 0->pi,  v=pi */
    u32 eu1_v1 = sb_edge_circle(&sb, v11, v01, fr_z, (u64)Ri); /* u: pi->2pi,v=pi */

    /* 4 minor semicircle edges (+v direction) */
    u32 ev_u0_top = sb_edge_circle(&sb, v00, v01, fr_m0, (u64)rm); /* u=0,  v: 0->pi  */
    u32 ev_u0_bot = sb_edge_circle(&sb, v01, v00, fr_m0, (u64)rm); /* u=0,  v: pi->2pi*/
    u32 ev_u1_top = sb_edge_circle(&sb, v10, v11, fr_m1, (u64)rm); /* u=pi, v: 0->pi  */
    u32 ev_u1_bot = sb_edge_circle(&sb, v11, v10, fr_m1, (u64)rm); /* u=pi, v: pi->2pi*/

    /* 4 patches CCW in (u,v): (+u at v0, +v at u1, -u at v1, -v at u0) */
    int p00[4] = { (int)(eu0_v0+1), (int)(ev_u1_top+1), -(int)(eu0_v1+1), -(int)(ev_u0_top+1) };
    int p10[4] = { (int)(eu1_v0+1), (int)(ev_u0_top+1), -(int)(eu1_v1+1), -(int)(ev_u1_top+1) };
    int p01[4] = { (int)(eu0_v1+1), (int)(ev_u1_bot+1), -(int)(eu0_v0+1), -(int)(ev_u0_bot+1) };
    int p11[4] = { (int)(eu1_v1+1), (int)(ev_u0_bot+1), -(int)(eu1_v0+1), -(int)(ev_u1_bot+1) };

    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_TORUS, 1u, fr_z, (u64)Rm, (u64)rm, p00, 4u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_TORUS, 1u, fr_z, (u64)Rm, (u64)rm, p10, 4u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_TORUS, 1u, fr_z, (u64)Rm, (u64)rm, p01, 4u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_TORUS, 1u, fr_z, (u64)Rm, (u64)rm, p11, 4u);

    double vol = 2.0 * PI_C * PI_C * 10.0 * 9.0;
    BrepStepV3Desc d = sb_finalize(&sb, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d, "v3_torus_ap214", "v3_torus_ap214.step", vol, 1e-6,
                           1, 1, 4, 1e-7, "TOROIDAL_SURFACE");
}

/* Solve a clamped cubic 2D B-spline interpolating (pu_i, pv_i) on uniform [t0, t1] (N segments)
 * with exact endpoint derivatives d0, d1 (w.r.t. t), outputting N+3 2D control points & N+1 knots. */
static void build_clamped_cubic_bspline_2d(int N, double t0, double t1,
                                           const double *pu, const double *pv,
                                           const double d0[2], const double d1[2],
                                           BrepStepV3Pt2 *out_pts, BrepStepV3Knot *out_kns) {
    double dt = (t1 - t0) / (double)N;
    const double *P[2] = { pu, pv };
    double T[80];
    int n_ctrl = N + 3;
    int nt = n_ctrl + 4;
    for (int i = 0; i < 4; i++) T[i] = t0;
    for (int i = 1; i < N; i++) T[3 + i] = t0 + (double)i * dt;
    for (int i = 0; i < 4; i++) T[N + 3 + i] = t1;

    double A[68][68];
    double B[2][68];
    memset(A, 0, sizeof(A));
    memset(B, 0, sizeof(B));
    A[0][0] = 1.0;
    for (int c = 0; c < 2; c++) B[c][0] = P[c][0];
    A[1][0] = -1.0; A[1][1] = 1.0;
    for (int c = 0; c < 2; c++) B[c][1] = (dt / 3.0) * d0[c];
    for (int i = 1; i < N; i++) {
        double u = t0 + (double)i * dt;
        double bas[80];
        for (int j = 0; j < nt - 1; j++) bas[j] = (u >= T[j] && u < T[j + 1]) ? 1.0 : 0.0;
        for (int p = 1; p <= 3; p++) {
            double nxt[80];
            for (int j = 0; j < nt - 1 - p; j++) {
                double d_l = T[j + p] - T[j];
                double d_r = T[j + p + 1] - T[j + 1];
                double v = 0.0;
                if (d_l > 0.0) v += ((u - T[j]) / d_l) * bas[j];
                if (d_r > 0.0) v += ((T[j + p + 1] - u) / d_r) * bas[j + 1];
                nxt[j] = v;
            }
            for (int j = 0; j < nt - 1 - p; j++) bas[j] = nxt[j];
        }
        for (int j = 0; j < n_ctrl; j++) A[i + 1][j] = bas[j];
        for (int c = 0; c < 2; c++) B[c][i + 1] = P[c][i];
    }
    A[N + 1][n_ctrl - 2] = -1.0; A[N + 1][n_ctrl - 1] = 1.0;
    for (int c = 0; c < 2; c++) B[c][N + 1] = (dt / 3.0) * d1[c];
    A[N + 2][n_ctrl - 1] = 1.0;
    for (int c = 0; c < 2; c++) B[c][N + 2] = P[c][N];

    for (int col = 0; col < n_ctrl; col++) {
        int piv = col;
        double best = fabs(A[col][col]);
        for (int r = col + 1; r < n_ctrl; r++) {
            if (fabs(A[r][col]) > best) { best = fabs(A[r][col]); piv = r; }
        }
        if (piv != col) {
            for (int j = col; j < n_ctrl; j++) {
                double t = A[col][j]; A[col][j] = A[piv][j]; A[piv][j] = t;
            }
            for (int c = 0; c < 2; c++) {
                double t = B[c][col]; B[c][col] = B[c][piv]; B[c][piv] = t;
            }
        }
        double inv = 1.0 / A[col][col];
        for (int r = col + 1; r < n_ctrl; r++) {
            double f = A[r][col] * inv;
            if (f == 0.0) continue;
            for (int j = col; j < n_ctrl; j++) A[r][j] -= f * A[col][j];
            for (int c = 0; c < 2; c++) B[c][r] -= f * B[c][col];
        }
    }
    double Q[2][68];
    for (int r = n_ctrl - 1; r >= 0; r--) {
        for (int c = 0; c < 2; c++) {
            double sum = B[c][r];
            for (int j = r + 1; j < n_ctrl; j++) sum -= A[r][j] * Q[c][j];
            Q[c][r] = sum / A[r][r];
        }
    }
    for (int j = 0; j < n_ctrl; j++) {
        out_pts[j].u_s = S6(Q[0][j]);
        out_pts[j].v_s = S6(Q[1][j]);
    }
    for (int i = 0; i <= N; i++) {
        out_kns[i].u_s = S6(t0 + (double)i * dt);
        out_kns[i].mult = (i == 0 || i == N) ? 4ULL : 1ULL;
    }
}

static void test_beveled_cylinder_ellipse(void) {
    printf("\n=== [6/11] Oblique (7,24,25) Beveled Cylinder (12-Arc ELLIPSE a=5.0, b=4.8) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    sb_begin_shell(&sb, 0u);
    /* Exact (7,24,25) oblique plane: z = 10 + (7/24)*x -> normal=(-0.28,0,0.96), ref=(0.96,0,0.28).
     * Cylinder R=4.8 -> ellipse semi-axes a=5.0, b=4.8 (all exact!).
     * 12 Pythagorean (3,4,5) vertices around circle -> ALL 24 coords exact 2-decimal numbers! */
    const double cs12[12] = { 1.0, 0.8, 0.6, 0.0, -0.6, -0.8, -1.0, -0.8, -0.6, 0.0,  0.6,  0.8 };
    const double sn12[12] = { 0.0, 0.6, 0.8, 1.0,  0.8,  0.6,  0.0, -0.6, -0.8,-1.0, -0.8, -0.6 };
    const double R = 4.8, A = 1.4, Z0 = 10.0;
    i64 U = S6(1.0);
    u32 vb[12], vt[12], eb[12], et[12], ev[12];
    for (int i = 0; i < 12; i++) {
        vb[i] = sb_vert(&sb, S6(R * cs12[i]), S6(R * sn12[i]), 0);
        vt[i] = sb_vert(&sb, S6(R * cs12[i]), S6(R * sn12[i]), S6(Z0 + A * cs12[i]));
    }
    BrepStepV3Frame fr_cyl = mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    BrepStepV3Frame fr_ell = mk_fr(mk_v3(0, 0, S6(Z0)),
                                   mk_v3(S6(-0.28), 0, S6(0.96)),
                                   mk_v3(S6(0.96),  0, S6(0.28)));
    for (int i = 0; i < 12; i++) {
        int j = (i + 1) % 12;
        eb[i] = sb_edge_circle(&sb, vb[i], vb[j], fr_cyl, U6(R));
        et[i] = sb_edge_ellipse(&sb, vt[i], vt[j], fr_ell, U6(5.0), U6(4.8));
        ev[i] = sb_edge_line_auto(&sb, vb[i], vt[i], (u64)U);
    }
    int l_bot[12], l_top[12];
    for (int i = 0; i < 12; i++) {
        l_bot[i] = -(int)(eb[11 - i] + 1);
        l_top[i] =  (int)(et[i] + 1);
    }
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_PLANE, 1u,
                      mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, -U), mk_v3(U, 0, 0)),
                      0ULL, 0ULL, l_bot, 12u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_PLANE, 1u, fr_ell, 0ULL, 0ULL, l_top, 12u);
    for (int i = 0; i < 12; i++) {
        int j = (i + 1) % 12;
        int lw[4] = { (int)(eb[i]+1), (int)(ev[j]+1), -(int)(et[i]+1), -(int)(ev[i]+1) };
        sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CYLINDER, 1u, fr_cyl, U6(R), 0ULL, lw, 4u);
    }

    double vol = PI_C * R * R * Z0;
    BrepStepV3Desc d = sb_finalize(&sb, BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d, "v3_ellipse_cyl_ap242", "v3_ellipse_cyl_ap242.step", vol, 1e-6,
                           1, 1, 14, 1e-7, "ELLIPSE");
}

static void test_rational_nurbs_cylinder(void) {
    printf("\n=== [7/11] Rational NURBS Cylinder (Pythagorean (7,24,25) R=6, w=0.96 + PCURVE) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    sb_begin_shell(&sb, 0u);
    /* Exact (7,24,25) arc: R=6.0, P0=(6,0), P1=(6,1.75), w1=0.96, P2=(5.0592,3.2256)
     * Check: 5.0592^2 + 3.2256^2 = 36.00000000 exact! Zero curve-on-surface error! */
    i64 R = S6(6.0), H = S6(12.0), U = S6(1.0);
    i64 x2 = S6(5.0592), y2 = S6(3.2256);
    u32 vb0 = sb_vert(&sb, R, 0, 0);
    u32 vb1 = sb_vert(&sb, x2, y2, 0);
    u32 vb2 = sb_vert(&sb, -R, 0, 0);
    u32 vt0 = sb_vert(&sb, R, 0, H);
    u32 vt1 = sb_vert(&sb, x2, y2, H);
    u32 vt2 = sb_vert(&sb, -R, 0, H);

    BrepStepV3CtrlPt bc[3] = {
        { mk_v3(R, 0, 0),            U6(1.0) },
        { mk_v3(R, S6(1.75), 0),     U6(0.96) },
        { mk_v3(x2, y2, 0),          U6(1.0) }
    };
    BrepStepV3CtrlPt tc[3] = {
        { mk_v3(R, 0, H),            U6(1.0) },
        { mk_v3(R, S6(1.75), H),     U6(0.96) },
        { mk_v3(x2, y2, H),          U6(1.0) }
    };
    BrepStepV3Knot kns[2] = { { 0, 3ULL }, { U, 3ULL } };

    BrepStepV3Frame fr_bot = mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    BrepStepV3Frame fr_top = mk_fr(mk_v3(0, 0, H), mk_v3(0, 0, U), mk_v3(U, 0, 0));

    u32 eb0 = sb_edge_bspline(&sb, vb0, vb1, BREP_STEPV3_CURVE_RAT_BSPLINE, 2u, bc, 3u, kns, 2u);
    u32 eb1 = sb_edge_circle(&sb, vb1, vb2, fr_bot, (u64)R);
    u32 eb2 = sb_edge_circle(&sb, vb2, vb0, fr_bot, (u64)R);
    u32 et0 = sb_edge_bspline(&sb, vt0, vt1, BREP_STEPV3_CURVE_RAT_BSPLINE, 2u, tc, 3u, kns, 2u);
    u32 et1 = sb_edge_circle(&sb, vt1, vt2, fr_top, (u64)R);
    u32 et2 = sb_edge_circle(&sb, vt2, vt0, fr_top, (u64)R);
    u32 ev0 = sb_edge_line_auto(&sb, vb0, vt0, (u64)U);
    u32 ev1 = sb_edge_line_auto(&sb, vb1, vt1, (u64)U);
    u32 ev2 = sb_edge_line_auto(&sb, vb2, vt2, (u64)U);

    int l_bot[3] = { -(int)(eb2+1), -(int)(eb1+1), -(int)(eb0+1) };
    int l_top[3] = {  (int)(et0+1),  (int)(et1+1),  (int)(et2+1) };
    int l_w0[4]  = {  (int)(eb0+1),  (int)(ev1+1), -(int)(et0+1), -(int)(ev0+1) };
    int l_w1[4]  = {  (int)(eb1+1),  (int)(ev2+1), -(int)(et1+1), -(int)(ev1+1) };
    int l_w2[4]  = {  (int)(eb2+1),  (int)(ev0+1), -(int)(et2+1), -(int)(ev2+1) };

    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_PLANE, 1u,
                      mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, -U), mk_v3(U, 0, 0)),
                      0ULL, 0ULL, l_bot, 3u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_PLANE, 1u,
                      mk_fr(mk_v3(0, 0, H), mk_v3(0, 0, U), mk_v3(U, 0, 0)),
                      0ULL, 0ULL, l_top, 3u);
    u32 f_w0 = sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CYLINDER, 1u, fr_bot, (u64)R, 0ULL, l_w0, 4u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CYLINDER, 1u, fr_bot, (u64)R, 0ULL, l_w1, 4u);
    sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CYLINDER, 1u, fr_bot, (u64)R, 0ULL, l_w2, 4u);

    /* Attach exact-parameter 2D PCURVEs on cylinder face f_w0 for eb0 (z=0) and et0 (z=12) */
    const int NR = 12;
    double pu[20], pv[20];
    BrepStepV3Pt2 pts2[20];
    BrepStepV3Knot kns2[20];
    const double w1 = 0.96, x0d = 6.0, y1d = 1.75, x2d = 5.0592, y2d = 3.2256;
    for (int i = 0; i <= NR; i++) {
        double t = (double)i / (double)NR;
        double b0 = (1.0 - t) * (1.0 - t), b1 = 2.0 * t * (1.0 - t) * w1, b2 = t * t;
        double den = b0 + b1 + b2;
        double cx = (b0 * x0d + b1 * x0d + b2 * x2d) / den;
        double cy = (b1 * y1d + b2 * y2d) / den;
        pu[i] = atan2(cy, cx);
        pv[i] = 0.0;
    }
    double du_end = (2.0 * w1 * y1d) / x0d;
    double d0[2] = { du_end, 0.0 }, d1[2] = { du_end, 0.0 };
    build_clamped_cubic_bspline_2d(NR, 0.0, 1.0, pu, pv, d0, d1, pts2, kns2);
    sb_edge_add_pcurve(&sb, eb0, f_w0, 3u, pts2, (u32)(NR + 3), kns2, (u32)(NR + 1));
    for (int i = 0; i <= NR; i++) pv[i] = 12.0;
    build_clamped_cubic_bspline_2d(NR, 0.0, 1.0, pu, pv, d0, d1, pts2, kns2);
    sb_edge_add_pcurve(&sb, et0, f_w0, 3u, pts2, (u32)(NR + 3), kns2, (u32)(NR + 1));

    double vol = PI_C * 36.0 * 12.0;
    BrepStepV3Desc d = sb_finalize(&sb, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d, "v3_rat_nurbs_cyl_ap214", "v3_rat_nurbs_cyl_ap214.step", vol, 1e-6,
                           1, 1, 5, 1e-7, "RATIONAL_B_SPLINE_CURVE");
}

static void test_bspline_pcurve_box(void) {
    printf("\n=== [8/11] Box with Cubic B_SPLINE_CURVE_WITH_KNOTS + Dual 2D PCURVE + SURFACE_CURVE ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    i64 U = S6(1.0);
    u32 e0 = 0u, f_bot = 0u, f_front = 0u;
    sb_append_box_shell(&sb, 0, 0, 0, S6(10.0), S6(20.0), S6(30.0), U, 0u, &e0, &f_bot, &f_front);

    /* Upgrade edge e0 ((0,0,0) -> (10,0,0)) to degree-3 B_SPLINE_CURVE_WITH_KNOTS + 2 PCURVEs! */
    BrepStepV3CtrlPt cpts[4] = {
        { mk_v3(0, 0, 0),         U6(1.0) },
        { mk_v3(S6(3.0), 0, 0),   U6(1.0) },
        { mk_v3(S6(7.0), 0, 0),   U6(1.0) },
        { mk_v3(S6(10.0), 0, 0),  U6(1.0) }
    };
    BrepStepV3Knot kns[2] = { { 0, 4ULL }, { U, 4ULL } };
    BrepStepV3Edge *e = &sb.edges[e0];
    e->curve_kind = BREP_STEPV3_CURVE_BSPLINE;
    e->bs_deg = 3u;
    e->bs_ctrl_st = sb.n_ctrl_pts;
    e->bs_ctrl_cnt = 4u;
    e->bs_knot_st = sb.n_knots;
    e->bs_knot_cnt = 2u;
    for (u32 i = 0u; i < 4u; i++) sb.ctrl_pts[sb.n_ctrl_pts++] = cpts[i];
    for (u32 j = 0u; j < 2u; j++) sb.knots[sb.n_knots++] = kns[j];

    /* Exact matching 2D UV PCURVEs on f_bot (z=0, ref=+x) and f_front (y=0, ref=+x) */
    BrepStepV3Pt2 pts2[4] = {
        { 0, 0 }, { S6(3.0), 0 }, { S6(7.0), 0 }, { S6(10.0), 0 }
    };
    sb_edge_add_pcurve(&sb, e0, f_bot,   3u, pts2, 4u, kns, 2u);
    sb_edge_add_pcurve(&sb, e0, f_front, 3u, pts2, 4u, kns, 2u);

    BrepStepV3Desc d = sb_finalize(&sb, BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d, "v3_bspline_pcurve_ap242", "v3_bspline_pcurve_ap242.step", 6000.0,
                           1e-6, 1, 1, 6, 1e-7, "SURFACE_CURVE");
}

static void pick_lattice_cands(double bx, double by, double bz,
                               double tx, double ty, double tz,
                               double ncx, double ncy, double ncz,
                               double nsx, double nsy, double nsz,
                               i64 out_pts[24][3], int *out_n) {
    double errs[24];
    int n = 0;
    for (int sl = -30; sl <= 30; sl++) {
        double s = (double)sl * 1e-6;
        double px = bx + s * tx, py = by + s * ty, pz = bz + s * tz;
        i64 fx = (i64)floor(px * 1e6), fy = (i64)floor(py * 1e6), fz = (i64)floor(pz * 1e6);
        for (int dx = 0; dx <= 1; dx++) {
            for (int dy = 0; dy <= 1; dy++) {
                for (int dz = 0; dz <= 1; dz++) {
                    i64 ix = fx + dx, iy = fy + dy, iz = fz + dz;
                    double ex = (double)ix * 1e-6 - px;
                    double ey = (double)iy * 1e-6 - py;
                    double ez = (double)iz * 1e-6 - pz;
                    double ec = fabs(ex * ncx + ey * ncy + ez * ncz);
                    double es = fabs(ex * nsx + ey * nsy + ez * nsz);
                    double err = (ec > es) ? ec : es;
                    if (n == 24 && err >= errs[23]) continue;
                    bool dup = false;
                    for (int i = 0; i < n; i++) {
                        if (out_pts[i][0] == ix && out_pts[i][1] == iy && out_pts[i][2] == iz) {
                            dup = true; break;
                        }
                    }
                    if (dup) continue;
                    int pos = (n < 24) ? n++ : 23;
                    while (pos > 0 && err < errs[pos - 1]) {
                        errs[pos] = errs[pos - 1];
                        out_pts[pos][0] = out_pts[pos - 1][0];
                        out_pts[pos][1] = out_pts[pos - 1][1];
                        out_pts[pos][2] = out_pts[pos - 1][2];
                        pos--;
                    }
                    errs[pos] = err;
                    out_pts[pos][0] = ix; out_pts[pos][1] = iy; out_pts[pos][2] = iz;
                }
            }
        }
    }
    *out_n = n;
}

static void test_quartic_ssi_sphere_minus_cyl(void) {
    printf("\n=== [9/11] Quartic SSI Boolean: Sphere(R=10) - OffcenterCyl(x0=4, r=2) (120 Cubic B-Splines + 240 PCURVEs) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    sb_begin_shell(&sb, 0u);

    const double R = 10.0, x0 = 4.0, r = 2.0;
    const int M = 60; /* 60 smooth single-span cubic B-spline arcs per loop (6 deg each) */
    const int MH = M / 2; /* 30 arcs per hemisphere */
    i64 U = S6(1.0);

    /* Snap each vertex on the quartic intersection curve to an integer micron grid point
     * (1e-6 mm) with < 2e-8 mm residual on BOTH Sphere(R=10) and Cylinder(x0=4, r=2)! */
    u32 vt[60], vb[60];
    double th_v[60];
    for (int k = 0; k < M; k++) {
        double th0 = (double)k * (2.0 * PI_C / (double)M);
        double best_th = th0, best_err = 1e9;
        i64 bx = 0, by = 0, bz = 0;
        if (k == 0) {
            bx = S6(6.0); by = 0; bz = S6(8.0); best_th = 0.0;
        } else if (k == MH) {
            bx = S6(2.0); by = 0; bz = S6(sqrt(96.0)); best_th = PI_C;
        } else {
            for (int s = -400; s <= 400; s++) {
                double th = th0 + (double)s * 1e-5;
                double x = x0 + r * cos(th), y = r * sin(th);
                double z = sqrt(R * R - x * x - y * y);
                i64 ix = S6(x), iy = S6(y), iz = S6(z);
                double rx = (double)ix * 1e-6, ry = (double)iy * 1e-6, rz = (double)iz * 1e-6;
                double ec = fabs(hypot(rx - x0, ry) - r);
                double es = fabs(sqrt(rx * rx + ry * ry + rz * rz) - R);
                double em = (ec > es) ? ec : es;
                if (em < best_err) {
                    best_err = em; best_th = th; bx = ix; by = iy; bz = iz;
                    if (em < 2e-8) break;
                }
            }
        }
        th_v[k] = best_th;
        vt[k] = sb_vert(&sb, bx, by,  bz);
        vb[k] = sb_vert(&sb, bx, by, -bz);
    }
    u32 v_np = sb_vert(&sb, 0,      0,  S6(R));
    u32 v_nx = sb_vert(&sb, S6(-R), 0,  0);
    u32 v_sp = sb_vert(&sb, 0,      0, -S6(R));

    /* 120 clamped single-span cubic B_SPLINE_CURVE_WITH_KNOTS arcs (M=60 per loop) polished on the 1e-6 grid
     * so BOTH Sphere and Cylinder curve-on-surface deviations stay strictly < 1.00e-07 mm! */
    BrepStepV3CtrlPt cpts[4];
    BrepStepV3Knot kns[2] = { { 0, 4ULL }, { U, 4ULL } };
    u32 et[60], eb[60];

    for (int is_bot = 0; is_bot < 2; is_bot++) {
        double sgn_z = is_bot ? -1.0 : 1.0;
        for (int k = 0; k < M; k++) {
            double t0 = th_v[k];
            double t1 = (k + 1 < M) ? th_v[k + 1] : (2.0 * PI_C);
            double dt = t1 - t0;
            double alpha_xy = (4.0 / 3.0) * tan(dt / 4.0);
            u32 vs = is_bot ? vb[k] : vt[k];
            u32 ve = is_bot ? vb[(k + 1) % M] : vt[(k + 1) % M];
            double q0x = (double)sb.verts[vs].pt.x_s * 1e-6;
            double q0y = (double)sb.verts[vs].pt.y_s * 1e-6;
            double q0z = (double)sb.verts[vs].pt.z_s * 1e-6;
            double q3x = (double)sb.verts[ve].pt.x_s * 1e-6;
            double q3y = (double)sb.verts[ve].pt.y_s * 1e-6;
            double q3z = (double)sb.verts[ve].pt.z_s * 1e-6;

            double dx0 = -r * sin(t0), dy0 = r * cos(t0);
            double dx1 = -r * sin(t1), dy1 = r * cos(t1);
            double b1x = q0x + alpha_xy * dx0, b1y = q0y + alpha_xy * dy0;
            double b2x = q3x - alpha_xy * dx1, b2y = q3y - alpha_xy * dy1;
            double x13 = (8.0*q0x + 12.0*b1x + 6.0*b2x + q3x) / 27.0;
            double y13 = (8.0*q0y + 12.0*b1y + 6.0*b2y + q3y) / 27.0;
            double x23 = (q0x + 6.0*b1x + 12.0*b2x + 8.0*q3x) / 27.0;
            double y23 = (q0y + 6.0*b1y + 12.0*b2y + 8.0*q3y) / 27.0;
            double z13 = sgn_z * sqrt(R * R - x13 * x13 - y13 * y13);
            double z23 = sgn_z * sqrt(R * R - x23 * x23 - y23 * y23);
            double b1z = (-5.0*q0z + 18.0*z13 -  9.0*z23 + 2.0*q3z) / 6.0;
            double b2z = ( 2.0*q0z -  9.0*z13 + 18.0*z23 - 5.0*q3z) / 6.0;

            double dz0 = -(q0x * dx0 + q0y * dy0) / q0z;
            double n0 = sqrt(dx0*dx0 + dy0*dy0 + dz0*dz0);
            double dz1 = -(q3x * dx1 + q3y * dy1) / q3z;
            double n1 = sqrt(dx1*dx1 + dy1*dy1 + dz1*dz1);

            i64 c1s[24][3], c2s[24][3];
            int nc1 = 0, nc2 = 0;
            pick_lattice_cands(b1x, b1y, b1z, dx0/n0, dy0/n0, dz0/n0,
                               cos(t0), sin(t0), 0.0, q0x/R, q0y/R, q0z/R, c1s, &nc1);
            pick_lattice_cands(b2x, b2y, b2z, dx1/n1, dy1/n1, dz1/n1,
                               cos(t1), sin(t1), 0.0, q3x/R, q3y/R, q3z/R, c2s, &nc2);

            i64 q1x_i = c1s[0][0], q1y_i = c1s[0][1], q1z_i = c1s[0][2];
            i64 q2x_i = c2s[0][0], q2y_i = c2s[0][1], q2z_i = c2s[0][2];
            double best_d = 1e9;
            for (int i1 = 0; i1 < nc1; i1++) {
                double cx1 = (double)c1s[i1][0] * 1e-6;
                double cy1 = (double)c1s[i1][1] * 1e-6;
                double cz1 = (double)c1s[i1][2] * 1e-6;
                for (int i2 = 0; i2 < nc2; i2++) {
                    double cx2 = (double)c2s[i2][0] * 1e-6;
                    double cy2 = (double)c2s[i2][1] * 1e-6;
                    double cz2 = (double)c2s[i2][2] * 1e-6;
                    double md = 0.0;
                    for (int s = 1; s <= 15; s++) {
                        double u = (double)s * 0.0625, v = 1.0 - u;
                        double w0 = v*v*v, w1 = 3.0*v*v*u, w2 = 3.0*v*u*u, w3 = u*u*u;
                        double px = w0*q0x + w1*cx1 + w2*cx2 + w3*q3x;
                        double py = w0*q0y + w1*cy1 + w2*cy2 + w3*q3y;
                        double pz = w0*q0z + w1*cz1 + w2*cz2 + w3*q3z;
                        double ec = fabs(hypot(px - x0, py) - r);
                        double es = fabs(sqrt(px*px + py*py + pz*pz) - R);
                        if (ec > md) md = ec;
                        if (es > md) md = es;
                        if (md >= best_d) break;
                    }
                    if (md < best_d) {
                        best_d = md;
                        q1x_i = c1s[i1][0]; q1y_i = c1s[i1][1]; q1z_i = c1s[i1][2];
                        q2x_i = c2s[i2][0]; q2y_i = c2s[i2][1]; q2z_i = c2s[i2][2];
                    }
                }
            }

            cpts[0].pt = sb.verts[vs].pt;
            cpts[1].pt = mk_v3(q1x_i, q1y_i, q1z_i);
            cpts[2].pt = mk_v3(q2x_i, q2y_i, q2z_i);
            cpts[3].pt = sb.verts[ve].pt;
            for (int c = 0; c < 4; c++) cpts[c].w_s = U6(1.0);
            u32 eid = sb_edge_bspline(&sb, vs, ve, BREP_STEPV3_CURVE_BSPLINE, 3u,
                                      cpts, 4u, kns, 2u);
            if (is_bot) eb[k] = eid; else et[k] = eid;
        }
    }

    /* Meridian circles in y=0 plane (ax=(0,-1,0), ref=(1,0,0) -> (R cos t, 0, R sin t)) */
    BrepStepV3Frame fr_mer = mk_fr(mk_v3(0, 0, 0), mk_v3(0, -U, 0), mk_v3(U, 0, 0));
    u32 em_right = sb_edge_circle(&sb, vb[0],  vt[0],  fr_mer, U6(R));
    u32 em_t1_np = sb_edge_circle(&sb, vt[MH], v_np,   fr_mer, U6(R));
    u32 em_np_nx = sb_edge_circle(&sb, v_np,   v_nx,   fr_mer, U6(R));
    u32 em_nx_sp = sb_edge_circle(&sb, v_nx,   v_sp,   fr_mer, U6(R));
    u32 em_sp_b1 = sb_edge_circle(&sb, v_sp,   vb[MH], fr_mer, U6(R));

    /* 2 vertical LINE edges along the cylinder walls at y=0 (k=0 -> x=6, k=MH -> x=2) */
    u32 el_hi = sb_edge_line_auto(&sb, vb[0],  vt[0],  (u64)U);
    u32 el_lo = sb_edge_line_auto(&sb, vb[MH], vt[MH], (u64)U);

    int l_sph_pos[80], l_sph_neg[80], l_cyl_pos[80], l_cyl_neg[80];
    u32 n_sp = 0u, n_sn = 0u, n_cp = 0u, n_cn = 0u;
    for (int k = MH - 1; k >= 0; k--) l_sph_pos[n_sp++] = -(int)(et[k] + 1);
    l_sph_pos[n_sp++] = -(int)(em_right + 1);
    for (int k = 0; k < MH; k++)      l_sph_pos[n_sp++] =  (int)(eb[k] + 1);
    l_sph_pos[n_sp++] = -(int)(em_sp_b1 + 1);
    l_sph_pos[n_sp++] = -(int)(em_nx_sp + 1);
    l_sph_pos[n_sp++] = -(int)(em_np_nx + 1);
    l_sph_pos[n_sp++] = -(int)(em_t1_np + 1);

    for (int k = M - 1; k >= MH; k--) l_sph_neg[n_sn++] = -(int)(et[k] + 1);
    l_sph_neg[n_sn++] =  (int)(em_t1_np + 1);
    l_sph_neg[n_sn++] =  (int)(em_np_nx + 1);
    l_sph_neg[n_sn++] =  (int)(em_nx_sp + 1);
    l_sph_neg[n_sn++] =  (int)(em_sp_b1 + 1);
    for (int k = MH; k < M; k++)      l_sph_neg[n_sn++] =  (int)(eb[k] + 1);
    l_sph_neg[n_sn++] =  (int)(em_right + 1);

    for (int k = 0; k < MH; k++)      l_cyl_pos[n_cp++] =  (int)(et[k] + 1);
    l_cyl_pos[n_cp++] = -(int)(el_lo + 1);
    for (int k = MH - 1; k >= 0; k--) l_cyl_pos[n_cp++] = -(int)(eb[k] + 1);
    l_cyl_pos[n_cp++] =  (int)(el_hi + 1);

    for (int k = MH; k < M; k++)      l_cyl_neg[n_cn++] =  (int)(et[k] + 1);
    l_cyl_neg[n_cn++] = -(int)(el_hi + 1);
    for (int k = M - 1; k >= MH; k--) l_cyl_neg[n_cn++] = -(int)(eb[k] + 1);
    l_cyl_neg[n_cn++] =  (int)(el_lo + 1);

    /* Place each hemisphere/half-cylinder's u=0 seam strictly OPPOSITE the face interior
     * (y>=0 uses ref=(0,-1,0) so u in [pi/2, 3*pi/2]; y<=0 uses ref=(0,+1,0) so u in [pi/2, 3*pi/2])! */
    BrepStepV3Frame fr_sph_pos = mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, U), mk_v3(0, -U, 0));
    BrepStepV3Frame fr_sph_neg = mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, U), mk_v3(0,  U, 0));
    BrepStepV3Frame fr_cyl_pos = mk_fr(mk_v3(S6(x0), 0, 0), mk_v3(0, 0, U), mk_v3(0, -U, 0));
    BrepStepV3Frame fr_cyl_neg = mk_fr(mk_v3(S6(x0), 0, 0), mk_v3(0, 0, U), mk_v3(0,  U, 0));

    u32 f_spos = sb_add_face_1loop(&sb, BREP_STEPV3_SURF_SPHERE,   1u, fr_sph_pos, U6(R), 0ULL, l_sph_pos, n_sp);
    u32 f_sneg = sb_add_face_1loop(&sb, BREP_STEPV3_SURF_SPHERE,   1u, fr_sph_neg, U6(R), 0ULL, l_sph_neg, n_sn);
    u32 f_cpos = sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CYLINDER, 0u, fr_cyl_pos, U6(r), 0ULL, l_cyl_pos, n_cp);
    u32 f_cneg = sb_add_face_1loop(&sb, BREP_STEPV3_SURF_CYLINDER, 0u, fr_cyl_neg, U6(r), 0ULL, l_cyl_neg, n_cn);

    /* Attach 240 dual 2D PCURVEs (on SPHERICAL_SURFACE + CYLINDRICAL_SURFACE) to all 120 quartic arcs! */
    BrepStepV3Pt2 pts2[4];
    for (int is_bot = 0; is_bot < 2; is_bot++) {
        double sgn_z = is_bot ? -1.0 : 1.0;
        for (int k = 0; k < M; k++) {
            bool is_pos = (k < MH);
            double t0 = th_v[k], t1 = (k + 1 < M) ? th_v[k + 1] : (2.0 * PI_C);
            double alpha = (t1 - t0) / 3.0;
            double x_0 = x0 + r * cos(t0), y_0 = r * sin(t0);
            double z_0 = sgn_z * sqrt(R * R - x_0 * x_0 - y_0 * y_0);
            double dx0 = -r * sin(t0), dy0 = r * cos(t0);
            double dz0 = -(x_0 * dx0 + y_0 * dy0) / z_0;

            double x_1 = x0 + r * cos(t1), y_1 = r * sin(t1);
            double z_1 = sgn_z * sqrt(R * R - x_1 * x_1 - y_1 * y_1);
            double dx1 = -r * sin(t1), dy1 = r * cos(t1);
            double dz1 = -(x_1 * dx1 + y_1 * dy1) / z_1;

            /* Local longitude offset: ref=(0,-1,0) -> u = th + pi/2; ref=(0,+1,0) -> u = th - pi/2 */
            double u_off = is_pos ? (0.5 * PI_C) : (-0.5 * PI_C);
            u32 eid = is_bot ? eb[k] : et[k];
            pts2[0].u_s = S6(t0 + u_off);            pts2[0].v_s = S6(z_0);
            pts2[1].u_s = S6(t0 + u_off + alpha);    pts2[1].v_s = S6(z_0 + alpha * dz0);
            pts2[2].u_s = S6(t1 + u_off - alpha);    pts2[2].v_s = S6(z_1 - alpha * dz1);
            pts2[3].u_s = S6(t1 + u_off);            pts2[3].v_s = S6(z_1);
            sb_edge_add_pcurve(&sb, eid, is_pos ? f_cpos : f_cneg, 3u, pts2, 4u, kns, 2u);

            /* Sphere 2D Hermite cubic in seam-free local coordinates (u in [pi/2, 3*pi/2]) */
            double phi0 = atan2(y_0, x_0) + u_off;
            double phi1 = atan2(y_1, x_1) + u_off;
            if (!is_pos) {
                if (phi0 < 0.0) phi0 += 2.0 * PI_C;
                if (phi1 < 0.0) phi1 += 2.0 * PI_C;
            }
            double lat0 = asin(z_0 / R), lat1 = asin(z_1 / R);
            double dphi0 = (x_0 * dy0 - y_0 * dx0) / (x_0 * x_0 + y_0 * y_0);
            double dlat0 = dz0 / sqrt(R * R - z_0 * z_0);
            double dphi1 = (x_1 * dy1 - y_1 * dx1) / (x_1 * x_1 + y_1 * y_1);
            double dlat1 = dz1 / sqrt(R * R - z_1 * z_1);
            pts2[0].u_s = S6(phi0);                  pts2[0].v_s = S6(lat0);
            pts2[1].u_s = S6(phi0 + alpha * dphi0);  pts2[1].v_s = S6(lat0 + alpha * dlat0);
            pts2[2].u_s = S6(phi1 - alpha * dphi1);  pts2[2].v_s = S6(lat1 - alpha * dlat1);
            pts2[3].u_s = S6(phi1);                  pts2[3].v_s = S6(lat1);
            sb_edge_add_pcurve(&sb, eid, is_pos ? f_spos : f_sneg, 3u, pts2, 4u, kns, 2u);
        }
    }

    /* Exact numerical volume of Sphere(10) - Cyl(x0=4, r=2) via 2D midpoint quadrature */
    const int NR = 200, NT = 400;
    double v_removed = 0.0;
    double dr = r / (double)NR, dth = (2.0 * PI_C) / (double)NT;
    for (int ir = 0; ir < NR; ir++) {
        double rho = ((double)ir + 0.5) * dr;
        for (int it = 0; it < NT; it++) {
            double th = ((double)it + 0.5) * dth;
            double x = x0 + rho * cos(th), y = rho * sin(th);
            v_removed += 2.0 * sqrt(R * R - x * x - y * y) * rho * dr * dth;
        }
    }
    double vol = (4.0 / 3.0) * PI_C * R * R * R - v_removed;

    BrepStepV3Desc d = sb_finalize(&sb, BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d, "v3_quartic_ssi_ap242", "v3_quartic_ssi_ap242.step", vol, 1e-4,
                           1, 1, 4, 1e-7, "B_SPLINE_CURVE_WITH_KNOTS");
}

static void test_hollow_box_brep_with_voids(void) {
    printf("\n=== [10/11] Hollow Box Cavity (BREP_WITH_VOIDS + AIC 514 WR5 .F.) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    i64 U = S6(1.0);
    /* Outer shell: [0,20]^3 (is_void=0) */
    sb_append_box_shell(&sb, 0, 0, 0, S6(20.0), S6(20.0), S6(20.0), U, 0u, NULL, NULL, NULL);
    /* Cavity shell: [4,16]^3 (is_void=1 -> ORIENTED_CLOSED_SHELL('',*,#c,.F.)) */
    sb_append_box_shell(&sb, S6(4.0), S6(4.0), S6(4.0), S6(16.0), S6(16.0), S6(16.0),
                        U, 1u, NULL, NULL, NULL);

    double vol = 20.0 * 20.0 * 20.0 - 12.0 * 12.0 * 12.0; /* 8000 - 1728 = 6272 */
    BrepStepV3Desc d1 = sb_finalize(&sb, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d1, "v3_voids_box_ap214", "v3_voids_box_ap214.step", vol, 1e-6,
                           1, 2, 12, 1e-7, "BREP_WITH_VOIDS");
    BrepStepV3Desc d2 = sb_finalize(&sb, BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d2, "v3_voids_box_ap242", "v3_voids_box_ap242.step", vol, 1e-6,
                           1, 2, 12, 1e-7, "ORIENTED_CLOSED_SHELL");
}

static void test_multi_solid_absr(void) {
    printf("\n=== [11/11] Multi-Solid ABSR (MANIFOLD_SOLID_BREP + BREP_WITH_VOIDS) ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    i64 U = S6(1.0);
    /* Solid 0: box [0,10]^3 (V=1000) */
    sb_begin_solid(&sb);
    sb_append_box_shell(&sb, 0, 0, 0, S6(10.0), S6(10.0), S6(10.0), U, 0u, NULL, NULL, NULL);
    /* Solid 1: hollow box [20,40]x[0,20]x[0,20] \ [24,36]x[4,16]x[4,16] (V=6272) */
    sb_begin_solid(&sb);
    sb_append_box_shell(&sb, S6(20.0), 0, 0, S6(40.0), S6(20.0), S6(20.0), U, 0u, NULL, NULL, NULL);
    sb_append_box_shell(&sb, S6(24.0), S6(4.0), S6(4.0), S6(36.0), S6(16.0), S6(16.0),
                        U, 1u, NULL, NULL, NULL);

    double vol = 1000.0 + 6272.0; /* 7272 */
    BrepStepV3Desc d = sb_finalize(&sb, BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6);
    export_verify_and_save(&d, "v3_multisolid_ap242", "v3_multisolid_ap242.step", vol, 1e-6,
                           2, 3, 18, 1e-7, "BREP_WITH_VOIDS");
}

/* ============================================================================
 * 5. Adversarial Fail-Closed Negative & Helper Direct-API Suite (20+ Checks)
 * ============================================================================ */

static void test_adversarial_and_helpers(void) {
    printf("\n=== [12] Adversarial Fail-Closed Negative & Direct Helper API Suite ===\n");
    SceneBuilder sb;
    sb_init(&sb);
    sb_begin_solid(&sb);
    i64 U = S6(1.0);
    sb_append_box_shell(&sb, 0, 0, 0, S6(10.0), S6(10.0), S6(10.0), U, 0u, NULL, NULL, NULL);
    BrepStepV3Desc valid = sb_finalize(&sb, BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6);

    /* Exact capacity boundary check */
    u64 exact_len = 0ULL;
    u64 rc_ok = leanqbe_brep_stepv3_export(&valid, g_step_buf, sizeof(g_step_buf), &exact_len);
    check(rc_ok == BREP_STEPV3_OK && exact_len > 200ULL, "baseline valid box export");

    u64 out_len = 999ULL;
    check(leanqbe_brep_stepv3_export(&valid, g_step_buf, exact_len - 1ULL, &out_len)
          == BREP_STEPV3_ERR_CAPACITY && out_len == 0ULL,
          "exact cap = exact_len - 1 -> BREP_ERR_CAPACITY (5), *out_len == 0");

    check(leanqbe_brep_stepv3_export(&valid, g_step_buf, exact_len, &out_len)
          == BREP_STEPV3_OK && out_len == exact_len,
          "exact cap = exact_len -> BREP_OK (1), *out_len == exact_len");

    /* NULL and huge-cap guards */
    check(leanqbe_brep_stepv3_export(&valid, g_step_buf, sizeof(g_step_buf), NULL)
          == BREP_STEPV3_ERR_CERT, "NULL out_len -> BREP_ERR_CERT_FAIL (6)");
    out_len = 77ULL;
    check(leanqbe_brep_stepv3_export(NULL, g_step_buf, sizeof(g_step_buf), &out_len)
          == BREP_STEPV3_ERR_CERT && out_len == 0ULL, "NULL desc -> 6, *out_len == 0");
    out_len = 77ULL;
    check(leanqbe_brep_stepv3_export(&valid, NULL, sizeof(g_step_buf), &out_len)
          == BREP_STEPV3_ERR_CERT && out_len == 0ULL, "NULL buf -> 6, *out_len == 0");
    out_len = 77ULL;
    check(leanqbe_brep_stepv3_export(&valid, g_step_buf, BREP_STEPV3_MAX_CAP + 1ULL, &out_len)
          == BREP_STEPV3_ERR_CAPACITY && out_len == 0ULL,
          "cap > MAX_CAP -> BREP_ERR_CAPACITY (5)");

    /* flags > 3 */
    BrepStepV3Desc bad = valid;
    bad.flags = 4ULL;
    check(leanqbe_brep_stepv3_export(&bad, g_step_buf, sizeof(g_step_buf), &out_len)
          == BREP_STEPV3_ERR_CERT, "flags = 4 rejected (6)");

    /* Direct check_ax2 tests: collinear, zero, out-of-range, valid */
    BrepStepV3Frame f_col = mk_fr(mk_v3(0, 0, 0), mk_v3(U, 0, 0), mk_v3(2 * U, 0, 0));
    BrepStepV3Frame f_oob = mk_fr(mk_v3(0, 0, 0), mk_v3(BREP_STEPV3_DIR_MAX + 1LL, 0, 0),
                                  mk_v3(0, U, 0));
    BrepStepV3Frame f_ok  = mk_fr(mk_v3(0, 0, 0), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    check(leanqbe_brep_stepv3_check_ax2(&f_col) == 0ULL, "check_ax2 rejects collinear frame");
    check(leanqbe_brep_stepv3_check_ax2(&f_oob) == 0ULL, "check_ax2 rejects |dir| > 2^30");
    check(leanqbe_brep_stepv3_check_ax2(&f_ok)  == 1ULL, "check_ax2 accepts orthogonal frame");

    /* Tamper cone angle >= pi/2 */
    sb.faces[0].surf_kind = BREP_STEPV3_SURF_CONE;
    sb.faces[0].r_major_s = U6(5.0);
    sb.faces[0].r_minor_s = BREP_STEPV3_CONE_MAX_6 + 1ULL;
    check(leanqbe_brep_stepv3_export(&valid, g_step_buf, sizeof(g_step_buf), &out_len)
          == BREP_STEPV3_ERR_CERT, "cone semi_angle > pi/2 rejected (6)");

    /* Tamper spindle torus (R <= r) */
    sb.faces[0].surf_kind = BREP_STEPV3_SURF_TORUS;
    sb.faces[0].r_major_s = U6(3.0);
    sb.faces[0].r_minor_s = U6(3.0);
    check(leanqbe_brep_stepv3_export(&valid, g_step_buf, sizeof(g_step_buf), &out_len)
          == BREP_STEPV3_ERR_CERT, "spindle torus R <= r rejected (6)");
    sb.faces[0].surf_kind = BREP_STEPV3_SURF_PLANE;
    sb.faces[0].r_major_s = 0ULL;
    sb.faces[0].r_minor_s = 0ULL;

    /* Tamper ellipse semi_a < semi_b */
    BrepStepV3Edge saved_e0 = sb.edges[0];
    sb.edges[0].curve_kind = BREP_STEPV3_CURVE_ELLIPSE;
    sb.edges[0].frame = f_ok;
    sb.edges[0].param0_s = U6(5.0);
    sb.edges[0].param1_s = U6(8.0);
    check(leanqbe_brep_stepv3_export(&valid, g_step_buf, sizeof(g_step_buf), &out_len)
          == BREP_STEPV3_ERR_CERT, "ellipse semi_a < semi_b rejected (6)");

    /* Tamper rational B-spline zero weight */
    BrepStepV3CtrlPt zc[3] = {
        { mk_v3(0, 0, 0), U6(1.0) }, { mk_v3(U, 0, 0), 0ULL }, { mk_v3(2*U, 0, 0), U6(1.0) }
    };
    BrepStepV3Knot zk[2] = { { 0, 3ULL }, { U, 3ULL } };
    sb.ctrl_pts[0] = zc[0]; sb.ctrl_pts[1] = zc[1]; sb.ctrl_pts[2] = zc[2];
    sb.knots[0] = zk[0]; sb.knots[1] = zk[1];
    valid.n_ctrl_pts = 3ULL; valid.n_knots = 2ULL;
    sb.edges[0].curve_kind = BREP_STEPV3_CURVE_RAT_BSPLINE;
    sb.edges[0].bs_deg = 2u; sb.edges[0].bs_ctrl_st = 0u; sb.edges[0].bs_ctrl_cnt = 3u;
    sb.edges[0].bs_knot_st = 0u; sb.edges[0].bs_knot_cnt = 2u;
    check(leanqbe_brep_stepv3_validate_bspline(&valid, 0ULL, 0ULL) == BREP_STEPV3_ERR_CERT,
          "rational B-spline w_s == 0 rejected (6)");
    check(leanqbe_brep_stepv3_export(&valid, g_step_buf, sizeof(g_step_buf), &out_len)
          == BREP_STEPV3_ERR_CERT, "export rejects rational B-spline w_s == 0 (6)");

    /* Tamper non-increasing knots */
    sb.ctrl_pts[1].w_s = U6(1.0);
    sb.knots[1].u_s = 0; /* u[0] == u[1] */
    check(leanqbe_brep_stepv3_validate_bspline(&valid, 0ULL, 0ULL) == BREP_STEPV3_ERR_CERT,
          "non-strictly-increasing B-spline knots rejected (6)");

    /* Tamper wrong multiplicity sum */
    sb.knots[1].u_s = U;
    sb.knots[1].mult = 2ULL; /* sum=5 != 3+2+1=6 */
    check(leanqbe_brep_stepv3_validate_bspline(&valid, 0ULL, 0ULL) == BREP_STEPV3_ERR_CERT,
          "wrong B-spline multiplicity sum rejected (6)");
    sb.edges[0] = saved_e0;
    valid.n_ctrl_pts = 0ULL; valid.n_knots = 0ULL;

    /* Tamper twin involution */
    u32 saved_tw = sb.hes[0].twin;
    sb.hes[0].twin = 0u;
    check(leanqbe_brep_stepv3_validate_twins(&valid) == BREP_STEPV3_ERR_CERT,
          "broken twin involution rejected (6)");
    sb.hes[0].twin = saved_tw;

    /* Tamper loop vertex closure (flip sense of he 0) */
    sb.hes[0].sense = 1u - sb.hes[0].sense;
    check(leanqbe_brep_stepv3_validate_loops(&valid) == BREP_STEPV3_ERR_CERT,
          "broken loop vertex closure rejected (6)");
    sb.hes[0].sense = 1u - sb.hes[0].sense;

    /* Tamper outer shell marked as void */
    sb.shells[0].is_void = 1u;
    check(leanqbe_brep_stepv3_validate_shells_solids(&valid) == BREP_STEPV3_ERR_CERT,
          "outer shell marked is_void=1 rejected (6)");
    sb.shells[0].is_void = 0u;

    /* Direct unit checks on all remaining exported validators & emitters */
    check(leanqbe_brep_stepv3_validate_counts_verts(&valid) == BREP_STEPV3_OK &&
          leanqbe_brep_stepv3_validate_edges_pcurves(&valid) == BREP_STEPV3_OK &&
          leanqbe_brep_stepv3_validate_faces(&valid) == BREP_STEPV3_OK &&
          leanqbe_brep_stepv3_validate_shells_solids(&valid) == BREP_STEPV3_OK &&
          leanqbe_brep_stepv3_validate_loops(&valid) == BREP_STEPV3_OK &&
          leanqbe_brep_stepv3_validate_twins(&valid) == BREP_STEPV3_OK,
          "all 6 exported validators return BREP_OK on valid scene");

    u64 p = 0ULL;
    p = leanqbe_brep_stepv3_emit_header(g_step_buf, sizeof(g_step_buf), p, 0ULL);
    p = leanqbe_brep_stepv3_emit_verts_pts(&valid, g_step_buf, sizeof(g_step_buf), p);
    p = leanqbe_brep_stepv3_emit_pcurves(&valid, g_step_buf, sizeof(g_step_buf), p);
    p = leanqbe_brep_stepv3_emit_edges_hes_loops(&valid, g_step_buf, sizeof(g_step_buf), p);
    p = leanqbe_brep_stepv3_emit_faces_shells(&valid, g_step_buf, sizeof(g_step_buf), p);
    p = leanqbe_brep_stepv3_emit_solids_absr(&valid, g_step_buf, sizeof(g_step_buf), p);
    check(p != BREP_STEPV3_OVF && p + 26ULL == exact_len,
          "direct staged call to all 6 exported emitters matches exact_len - 26 (footer)");
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            g_step_dir = argv[++i];
        }
    }
    printf("=== Stage V4b NativeBRepStepExportV3 Live x86-64 Silicon E2E Suite ===\n");
    printf("STEP output directory: %s\n", g_step_dir);

    test_box_all_modes();
    test_analytic_cylinder();
    test_analytic_sphere();
    test_analytic_cone_frustum();
    test_analytic_torus();
    test_beveled_cylinder_ellipse();
    test_rational_nurbs_cylinder();
    test_bspline_pcurve_box();
    test_quartic_ssi_sphere_minus_cyl();
    test_hollow_box_brep_with_voids();
    test_multi_solid_absr();
    test_adversarial_and_helpers();
    write_manifest();

    printf("\n=== Stage V4b E2E Summary: %d passed, %d failed ===\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
#endif
