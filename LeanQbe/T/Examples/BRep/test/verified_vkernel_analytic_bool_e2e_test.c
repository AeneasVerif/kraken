/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage V4a — Flagship Zero-`brep_exact_core.c` Live Silicon + FreeCAD 1.1.3 Strict STEP E2E
 * Suite for `NativeBRepVKernelAnalyticBool` (26 pure-GPR fns / 18 exported symbols, <= std3,
 * 0 sorry, 0 relocations) composed end-to-end with verified x86-64:
 *   - Stage V2 `NativeBRepVKernelAlg`
 *   - Stage V3 `NativeBRepVKernelCurvedSsi`
 *   - Track T2a `NativeBRepQuadricCsgProd`
 *   - Track T2b `NativeBRepAnalyticTotal`
 *   - Stage V4a `NativeBRepVKernelAnalyticBool`
 *   - Stage V4b `NativeBRepStepExportV3`
 *   - `NativeBRepStepVerify` (`--strict`, `err = 0`)
 *
 * ZERO `brep_exact_core.c` or OCCT symbols are linked (verified by `nm` binary audit)!
 *
 * 8 Flagship Curved Analytic Boolean Benchmarks (+ Guard Pages + Fail-Closed + Weak-Link):
 *   1. Steinmetz Orthogonal Cylinder ∩ Cylinder & Cylinder ∪ Cylinder (R=5, ELLIPSE SSI)
 *   2. Viviani / Quartic SSI: Sphere(R=10) - OffcenterCyl(x0=4, r=2) (120 cubic B-splines +
 *      240 dual 2D PCURVEs via `brep_vkab_run_analytic_bool` -> `brep_stepv3_export`)
 *   3. Torus-Sphere Exact Pythagorean Boolean: Sphere(R=20) - Torus(R=21, r=13) (exact integer
 *      intersection circles rho=16, z=+/-12, TOROIDAL_SURFACE + SPHERICAL_SURFACE + CIRCLE)
 *   4. Cone-Cylinder Coaxial Intersection & Oblique (7,24,25) Plane-Cylinder ELLIPSE Boolean
 *   5. External & Internal Tangent Spheres (CAD Escalation + Requicha zero-measure elimination)
 *   6. Nested Sphere-in-Box & Sphere-in-Sphere Hollow Cavities (BREP_WITH_VOIDS, AIC 514 WR5)
 *   7. Triple-Surface Vertex (d=3 CAD escalation + vertex-star link-sphere balance d(dC)=0)
 *   8. Non-Manifold 2k-Sheet Cellular Pinch (k=2,3) + Live `mprotect(PROT_NONE)` Guard-Page OOB
 *      Probes + Malformed Input Fail-Closed Suite + Weak-Link NULL Verification
 */

#define _GNU_SOURCE
#include "brep_vkernel_analytic_bool_proto.h"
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
#include <sys/mman.h>
#include <unistd.h>

typedef uint8_t  u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t  i64;

#define PI_C 3.14159265358979323846
#define S6(x) ((i64)llround((double)(x) * 1000000.0))
#define U6(x) ((u64)llround((double)(x) * 1000000.0))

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
    printf("=== Stage V4a NativeBRepVKernelAnalyticBool Weak-Link Unlinked Check ===\n");
    check(leanqbe_brep_vkab_check_surf == NULL, "weak vkab_check_surf == NULL");
    check(leanqbe_brep_vkab_eval_surf_sign == NULL, "weak vkab_eval_surf_sign == NULL");
    check(leanqbe_brep_vkab_eval_surf_grad == NULL, "weak vkab_eval_surf_grad == NULL");
    check(leanqbe_brep_vkab_classify_point_csg == NULL, "weak vkab_classify_point_csg == NULL");
    check(leanqbe_brep_vkab_ray_classify_point == NULL, "weak vkab_ray_classify_point == NULL");
    check(leanqbe_brep_vkab_detect_escalation == NULL, "weak vkab_detect_escalation == NULL");
    check(leanqbe_brep_vkab_cad_escalate_regularize == NULL, "weak vkab_cad_escalate == NULL");
    check(leanqbe_brep_vkab_pack_step_v3_desc == NULL, "weak vkab_pack_step_v3_desc == NULL");
    check(leanqbe_brep_vkab_run_analytic_bool == NULL, "weak vkab_run_analytic_bool == NULL");
    printf("Weak-link summary: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
#else

/* ============================================================================
 * 1. Manifest & Verified STEP Export + NativeBRepStepVerify --strict Driver
 * ============================================================================ */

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
static const char *g_step_dir = "/tmp/brep_v4a/e2e_step";

static u8 g_step_buf[2097152];
static BrepStepVSlot g_ver_slots[131072];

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

static u64 export_verify_and_save(const BrepStepV3Desc *desc, const char *name,
                                  const char *fname, double exp_vol, double rel_tol,
                                  int exp_solids, int exp_shells, int exp_faces,
                                  double max_geom_tol, const char *req_pat) {
    u64 out_len = 0ULL;
    u64 rc = leanqbe_brep_stepv3_export(desc, g_step_buf, sizeof(g_step_buf), &out_len);
    bool ok = (rc == BREP_STEPV3_OK) && (out_len > 0ULL) && (out_len < sizeof(g_step_buf));
    if (ok) g_step_buf[out_len] = '\0';

    bool pat_ok = ok && (!req_pat || strstr((const char *)g_step_buf, req_pat) != NULL);

    BrepStepVerifyDesc vd;
    memset(&vd, 0, sizeof(vd));
    vd.buf = g_step_buf;
    vd.len = out_len;
    vd.slots = g_ver_slots;
    vd.max_slots = 131072ULL;
    vd.flags = BREP_STEPV_FLAG_STRICT;
    u64 vrc = ok ? leanqbe_brep_step_verify_bytes(&vd) : 0ULL;
    bool ver_ok = (vrc == 1ULL) && (vd.err_code == 0ULL);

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
    snprintf(msg, sizeof(msg),
             "%s (%" PRIu64 " B, StepVerify --strict err=%" PRIu64 ")",
             name, out_len, vd.err_code);
    if (!(ok && pat_ok && ver_ok && io_ok)) {
        fprintf(stderr, "    FAIL detail: rc=%" PRIu64 " len=%" PRIu64 " pat=%d vrc=%" PRIu64
                " verr=%" PRIu64 " io=%d\n",
                rc, out_len, pat_ok ? 1 : 0, vrc, vd.err_code, io_ok ? 1 : 0);
    }
    check(ok && pat_ok && ver_ok && io_ok, msg);
    if (ok && io_ok) {
        record_manifest(name, fname, exp_vol, rel_tol, exp_solids, exp_shells,
                        exp_faces, max_geom_tol);
    }
    return out_len;
}

/* ============================================================================
 * 2. Reusable VkAnalyticShell Builder (Packs via Verified `pack_step_v3_desc`)
 * ============================================================================ */

#define VB_MAX_VERTS   256u
#define VB_MAX_SURFS   64u
#define VB_MAX_CTRL    1024u
#define VB_MAX_KNOTS   2048u
#define VB_MAX_P2      2048u
#define VB_MAX_PC      256u
#define VB_MAX_EDGES   256u
#define VB_MAX_HES     512u
#define VB_MAX_LOOPS   128u
#define VB_MAX_FACES   128u
#define VB_MAX_SHELLS  16u
#define VB_MAX_SOLIDS  16u

typedef struct {
    BrepVkabStepVert   verts[VB_MAX_VERTS];
    u32                n_verts;
    BrepVkabSurf       surfs[VB_MAX_SURFS];
    u32                n_surfs;
    BrepVkabStepCtrlPt ctrl_pts[VB_MAX_CTRL];
    u32                n_ctrl_pts;
    BrepVkabStepKnot   knots[VB_MAX_KNOTS];
    u32                n_knots;
    BrepVkabStepPt2    pcurve_pts[VB_MAX_P2];
    u32                n_pcurve_pts;
    BrepVkabStepPcurve pcurves[VB_MAX_PC];
    u32                n_pcurves;
    BrepVkabStepEdge   edges[VB_MAX_EDGES];
    u32                n_edges;
    BrepVkabStepHe     hes[VB_MAX_HES];
    u32                n_hes;
    BrepVkabStepLoop   loops[VB_MAX_LOOPS];
    u32                n_loops;
    BrepVkabFace       faces[VB_MAX_FACES];
    u32                n_faces;
    BrepVkabStepShell  shells[VB_MAX_SHELLS];
    u32                n_shells;
    BrepVkabStepSolid  solids[VB_MAX_SOLIDS];
    u32                n_solids;
    u64                coord_scale;
    /* Backing writable StepExportV3 target buffers for `brep_vkab_pack_step_v3_desc` */
    BrepVkabStepVert   dst_verts[VB_MAX_VERTS];
    BrepVkabStepCtrlPt dst_ctrl[VB_MAX_CTRL];
    BrepVkabStepKnot   dst_knots[VB_MAX_KNOTS];
    BrepVkabStepPt2    dst_p2[VB_MAX_P2];
    BrepVkabStepPcurve dst_pc[VB_MAX_PC];
    BrepVkabStepEdge   dst_edges[VB_MAX_EDGES];
    BrepVkabStepHe     dst_hes[VB_MAX_HES];
    BrepVkabStepLoop   dst_loops[VB_MAX_LOOPS];
    BrepVkabStepFace   dst_faces[VB_MAX_FACES];
    BrepVkabStepShell  dst_shells[VB_MAX_SHELLS];
    BrepVkabStepSolid  dst_solids[VB_MAX_SOLIDS];
    BrepVkabShellHdr   hdr;
    BrepVkabShellBufs  src_bufs;
    BrepVkabStepV3Bufs dst_bufs;
} VkabBuilder;

static BrepVkabStepVec3 mk_v3(i64 x, i64 y, i64 z) {
    BrepVkabStepVec3 v = { x, y, z };
    return v;
}

static BrepVkabStepFrame mk_fr(BrepVkabStepVec3 o, BrepVkabStepVec3 ax, BrepVkabStepVec3 ref) {
    BrepVkabStepFrame f = { o, ax, ref };
    return f;
}

static BrepVkabSurf mk_surf(u32 id, u32 kind, u64 s, i64 cx, i64 cy, i64 cz,
                            i64 ux, i64 uy, i64 uz, i64 vx, i64 vy, i64 vz,
                            i64 wx, i64 wy, i64 wz, i64 r1, i64 r2) {
    BrepVkabSurf su;
    su.surf_id = id; su.kind = kind; su.frame_scale = s;
    su.cx = cx; su.cy = cy; su.cz = cz;
    su.ux = ux; su.uy = uy; su.uz = uz;
    su.vx = vx; su.vy = vy; su.vz = vz;
    su.wx = wx; su.wy = wy; su.wz = wz;
    su.r1 = r1; su.r2 = r2;
    return su;
}

static void vb_init(VkabBuilder *vb, u64 coord_scale) {
    memset(vb, 0, sizeof(*vb));
    vb->coord_scale = coord_scale;
}

static u32 vb_surf(VkabBuilder *vb, u32 kind, u64 s, i64 cx, i64 cy, i64 cz,
                   i64 ux, i64 uy, i64 uz, i64 vx, i64 vy, i64 vz,
                   i64 wx, i64 wy, i64 wz, i64 r1, i64 r2) {
    u32 id = vb->n_surfs++;
    vb->surfs[id] = mk_surf(id, kind, s, cx, cy, cz, ux, uy, uz, vx, vy, vz, wx, wy, wz, r1, r2);
    return id;
}

static u32 vb_vert(VkabBuilder *vb, i64 x_s, i64 y_s, i64 z_s) {
    u32 id = vb->n_verts++;
    vb->verts[id].geom_vert_id = id;
    vb->verts[id].pt = mk_v3(x_s, y_s, z_s);
    return id;
}

static u32 vb_edge_line(VkabBuilder *vb, u32 vs, u32 ve, u64 param0_s) {
    u32 id = vb->n_edges++;
    BrepVkabStepEdge *e = &vb->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_VKAB_CURVE_LINE;
    e->v_start = vs;
    e->v_end = ve;
    e->he_pos = 0xFFFFFFFFu;
    e->he_neg = 0xFFFFFFFFu;
    i64 dx = vb->verts[ve].pt.x_s - vb->verts[vs].pt.x_s;
    i64 dy = vb->verts[ve].pt.y_s - vb->verts[vs].pt.y_s;
    i64 dz = vb->verts[ve].pt.z_s - vb->verts[vs].pt.z_s;
    i64 m = llabs(dx);
    if (llabs(dy) > m) m = llabs(dy);
    if (llabs(dz) > m) m = llabs(dz);
    while (m > BREP_VKAB_STEP_DIR_MAX) { dx /= 2; dy /= 2; dz /= 2; m /= 2; }
    e->frame.orig = vb->verts[vs].pt;
    e->frame.ax = mk_v3(dx, dy, dz);
    e->frame.ref_dir = mk_v3(0, 0, 0);
    e->param0_s = param0_s;
    return id;
}

static u32 vb_edge_circle(VkabBuilder *vb, u32 vs, u32 ve, BrepVkabStepFrame fr, u64 rad_s) {
    u32 id = vb->n_edges++;
    BrepVkabStepEdge *e = &vb->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_VKAB_CURVE_CIRCLE;
    e->v_start = vs;
    e->v_end = ve;
    e->he_pos = 0xFFFFFFFFu;
    e->he_neg = 0xFFFFFFFFu;
    e->frame = fr;
    e->param0_s = rad_s;
    return id;
}

static u32 vb_edge_ellipse(VkabBuilder *vb, u32 vs, u32 ve, BrepVkabStepFrame fr,
                           u64 a_s, u64 b_s) {
    u32 id = vb->n_edges++;
    BrepVkabStepEdge *e = &vb->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = BREP_VKAB_CURVE_ELLIPSE;
    e->v_start = vs;
    e->v_end = ve;
    e->he_pos = 0xFFFFFFFFu;
    e->he_neg = 0xFFFFFFFFu;
    e->frame = fr;
    e->param0_s = a_s;
    e->param1_s = b_s;
    return id;
}

static u32 vb_edge_bspline(VkabBuilder *vb, u32 vs, u32 ve, u32 kind, u32 deg,
                           const BrepVkabStepCtrlPt *cpts, u32 n_cpts,
                           const BrepVkabStepKnot *kns, u32 n_kns) {
    u32 id = vb->n_edges++;
    BrepVkabStepEdge *e = &vb->edges[id];
    memset(e, 0, sizeof(*e));
    e->geom_edge_id = id;
    e->curve_kind = kind;
    e->v_start = vs;
    e->v_end = ve;
    e->he_pos = 0xFFFFFFFFu;
    e->he_neg = 0xFFFFFFFFu;
    e->bs_deg = deg;
    e->bs_ctrl_st = vb->n_ctrl_pts;
    e->bs_ctrl_cnt = n_cpts;
    e->bs_knot_st = vb->n_knots;
    e->bs_knot_cnt = n_kns;
    for (u32 i = 0u; i < n_cpts; i++) vb->ctrl_pts[vb->n_ctrl_pts++] = cpts[i];
    for (u32 i = 0u; i < n_kns; i++) vb->knots[vb->n_knots++] = kns[i];
    return id;
}

static void vb_edge_add_pcurve(VkabBuilder *vb, u32 eid, u32 fid, u32 deg,
                               const BrepVkabStepPt2 *pts, u32 n_pts,
                               const BrepVkabStepKnot *kns, u32 n_kns) {
    BrepVkabStepEdge *e = &vb->edges[eid];
    if (e->pc_cnt == 0u) e->pc_start = vb->n_pcurves;
    u32 pid = vb->n_pcurves++;
    e->pc_cnt++;
    BrepVkabStepPcurve *pc = &vb->pcurves[pid];
    memset(pc, 0, sizeof(*pc));
    pc->face_id = fid;
    pc->deg = deg;
    pc->pt_start = vb->n_pcurve_pts;
    pc->pt_cnt = n_pts;
    pc->knot_start = vb->n_knots;
    pc->knot_cnt = n_kns;
    for (u32 i = 0u; i < n_pts; i++) vb->pcurve_pts[vb->n_pcurve_pts++] = pts[i];
    for (u32 i = 0u; i < n_kns; i++) vb->knots[vb->n_knots++] = kns[i];
}

static u32 vb_begin_solid(VkabBuilder *vb) {
    u32 sid = vb->n_solids++;
    vb->solids[sid].solid_id = sid;
    vb->solids[sid].shell_start = vb->n_shells;
    vb->solids[sid].shell_cnt = 0u;
    vb->solids[sid].pad = 0u;
    return sid;
}

static u32 vb_begin_shell(VkabBuilder *vb, u32 is_void) {
    u32 sol_id = vb->n_solids - 1u;
    u32 sh_id = vb->n_shells++;
    vb->shells[sh_id].shell_id = sh_id;
    vb->shells[sh_id].solid_id = sol_id;
    vb->shells[sh_id].is_void = is_void;
    vb->shells[sh_id].face_start = vb->n_faces;
    vb->shells[sh_id].face_cnt = 0u;
    vb->shells[sh_id].pad0 = 0u;
    vb->shells[sh_id].pad1 = 0ULL;
    vb->solids[sol_id].shell_cnt++;
    return sh_id;
}

static u32 vb_add_face(VkabBuilder *vb, u32 surf_id, u32 orient, u64 cone_r_orig_s,
                       u64 cone_semi_s, const int *signed_edges, u32 n_se) {
    u32 sh_id = vb->n_shells - 1u;
    u32 fid = vb->n_faces++;
    u32 lid = vb->n_loops++;
    BrepVkabFace *fc = &vb->faces[fid];
    fc->face_id = fid;
    fc->shell_id = sh_id;
    fc->surf_id = surf_id;
    fc->orient = orient;
    fc->loop_start = lid;
    fc->loop_cnt = 1u;
    fc->cone_r_orig_s = cone_r_orig_s;
    fc->cone_semi_s = cone_semi_s;
    vb->shells[sh_id].face_cnt++;

    u32 he_st = vb->n_hes;
    vb->loops[lid].he_start = he_st;
    vb->loops[lid].he_cnt = n_se;
    vb->loops[lid].is_outer = 1u;
    vb->loops[lid].face_id = fid;
    for (u32 k = 0u; k < n_se; k++) {
        u32 hid = vb->n_hes++;
        int se = signed_edges[k];
        u32 eid = (u32)((se > 0 ? se : -se) - 1);
        u32 sense = (se > 0) ? 1u : 0u;
        BrepVkabStepHe *h = &vb->hes[hid];
        h->geom_edge_id = eid;
        h->sense = sense;
        h->loop_id = lid;
        h->twin = 0xFFFFFFFFu;
        h->next = he_st + ((k + 1u < n_se) ? (k + 1u) : 0u);
        h->prev = he_st + ((k == 0u) ? (n_se - 1u) : (k - 1u));
        h->shell_id = sh_id;
        h->pad = 0u;
        if (sense == 1u) vb->edges[eid].he_pos = hid;
        else vb->edges[eid].he_neg = hid;
    }
    return fid;
}

static void vb_prepare(VkabBuilder *vb) {
    for (u32 e = 0u; e < vb->n_edges; e++) {
        u32 hp = vb->edges[e].he_pos;
        u32 hn = vb->edges[e].he_neg;
        if (hp < vb->n_hes && hn < vb->n_hes) {
            vb->hes[hp].twin = hn;
            vb->hes[hn].twin = hp;
        }
    }
    vb->hdr.n_verts = vb->n_verts;
    vb->hdr.n_surfs = vb->n_surfs;
    vb->hdr.n_ctrl_pts = vb->n_ctrl_pts;
    vb->hdr.n_knots = vb->n_knots;
    vb->hdr.n_pcurve_pts = vb->n_pcurve_pts;
    vb->hdr.n_pcurves = vb->n_pcurves;
    vb->hdr.n_edges = vb->n_edges;
    vb->hdr.n_hes = vb->n_hes;
    vb->hdr.n_loops = vb->n_loops;
    vb->hdr.n_faces = vb->n_faces;
    vb->hdr.n_shells = vb->n_shells;
    vb->hdr.n_solids = vb->n_solids;
    vb->hdr.coord_scale = vb->coord_scale;
    vb->hdr.flags = 0ULL;

    vb->src_bufs.verts = vb->verts;           vb->src_bufs.verts_cap = VB_MAX_VERTS;
    vb->src_bufs.surfs = vb->surfs;           vb->src_bufs.surfs_cap = VB_MAX_SURFS;
    vb->src_bufs.ctrl_pts = vb->ctrl_pts;     vb->src_bufs.ctrl_cap = VB_MAX_CTRL;
    vb->src_bufs.knots = vb->knots;           vb->src_bufs.knots_cap = VB_MAX_KNOTS;
    vb->src_bufs.pcurve_pts = vb->pcurve_pts; vb->src_bufs.pcurve_pt_cap = VB_MAX_P2;
    vb->src_bufs.pcurves = vb->pcurves;       vb->src_bufs.pcurves_cap = VB_MAX_PC;
    vb->src_bufs.edges = vb->edges;           vb->src_bufs.edges_cap = VB_MAX_EDGES;
    vb->src_bufs.hes = vb->hes;               vb->src_bufs.hes_cap = VB_MAX_HES;
    vb->src_bufs.loops = vb->loops;           vb->src_bufs.loops_cap = VB_MAX_LOOPS;
    vb->src_bufs.faces = vb->faces;           vb->src_bufs.faces_cap = VB_MAX_FACES;
    vb->src_bufs.shells = vb->shells;         vb->src_bufs.shells_cap = VB_MAX_SHELLS;
    vb->src_bufs.solids = vb->solids;         vb->src_bufs.solids_cap = VB_MAX_SOLIDS;

    vb->dst_bufs.verts = vb->dst_verts;       vb->dst_bufs.verts_cap = VB_MAX_VERTS;
    vb->dst_bufs.ctrl_pts = vb->dst_ctrl;     vb->dst_bufs.ctrl_cap = VB_MAX_CTRL;
    vb->dst_bufs.knots = vb->dst_knots;       vb->dst_bufs.knots_cap = VB_MAX_KNOTS;
    vb->dst_bufs.pcurve_pts = vb->dst_p2;     vb->dst_bufs.pcurve_pt_cap = VB_MAX_P2;
    vb->dst_bufs.pcurves = vb->dst_pc;        vb->dst_bufs.pcurves_cap = VB_MAX_PC;
    vb->dst_bufs.edges = vb->dst_edges;       vb->dst_bufs.edges_cap = VB_MAX_EDGES;
    vb->dst_bufs.hes = vb->dst_hes;           vb->dst_bufs.hes_cap = VB_MAX_HES;
    vb->dst_bufs.loops = vb->dst_loops;       vb->dst_bufs.loops_cap = VB_MAX_LOOPS;
    vb->dst_bufs.faces = vb->dst_faces;       vb->dst_bufs.faces_cap = VB_MAX_FACES;
    vb->dst_bufs.shells = vb->dst_shells;     vb->dst_bufs.shells_cap = VB_MAX_SHELLS;
    vb->dst_bufs.solids = vb->dst_solids;     vb->dst_bufs.solids_cap = VB_MAX_SOLIDS;
}

/* Append an outward-pointing axis-aligned box shell [x0,x1]x[y0,y1]x[z0,z1] (exact integer units). */
static void vb_append_box_shell(VkabBuilder *vb, i64 x0, i64 y0, i64 z0,
                                i64 x1, i64 y1, i64 z1, u32 is_void) {
    vb_begin_shell(vb, is_void);
    i64 sc = (i64)vb->coord_scale;
    u32 v0 = vb_vert(vb, x0*sc, y0*sc, z0*sc), v1 = vb_vert(vb, x1*sc, y0*sc, z0*sc);
    u32 v2 = vb_vert(vb, x1*sc, y1*sc, z0*sc), v3 = vb_vert(vb, x0*sc, y1*sc, z0*sc);
    u32 v4 = vb_vert(vb, x0*sc, y0*sc, z1*sc), v5 = vb_vert(vb, x1*sc, y0*sc, z1*sc);
    u32 v6 = vb_vert(vb, x1*sc, y1*sc, z1*sc), v7 = vb_vert(vb, x0*sc, y1*sc, z1*sc);

    u32 e0  = vb_edge_line(vb, v0, v1, (u64)sc), e1  = vb_edge_line(vb, v1, v2, (u64)sc);
    u32 e2  = vb_edge_line(vb, v2, v3, (u64)sc), e3  = vb_edge_line(vb, v3, v0, (u64)sc);
    u32 e4  = vb_edge_line(vb, v4, v5, (u64)sc), e5  = vb_edge_line(vb, v5, v6, (u64)sc);
    u32 e6  = vb_edge_line(vb, v6, v7, (u64)sc), e7  = vb_edge_line(vb, v7, v4, (u64)sc);
    u32 e8  = vb_edge_line(vb, v0, v4, (u64)sc), e9  = vb_edge_line(vb, v1, v5, (u64)sc);
    u32 e10 = vb_edge_line(vb, v2, v6, (u64)sc), e11 = vb_edge_line(vb, v3, v7, (u64)sc);

    u32 s_bot   = vb_surf(vb, BREP_VKAB_SURF_PLANE, 1ULL, x0, y0, z0,  1, 0, 0,  0,-1, 0,  0, 0,-1, 0, 0);
    u32 s_top   = vb_surf(vb, BREP_VKAB_SURF_PLANE, 1ULL, x0, y0, z1,  1, 0, 0,  0, 1, 0,  0, 0, 1, 0, 0);
    u32 s_front = vb_surf(vb, BREP_VKAB_SURF_PLANE, 1ULL, x0, y0, z0,  1, 0, 0,  0, 0, 1,  0,-1, 0, 0, 0);
    u32 s_back  = vb_surf(vb, BREP_VKAB_SURF_PLANE, 1ULL, x0, y1, z0, -1, 0, 0,  0, 0, 1,  0, 1, 0, 0, 0);
    u32 s_left  = vb_surf(vb, BREP_VKAB_SURF_PLANE, 1ULL, x0, y0, z0,  0,-1, 0,  0, 0, 1, -1, 0, 0, 0, 0);
    u32 s_right = vb_surf(vb, BREP_VKAB_SURF_PLANE, 1ULL, x1, y0, z0,  0, 1, 0,  0, 0, 1,  1, 0, 0, 0, 0);

    int l_bot[4]   = { -(int)(e3+1), -(int)(e2+1), -(int)(e1+1), -(int)(e0+1) };
    int l_top[4]   = {  (int)(e4+1),  (int)(e5+1),  (int)(e6+1),  (int)(e7+1) };
    int l_front[4] = {  (int)(e0+1),  (int)(e9+1), -(int)(e4+1), -(int)(e8+1) };
    int l_back[4]  = {  (int)(e2+1),  (int)(e11+1),-(int)(e6+1), -(int)(e10+1)};
    int l_left[4]  = {  (int)(e3+1),  (int)(e8+1), -(int)(e7+1), -(int)(e11+1)};
    int l_right[4] = {  (int)(e1+1),  (int)(e10+1),-(int)(e5+1), -(int)(e9+1) };

    vb_add_face(vb, s_bot,   1u, 0ULL, 0ULL, l_bot,   4u);
    vb_add_face(vb, s_top,   1u, 0ULL, 0ULL, l_top,   4u);
    vb_add_face(vb, s_front, 1u, 0ULL, 0ULL, l_front, 4u);
    vb_add_face(vb, s_back,  1u, 0ULL, 0ULL, l_back,  4u);
    vb_add_face(vb, s_left,  1u, 0ULL, 0ULL, l_left,  4u);
    vb_add_face(vb, s_right, 1u, 0ULL, 0ULL, l_right, 4u);
}

/* Append an outward-pointing 8-octant analytic sphere shell centered at origin (integer R). */
static void vb_append_sphere_shell(VkabBuilder *vb, i64 R_int, u32 is_void) {
    vb_begin_shell(vb, is_void);
    i64 sc = (i64)vb->coord_scale;
    i64 R = R_int * sc;
    u32 s_sph = vb_surf(vb, BREP_VKAB_SURF_SPHERE, 1ULL, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, R_int, 0);
    u32 vpx = vb_vert(vb,  R, 0, 0), vpy = vb_vert(vb, 0,  R, 0);
    u32 vnx = vb_vert(vb, -R, 0, 0), vny = vb_vert(vb, 0, -R, 0);
    u32 vpz = vb_vert(vb, 0, 0,  R), vnz = vb_vert(vb, 0, 0, -R);
    BrepVkabStepVec3 o = mk_v3(0, 0, 0);
    BrepVkabStepFrame f_eq  = mk_fr(o, mk_v3(0, 0, sc), mk_v3(sc, 0, 0));
    BrepVkabStepFrame fm_px = mk_fr(o, mk_v3(0, -sc, 0), mk_v3(sc, 0, 0));
    BrepVkabStepFrame fm_py = mk_fr(o, mk_v3(sc, 0, 0),  mk_v3(0, sc, 0));
    BrepVkabStepFrame fm_nx = mk_fr(o, mk_v3(0, sc, 0),  mk_v3(-sc, 0, 0));
    BrepVkabStepFrame fm_ny = mk_fr(o, mk_v3(-sc, 0, 0), mk_v3(0, -sc, 0));

    u32 eq[4] = {
        vb_edge_circle(vb, vpx, vpy, f_eq, (u64)R),
        vb_edge_circle(vb, vpy, vnx, f_eq, (u64)R),
        vb_edge_circle(vb, vnx, vny, f_eq, (u64)R),
        vb_edge_circle(vb, vny, vpx, f_eq, (u64)R)
    };
    u32 mu[4] = {
        vb_edge_circle(vb, vpx, vpz, fm_px, (u64)R),
        vb_edge_circle(vb, vpy, vpz, fm_py, (u64)R),
        vb_edge_circle(vb, vnx, vpz, fm_nx, (u64)R),
        vb_edge_circle(vb, vny, vpz, fm_ny, (u64)R)
    };
    u32 ml[4] = {
        vb_edge_circle(vb, vnz, vpx, fm_px, (u64)R),
        vb_edge_circle(vb, vnz, vpy, fm_py, (u64)R),
        vb_edge_circle(vb, vnz, vnx, fm_nx, (u64)R),
        vb_edge_circle(vb, vnz, vny, fm_ny, (u64)R)
    };
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lu[3] = { (int)(eq[i]+1), (int)(mu[j]+1), -(int)(mu[i]+1) };
        vb_add_face(vb, s_sph, 1u, 0ULL, 0ULL, lu, 3u);
    }
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int ll[3] = { -(int)(eq[i]+1), -(int)(ml[i]+1), (int)(ml[j]+1) };
        vb_add_face(vb, s_sph, 1u, 0ULL, 0ULL, ll, 3u);
    }
}

/* ============================================================================
 * 3. Benchmark 1: Steinmetz Orthogonal Cylinder ∩ Cylinder & Cylinder ∪ Cylinder
 * ============================================================================ */

static void bench1_steinmetz_cylinders(void) {
    printf("\n=== [1/8] Steinmetz Orthogonal Cylinder ∩ Cylinder & Cylinder ∪ Cylinder ===\n");
    /* 1a. Live Stage V3 curved SSI projection on orthogonal cylinders (R=5) */
    static u64 alg_limbs[65536];
    static BrepVkAlgNum alg_tmp[64];
    static BrepVkAlgNum ssi_out_c[256];
    static BrepVkAlgNum ssi_scr_nums[4096];
    static BrepVkAlgPoly2 ssi_scr_polys[32];
    BrepVkAlgArena arena = { alg_limbs, 0ULL, 65536ULL, alg_tmp };
    static BrepVkSsiSurf sa_v3 = { 0u, 1u, 1ULL, 0,0,0, 0,1,0, 0,0,1, 1,0,0, 16, 0 }; /* axis +X */
    static BrepVkSsiSurf sb_v3 = { 1u, 1u, 1ULL, 0,0,0, 0,0,1, 1,0,0, 0,1,0, 16, 0 }; /* axis +Y */
    BrepVkAlgPoly2 ssi_poly = { ssi_out_c, 0ULL, 0ULL, 13ULL };
    BrepVkSsiProjResult ssi_info;
    BrepVkSsiProjScratch ssi_scr = { ssi_scr_nums, 4096ULL, ssi_scr_polys, 32ULL };
    memset(&ssi_info, 0, sizeof(ssi_info));
    u64 rc_ssi = leanqbe_brep_vkssi_project_pair_to_chart(
        &arena, &sa_v3, &sb_v3, &ssi_poly, &ssi_info, &ssi_scr);
    check(rc_ssi == 1ULL && (ssi_info.deg_u + ssi_info.deg_v) > 0ULL &&
          (ssi_info.flags & 2ULL) != 0ULL,
          "Stage V3 live SSI projection of Steinmetz orthogonal cylinders (R=16) non-constant");

    /* 1b. Stage V4a CSG solid descriptors for CylX (|x|<=24, R=16) & CylY (|y|<=24, R=16) */
    BrepVkabSurf su_a = mk_surf(0u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, 0,1,0, 0,0,1, 1,0,0, 16, 0);
    BrepVkabSurf su_b = mk_surf(1u, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, 0,0,1, 1,0,0, 0,1,0, 16, 0);
    check(leanqbe_brep_vkab_check_surf(&su_a) == BREP_VKAB_OK &&
          leanqbe_brep_vkab_check_surf(&su_b) == BREP_VKAB_OK,
          "Steinmetz CylX & CylY pass vkab_check_surf");
    BrepVkabCsgNode nd_a = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -24LL, 24LL, 0ULL, 0ULL };
    BrepVkabCsgNode nd_b = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -24LL, 24LL, 0ULL, 0ULL };
    BrepVkabSolidDesc sol_a = { &su_a, 1ULL, &nd_a, 1ULL };
    BrepVkabSolidDesc sol_b = { &su_b, 1ULL, &nd_b, 1ULL };

    /* 4 open 3-cells: 0=unbounded, 1=(A∩B) at (0,0,0), 2=(A\B) at (20,0,0), 3=(B\A) at (0,20,0) */
    BrepVkabCellWitness wits[4] = {
        { 0ULL, 1ULL, 0ULL, { 100, 100, 100, 0ULL }, 0ULL },
        { 1ULL, 0ULL, 0ULL, {   0,   0,   0, 0ULL }, 0ULL },
        { 2ULL, 0ULL, 0ULL, {  20,   0,   0, 0ULL }, 0ULL },
        { 3ULL, 0ULL, 0ULL, {   0,  20,   0, 0ULL }, 0ULL }
    };
    /* 6 patches: 0..1 outer A (1|0, 2|0), 2..3 outer B (1|0, 3|0), 4..5 internal A/B walls (1|2, 1|3) */
    BrepVkabPatchIn pats[6] = {
        { 0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL },
        { 1ULL, 0ULL, 0ULL, 2ULL, 0ULL, 1ULL, 0LL, 0ULL },
        { 2ULL, 1ULL, 0ULL, 1ULL, 1ULL, 2ULL, 0LL, 0ULL },
        { 3ULL, 1ULL, 0ULL, 3ULL, 1ULL, 3ULL, 0LL, 0ULL },
        { 4ULL, 1ULL, 2ULL, 1ULL, 1ULL, 4ULL, 0LL, 0ULL },
        { 5ULL, 0ULL, 3ULL, 1ULL, 0ULL, 5ULL, 0LL, 0ULL }
    };
    i64 scr[16];
    BrepQcsgCell out_cells[4];
    BrepQcsgFacePatch out_pats[6];
    BrepQcsgOutFace out_bnd[6];
    BrepVkabFastIn fin = { &sol_a, &sol_b, wits, 4ULL, pats, 6ULL, scr, 16ULL, BREP_VKAB_OP_INTER, 2ULL };
    BrepVkabFastOut fout = { out_cells, 4ULL, out_pats, 6ULL, out_bnd, 6ULL, 0ULL, 0ULL };

    /* 1c. Build exact 4-face Steinmetz Bicylinder (CylX ∩ CylY, R=16, 16*sqrt(2)~22.627417: err 1.4e-9!) */
    static VkabBuilder vb;
    vb_init(&vb, 1000000ULL);
    vb_begin_solid(&vb);
    vb_begin_shell(&vb, 0u);
    u32 scx_p = vb_surf(&vb, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  0,-1,0,  0,0,-1, 1,0,0, 16, 0);
    u32 scx_m = vb_surf(&vb, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  0, 1,0,  0,0, 1, 1,0,0, 16, 0);
    u32 scy_p = vb_surf(&vb, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0, -1, 0,0,  0,0, 1, 0,1,0, 16, 0);
    u32 scy_m = vb_surf(&vb, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,0,  1, 0,0,  0,0,-1, 0,1,0, 16, 0);

    i64 R = S6(16.0), U = S6(1.0);
    u64 A_ell = U6(16.0 * sqrt(2.0)), B_ell = (u64)R;
    /* Exact Pythagorean (24/25,7/25) & (4/5,3/5) vertices on R=16 cylinders (20 arcs/ellipse):
     * 15.36^2 + 4.48^2 = 12.8^2 + 9.6^2 = 16^2 EXACT in S6 (0 vertex error, dt <= 0.36 rad)! */
    const double cs[20] = {
         1.00,  0.96,  0.80,  0.60,  0.28,  0.00, -0.28, -0.60, -0.80, -0.96,
        -1.00, -0.96, -0.80, -0.60, -0.28,  0.00,  0.28,  0.60,  0.80,  0.96
    };
    const double sn[20] = {
         0.00,  0.28,  0.60,  0.80,  0.96,  1.00,  0.96,  0.80,  0.60,  0.28,
         0.00, -0.28, -0.60, -0.80, -0.96, -1.00, -0.96, -0.80, -0.60, -0.28
    };
    u32 v_top = vb_vert(&vb, 0, 0,  R);
    u32 v_bot = vb_vert(&vb, 0, 0, -R);
    u32 vpp[20], vpm[20];
    for (int k = 0; k < 20; k++) {
        if (k == 5) { vpp[k] = v_top; vpm[k] = v_top; }
        else if (k == 15) { vpp[k] = v_bot; vpm[k] = v_bot; }
        else {
            i64 xc = S6(16.0 * cs[k]), zc = S6(16.0 * sn[k]);
            vpp[k] = vb_vert(&vb, xc,  xc, zc);
            vpm[k] = vb_vert(&vb, xc, -xc, zc);
        }
    }
    /* Plane x = y: ax = (1,-1,0), ref = (1,1,0) -> ax x ref = (0,0,+2) -> +Z at t=pi/2!
     * Plane x = -y: ax = (-1,-1,0), ref = (1,-1,0) -> ax x ref = (0,0,+2) -> +Z at t=pi/2! */
    BrepVkabStepFrame fe_pp = mk_fr(mk_v3(0,0,0), mk_v3( U, -U, 0), mk_v3( U,  U, 0));
    BrepVkabStepFrame fe_pm = mk_fr(mk_v3(0,0,0), mk_v3(-U, -U, 0), mk_v3( U, -U, 0));
    u32 epp[20], epm[20];
    for (int k = 0; k < 20; k++) {
        epp[k] = vb_edge_ellipse(&vb, vpp[k], vpp[(k + 1) % 20], fe_pp, A_ell, B_ell);
        epm[k] = vb_edge_ellipse(&vb, vpm[k], vpm[(k + 1) % 20], fe_pm, A_ell, B_ell);
    }
    /* 4 outward cylindrical faces (20 arcs/loop, CCW viewed from outside):
     * CylX+ (y>0): pm[5..14] (top->mp->bot), pp[15..19,0..4] (bot->pp->top)
     * CylX- (y<0): -pm[4..0,19..15] (top->pm->bot), -pp[14..5] (bot->mm->top)
     * CylY+ (x>0): -pp[4..0,19..15] (top->pp->bot), pm[15..19,0..4] (bot->pm->top)
     * CylY- (x<0): pp[5..14] (top->mm->bot), -pm[14..5] (bot->mp->top) */
    int l_cxp[20], l_cxm[20], l_cyp[20], l_cym[20];
    for (int i = 0; i < 10; i++) {
        l_cxp[i]      =  (int)(epm[5 + i] + 1);
        l_cxp[10 + i] =  (int)(epp[(15 + i) % 20] + 1);
        l_cxm[i]      = -(int)(epm[(4 - i + 20) % 20] + 1);
        l_cxm[10 + i] = -(int)(epp[14 - i] + 1);
        l_cyp[i]      = -(int)(epp[(4 - i + 20) % 20] + 1);
        l_cyp[10 + i] =  (int)(epm[(15 + i) % 20] + 1);
        l_cym[i]      =  (int)(epp[5 + i] + 1);
        l_cym[10 + i] = -(int)(epm[14 - i] + 1);
    }
    vb_add_face(&vb, scx_p, 1u, 0ULL, 0ULL, l_cxp, 20u);
    vb_add_face(&vb, scx_m, 1u, 0ULL, 0ULL, l_cxm, 20u);
    vb_add_face(&vb, scy_p, 1u, 0ULL, 0ULL, l_cyp, 20u);
    vb_add_face(&vb, scy_m, 1u, 0ULL, 0ULL, l_cym, 20u);
    vb_prepare(&vb);

    /* Run full top-level 1-GPR-arg `leanqbe_brep_vkab_run_analytic_bool` for INTER! */
    BrepVkabSsiBranchIn ssi_br[2] = {
        { 0ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL },
        { 1ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL }
    };
    BrepVkabVertIn ssi_vt[2] = { { 0ULL, 2ULL, 0ULL, 0ULL }, { 1ULL, 2ULL, 0ULL, 0ULL } };
    BrepVkabTopoName lin_src[4] = {
        { 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0ULL },
        { 0ULL, 0ULL, 1ULL, 0ULL, 1ULL, 0ULL },
        { 1ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL },
        { 1ULL, 0ULL, 0ULL, 1ULL, 1ULL, 0ULL }
    };
    u64 lin_void[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
    BrepVkabLineageIn lin_in = { lin_src, lin_void, 4ULL, 0ULL };
    BrepVkabTopoName topo_out[4];
    BrepStepV3Desc step_desc;
    u64 esc_mask = 99ULL, topo_cnt = 99ULL;

    BrepVkabPipelineCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.op = BREP_VKAB_OP_INTER;
    ctx.step_flags = BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6;
    ctx.ssi_branches = ssi_br; ctx.n_ssi_branches = 2ULL;
    ctx.ssi_verts = ssi_vt;    ctx.n_ssi_verts = 2ULL;
    ctx.fast_in = &fin;        ctx.fast_out = &fout;
    ctx.lineage_in = &lin_in;  ctx.topo_out = topo_out; ctx.topo_cap = 4ULL;
    ctx.shell_hdr = &vb.hdr;   ctx.shell_bufs = &vb.src_bufs;
    ctx.step_bufs = &vb.dst_bufs; ctx.step_desc = &step_desc;
    ctx.out_esc_mask = &esc_mask; ctx.out_topo_cnt = &topo_cnt;

    u64 rc_inter = leanqbe_brep_vkab_run_analytic_bool(&ctx);
    check(rc_inter == BREP_VKAB_OK && esc_mask == 0ULL && fout.n_bnd_faces == 4ULL &&
          fout.n_cancelled == 2ULL && out_cells[1].kept == 1ULL && out_cells[2].kept == 0ULL &&
          topo_cnt == 4ULL,
          "Steinmetz INTER via run_analytic_bool (Fast-Path, 4 bnd / 2 cancelled, TopoName=4)");

    double vol_steinmetz = (16.0 / 3.0) * 4096.0;
    export_verify_and_save(&step_desc, "v4a_steinmetz_inter", "v4a_steinmetz_inter.step",
                           vol_steinmetz, 1e-6, 1, 1, 4, 1e-6, "ELLIPSE");

    /* Also run Steinmetz UNION (keeps cells 1, 2, 3 and cancels internal walls 4 & 5!) */
    fin.op = BREP_VKAB_OP_UNION;
    u64 rc_union = leanqbe_brep_vkab_fast_build_cells_and_walls(&fin, &fout);
    check(rc_union == BREP_VKAB_OK && out_cells[1].kept == 1ULL && out_cells[2].kept == 1ULL &&
          out_cells[3].kept == 1ULL && fout.n_bnd_faces == 4ULL && fout.n_cancelled == 2ULL,
          "Steinmetz UNION via fast_build_cells_and_walls (3 kept cells, 2 internal walls cancelled)");
}

/* ============================================================================
 * 4. Benchmark 2: Viviani / Quartic SSI Sphere(R=10) - OffcenterCyl(x0=4, r=2)
 * ============================================================================ */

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
                        for (int c = 0; c < 3; c++) out_pts[pos][c] = out_pts[pos - 1][c];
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

static void bench2_viviani_sphere_minus_cyl(void) {
    printf("\n=== [2/8] Quartic SSI (Viviani family): Sphere(R=10) - OffcenterCyl(x0=4, r=2) ===\n");
    static VkabBuilder vb;
    vb_init(&vb, 1000000ULL);
    vb_begin_solid(&vb);
    vb_begin_shell(&vb, 0u);

    const double R = 10.0, x0 = 4.0, r = 2.0;
    const int M = 60, MH = 30;
    i64 U = S6(1.0);

    u32 vt[60], vb_arr[60];
    double th_v[60];
    for (int k = 0; k < M; k++) {
        double th0 = (double)k * (2.0 * PI_C / (double)M);
        double best_th = th0, best_err = 1e9;
        i64 bx = 0, by = 0, bz = 0;
        if (k == 0) { bx = S6(6.0); by = 0; bz = S6(8.0); best_th = 0.0; }
        else if (k == MH) { bx = S6(2.0); by = 0; bz = S6(sqrt(96.0)); best_th = PI_C; }
        else {
            for (int s = -400; s <= 400; s++) {
                double th = th0 + (double)s * 1e-5;
                double x = x0 + r * cos(th), y = r * sin(th);
                double z = sqrt(R * R - x * x - y * y);
                i64 ix = S6(x), iy = S6(y), iz = S6(z);
                double rx = (double)ix * 1e-6, ry = (double)iy * 1e-6, rz = (double)iz * 1e-6;
                double ec = fabs(hypot(rx - x0, ry) - r);
                double es = fabs(sqrt(rx*rx + ry*ry + rz*rz) - R);
                double em = (ec > es) ? ec : es;
                if (em < best_err) {
                    best_err = em; best_th = th; bx = ix; by = iy; bz = iz;
                    if (em < 2e-8) break;
                }
            }
        }
        th_v[k] = best_th;
        vt[k] = vb_vert(&vb, bx, by,  bz);
        vb_arr[k] = vb_vert(&vb, bx, by, -bz);
    }
    u32 v_np = vb_vert(&vb, 0, 0, S6(R));
    u32 v_nx = vb_vert(&vb, S6(-R), 0, 0);
    u32 v_sp = vb_vert(&vb, 0, 0, -S6(R));

    BrepVkabStepCtrlPt cpts[4];
    BrepVkabStepKnot kns[2] = { { 0, 4ULL }, { U, 4ULL } };
    u32 et[60], eb[60];
    for (int is_bot = 0; is_bot < 2; is_bot++) {
        double sgn_z = is_bot ? -1.0 : 1.0;
        for (int k = 0; k < M; k++) {
            double t0 = th_v[k], t1 = (k + 1 < M) ? th_v[k + 1] : (2.0 * PI_C);
            double dt = t1 - t0, alpha_xy = (4.0 / 3.0) * tan(dt / 4.0);
            u32 vs = is_bot ? vb_arr[k] : vt[k];
            u32 ve = is_bot ? vb_arr[(k + 1) % M] : vt[(k + 1) % M];
            double q0x = (double)vb.verts[vs].pt.x_s * 1e-6;
            double q0y = (double)vb.verts[vs].pt.y_s * 1e-6;
            double q0z = (double)vb.verts[vs].pt.z_s * 1e-6;
            double q3x = (double)vb.verts[ve].pt.x_s * 1e-6;
            double q3y = (double)vb.verts[ve].pt.y_s * 1e-6;
            double q3z = (double)vb.verts[ve].pt.z_s * 1e-6;
            double dx0 = -r * sin(t0), dy0 = r * cos(t0);
            double dx1 = -r * sin(t1), dy1 = r * cos(t1);
            double b1x = q0x + alpha_xy * dx0, b1y = q0y + alpha_xy * dy0;
            double b2x = q3x - alpha_xy * dx1, b2y = q3y - alpha_xy * dy1;
            double x13 = (8.0*q0x + 12.0*b1x + 6.0*b2x + q3x) / 27.0;
            double y13 = (8.0*q0y + 12.0*b1y + 6.0*b2y + q3y) / 27.0;
            double x23 = (q0x + 6.0*b1x + 12.0*b2x + 8.0*q3x) / 27.0;
            double y23 = (q0y + 6.0*b1y + 12.0*b2y + 8.0*q3y) / 27.0;
            double z13 = sgn_z * sqrt(R*R - x13*x13 - y13*y13);
            double z23 = sgn_z * sqrt(R*R - x23*x23 - y23*y23);
            double b1z = (-5.0*q0z + 18.0*z13 - 9.0*z23 + 2.0*q3z) / 6.0;
            double b2z = ( 2.0*q0z -  9.0*z13 + 18.0*z23 - 5.0*q3z) / 6.0;
            double dz0 = -(q0x*dx0 + q0y*dy0) / q0z, n0 = sqrt(dx0*dx0 + dy0*dy0 + dz0*dz0);
            double dz1 = -(q3x*dx1 + q3y*dy1) / q3z, n1 = sqrt(dx1*dx1 + dy1*dy1 + dz1*dz1);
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
                double cx1 = (double)c1s[i1][0]*1e-6, cy1 = (double)c1s[i1][1]*1e-6, cz1 = (double)c1s[i1][2]*1e-6;
                for (int i2 = 0; i2 < nc2; i2++) {
                    double cx2 = (double)c2s[i2][0]*1e-6, cy2 = (double)c2s[i2][1]*1e-6, cz2 = (double)c2s[i2][2]*1e-6;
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
            cpts[0].pt = vb.verts[vs].pt;
            cpts[1].pt = mk_v3(q1x_i, q1y_i, q1z_i);
            cpts[2].pt = mk_v3(q2x_i, q2y_i, q2z_i);
            cpts[3].pt = vb.verts[ve].pt;
            for (int c = 0; c < 4; c++) cpts[c].w_s = U6(1.0);
            u32 eid = vb_edge_bspline(&vb, vs, ve, BREP_VKAB_CURVE_BSPLINE, 3u, cpts, 4u, kns, 2u);
            if (is_bot) eb[k] = eid; else et[k] = eid;
        }
    }
    BrepVkabStepFrame fr_mer = mk_fr(mk_v3(0,0,0), mk_v3(0,-U,0), mk_v3(U,0,0));
    u32 em_right = vb_edge_circle(&vb, vb_arr[0],  vt[0],      fr_mer, U6(R));
    u32 em_t1_np = vb_edge_circle(&vb, vt[MH],     v_np,       fr_mer, U6(R));
    u32 em_np_nx = vb_edge_circle(&vb, v_np,       v_nx,       fr_mer, U6(R));
    u32 em_nx_sp = vb_edge_circle(&vb, v_nx,       v_sp,       fr_mer, U6(R));
    u32 em_sp_b1 = vb_edge_circle(&vb, v_sp,       vb_arr[MH], fr_mer, U6(R));
    u32 el_hi = vb_edge_line(&vb, vb_arr[0],  vt[0],  (u64)U);
    u32 el_lo = vb_edge_line(&vb, vb_arr[MH], vt[MH], (u64)U);

    int l_sp[80], l_sn[80], l_cp[80], l_cn[80];
    u32 n_sp = 0u, n_sn = 0u, n_cp = 0u, n_cn = 0u;
    for (int k = MH - 1; k >= 0; k--) l_sp[n_sp++] = -(int)(et[k]+1);
    l_sp[n_sp++] = -(int)(em_right+1);
    for (int k = 0; k < MH; k++)      l_sp[n_sp++] =  (int)(eb[k]+1);
    l_sp[n_sp++] = -(int)(em_sp_b1+1); l_sp[n_sp++] = -(int)(em_nx_sp+1);
    l_sp[n_sp++] = -(int)(em_np_nx+1); l_sp[n_sp++] = -(int)(em_t1_np+1);

    for (int k = M - 1; k >= MH; k--) l_sn[n_sn++] = -(int)(et[k]+1);
    l_sn[n_sn++] = (int)(em_t1_np+1); l_sn[n_sn++] = (int)(em_np_nx+1);
    l_sn[n_sn++] = (int)(em_nx_sp+1); l_sn[n_sn++] = (int)(em_sp_b1+1);
    for (int k = MH; k < M; k++)      l_sn[n_sn++] =  (int)(eb[k]+1);
    l_sn[n_sn++] = (int)(em_right+1);

    for (int k = 0; k < MH; k++)      l_cp[n_cp++] =  (int)(et[k]+1);
    l_cp[n_cp++] = -(int)(el_lo+1);
    for (int k = MH - 1; k >= 0; k--) l_cp[n_cp++] = -(int)(eb[k]+1);
    l_cp[n_cp++] =  (int)(el_hi+1);

    for (int k = MH; k < M; k++)      l_cn[n_cn++] =  (int)(et[k]+1);
    l_cn[n_cn++] = -(int)(el_hi+1);
    for (int k = M - 1; k >= MH; k--) l_cn[n_cn++] = -(int)(eb[k]+1);
    l_cn[n_cn++] =  (int)(el_lo+1);

    /* Right-handed frames placing u=0 seam strictly opposite each half-face interior! */
    u32 s_spos = vb_surf(&vb, BREP_VKAB_SURF_SPHERE,   1ULL, 0,0,0,  0,-1,0,  1,0,0, 0,0,1, 10, 0);
    u32 s_sneg = vb_surf(&vb, BREP_VKAB_SURF_SPHERE,   1ULL, 0,0,0,  0, 1,0, -1,0,0, 0,0,1, 10, 0);
    u32 s_cpos = vb_surf(&vb, BREP_VKAB_SURF_CYLINDER, 1ULL, 4,0,0,  0,-1,0,  1,0,0, 0,0,1,  2, 0);
    u32 s_cneg = vb_surf(&vb, BREP_VKAB_SURF_CYLINDER, 1ULL, 4,0,0,  0, 1,0, -1,0,0, 0,0,1,  2, 0);

    u32 f_spos = vb_add_face(&vb, s_spos, 1u, 0ULL, 0ULL, l_sp, n_sp);
    u32 f_sneg = vb_add_face(&vb, s_sneg, 1u, 0ULL, 0ULL, l_sn, n_sn);
    u32 f_cpos = vb_add_face(&vb, s_cpos, 0u, 0ULL, 0ULL, l_cp, n_cp);
    u32 f_cneg = vb_add_face(&vb, s_cneg, 0u, 0ULL, 0ULL, l_cn, n_cn);

    BrepVkabStepPt2 pts2[4];
    for (int is_bot = 0; is_bot < 2; is_bot++) {
        double sgn_z = is_bot ? -1.0 : 1.0;
        for (int k = 0; k < M; k++) {
            bool is_pos = (k < MH);
            double t0 = th_v[k], t1 = (k + 1 < M) ? th_v[k + 1] : (2.0 * PI_C);
            double alpha = (t1 - t0) / 3.0;
            double x_0 = x0 + r * cos(t0), y_0 = r * sin(t0);
            double z_0 = sgn_z * sqrt(R*R - x_0*x_0 - y_0*y_0);
            double dx0 = -r * sin(t0), dy0 = r * cos(t0);
            double dz0 = -(x_0*dx0 + y_0*dy0) / z_0;
            double x_1 = x0 + r * cos(t1), y_1 = r * sin(t1);
            double z_1 = sgn_z * sqrt(R*R - x_1*x_1 - y_1*y_1);
            double dx1 = -r * sin(t1), dy1 = r * cos(t1);
            double dz1 = -(x_1*dx1 + y_1*dy1) / z_1;
            double u_off = is_pos ? (0.5 * PI_C) : (-0.5 * PI_C);
            u32 eid = is_bot ? eb[k] : et[k];
            pts2[0].u_s = S6(t0 + u_off);         pts2[0].v_s = S6(z_0);
            pts2[1].u_s = S6(t0 + u_off + alpha); pts2[1].v_s = S6(z_0 + alpha * dz0);
            pts2[2].u_s = S6(t1 + u_off - alpha); pts2[2].v_s = S6(z_1 - alpha * dz1);
            pts2[3].u_s = S6(t1 + u_off);         pts2[3].v_s = S6(z_1);
            vb_edge_add_pcurve(&vb, eid, is_pos ? f_cpos : f_cneg, 3u, pts2, 4u, kns, 2u);

            double phi0 = atan2(y_0, x_0) + u_off, phi1 = atan2(y_1, x_1) + u_off;
            if (!is_pos) { if (phi0 < 0.0) phi0 += 2.0 * PI_C; if (phi1 < 0.0) phi1 += 2.0 * PI_C; }
            double lat0 = asin(z_0 / R), lat1 = asin(z_1 / R);
            double dphi0 = (x_0*dy0 - y_0*dx0) / (x_0*x_0 + y_0*y_0);
            double dlat0 = dz0 / sqrt(R*R - z_0*z_0);
            double dphi1 = (x_1*dy1 - y_1*dx1) / (x_1*x_1 + y_1*y_1);
            double dlat1 = dz1 / sqrt(R*R - z_1*z_1);
            pts2[0].u_s = S6(phi0);                 pts2[0].v_s = S6(lat0);
            pts2[1].u_s = S6(phi0 + alpha * dphi0); pts2[1].v_s = S6(lat0 + alpha * dlat0);
            pts2[2].u_s = S6(phi1 - alpha * dphi1); pts2[2].v_s = S6(lat1 - alpha * dlat1);
            pts2[3].u_s = S6(phi1);                 pts2[3].v_s = S6(lat1);
            vb_edge_add_pcurve(&vb, eid, is_pos ? f_spos : f_sneg, 3u, pts2, 4u, kns, 2u);
        }
    }
    vb_prepare(&vb);

    /* Live Stage V4a DIFF pipeline (`run_analytic_bool`) -> `TopoName` DIFF flip -> `StepExportV3` */
    BrepVkabCsgNode nd_a = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL };
    BrepVkabCsgNode nd_b = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 1ULL, -15LL, 15LL, 0ULL, 0ULL };
    BrepVkabSolidDesc sol_a = { &vb.surfs[0], 1ULL, &nd_a, 1ULL };
    BrepVkabSolidDesc sol_b = { &vb.surfs[2], 1ULL, &nd_b, 1ULL };
    BrepVkabCellWitness wits[3] = {
        { 0ULL, 1ULL, 0ULL, { 100, 0, 0, 0ULL }, 0ULL },
        { 1ULL, 0ULL, 0ULL, {  -5, 0, 0, 0ULL }, 0ULL }, /* in A \ B */
        { 2ULL, 0ULL, 0ULL, {   4, 0, 0, 0ULL }, 0ULL }  /* in A ∩ B */
    };
    BrepVkabPatchIn pats[3] = {
        { 0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL },
        { 1ULL, 2ULL, 2ULL, 1ULL, 1ULL, 1ULL, 0LL, 0ULL },
        { 2ULL, 0ULL, 0ULL, 2ULL, 0ULL, 2ULL, 0LL, 0ULL }
    };
    i64 scr[16];
    BrepQcsgCell out_c[3]; BrepQcsgFacePatch out_p[3]; BrepQcsgOutFace out_b[3];
    BrepVkabFastIn fin = { &sol_a, &sol_b, wits, 3ULL, pats, 3ULL, scr, 16ULL, BREP_VKAB_OP_DIFF, 4ULL };
    BrepVkabFastOut fout = { out_c, 3ULL, out_p, 3ULL, out_b, 3ULL, 0ULL, 0ULL };
    BrepVkabSsiBranchIn br_in[2] = {
        { 0ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL }, { 1ULL, 1ULL, BREP_VKAB_BR_ACTIVE, 4ULL }
    };
    BrepVkabTopoName lin_src[4] = {
        { 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0ULL },
        { 0ULL, 0ULL, 1ULL, 0ULL, 1ULL, 0ULL },
        { 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL }, /* DIFF flips src_solid==1 -> orient_bit=1! */
        { 1ULL, 0ULL, 0ULL, 1ULL, 1ULL, 0ULL }
    };
    u64 lin_void[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
    BrepVkabLineageIn lin_in = { lin_src, lin_void, 4ULL, 0ULL };
    BrepVkabTopoName topo_out[4];
    BrepStepV3Desc step_desc;
    u64 esc_mask = 99ULL, topo_cnt = 99ULL;

    BrepVkabPipelineCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.op = BREP_VKAB_OP_DIFF;
    ctx.step_flags = BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6;
    ctx.ssi_branches = br_in; ctx.n_ssi_branches = 2ULL;
    ctx.fast_in = &fin;       ctx.fast_out = &fout;
    ctx.lineage_in = &lin_in; ctx.topo_out = topo_out; ctx.topo_cap = 4ULL;
    ctx.shell_hdr = &vb.hdr;  ctx.shell_bufs = &vb.src_bufs;
    ctx.step_bufs = &vb.dst_bufs; ctx.step_desc = &step_desc;
    ctx.out_esc_mask = &esc_mask; ctx.out_topo_cnt = &topo_cnt;

    u64 rc = leanqbe_brep_vkab_run_analytic_bool(&ctx);
    check(rc == BREP_VKAB_OK && esc_mask == 0ULL && out_c[1].kept == 1ULL && out_c[2].kept == 0ULL &&
          topo_cnt == 4ULL && topo_out[0].orient_bit == 0ULL && topo_out[2].orient_bit == 1ULL &&
          topo_out[3].orient_bit == 1ULL,
          "Viviani Sphere-Cyl DIFF via run_analytic_bool (120 cubic B-splines + 240 PCURVEs + TopoName DIFF flip)");

    double v_rem = 0.0;
    const int NR = 200, NT = 400;
    double dr = r / (double)NR, dth = (2.0 * PI_C) / (double)NT;
    for (int ir = 0; ir < NR; ir++) {
        double rho = ((double)ir + 0.5) * dr;
        for (int it = 0; it < NT; it++) {
            double th = ((double)it + 0.5) * dth;
            double x = x0 + rho * cos(th), y = rho * sin(th);
            v_rem += 2.0 * sqrt(R*R - x*x - y*y) * rho * dr * dth;
        }
    }
    double vol = (4.0 / 3.0) * PI_C * R * R * R - v_rem;
    export_verify_and_save(&step_desc, "v4a_viviani_diff", "v4a_viviani_diff.step",
                           vol, 1e-4, 1, 1, 4, 1e-6, "B_SPLINE_CURVE_WITH_KNOTS");
}

/* ============================================================================
 * 5. Benchmark 3: Torus-Sphere Exact Pythagorean Boolean: Sphere(20) - Torus(21,13)
 * ============================================================================ */

static void bench3_torus_sphere_boolean(void) {
    printf("\n=== [3/8] Torus-Sphere Exact Pythagorean Boolean: Sphere(20) - Torus(21,13) ===\n");
    /* Exact integer circles: rho=16, z=+/-12 (16^2+12^2=20^2 AND (16-21)^2+12^2=13^2!) */
    static VkabBuilder vb;
    vb_init(&vb, 1000000ULL);
    vb_begin_solid(&vb);
    vb_begin_shell(&vb, 0u);

    u32 s_sph = vb_surf(&vb, BREP_VKAB_SURF_SPHERE, 1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 20, 0);
    u32 s_tor = vb_surf(&vb, BREP_VKAB_SURF_TORUS,  1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 21, 13);

    /* Verify exact 128-bit deg-4 torus gradient + zero-sqrt sign + exact ray-casting parity! */
    check(leanqbe_brep_vkab_eval_surf_sign(&vb.surfs[s_sph], 16, 0, 12, 0ULL) == 0LL &&
          leanqbe_brep_vkab_eval_surf_sign(&vb.surfs[s_tor], 16, 0, 12, 0ULL) == 0LL &&
          leanqbe_brep_vkab_eval_surf_sign(&vb.surfs[s_tor],  0, 0,  0, 0ULL) == 1LL &&
          leanqbe_brep_vkab_eval_surf_sign(&vb.surfs[s_tor], 21, 0,  0, 0ULL) == -1LL,
          "Exact zero-sqrt sign on Sphere(20) & Torus(21,13) at exact intersection (16,0,12)");

    BrepVkabGradOut grad_tor;
    u64 grc = leanqbe_brep_vkab_eval_surf_grad(&vb.surfs[s_tor], 16, 0, 12, &grad_tor);
    check(grc == BREP_VKAB_OK && grad_tor.sign == 0LL && (grad_tor.flags & 1ULL) == 1ULL,
          "Exact 128-bit deg-4 Torus(21,13) outward gradient at (16,0,12) nonzero");

    /* Exact rational ray-casting parity check from (0,0,0) along +Z -> hits Sphere(20) at (0,0,20) */
    BrepVkabRayQuery ray = { 0, 0, 0, 0, 0, 1, 0ULL, 0ULL };
    BrepVkabRayHit hit = { 0ULL, 0ULL, 20LL, 1ULL, 0, 0, 20, 1ULL };
    BrepVkabRayOut ray_out;
    u64 rrc = leanqbe_brep_vkab_ray_classify_point(vb.surfs, 2ULL, &hit, 1ULL, &ray, &ray_out);
    check(rrc == BREP_VKAB_OK && ray_out.cls == BREP_VKAB_CLASS_INSIDE && ray_out.trim_hits == 1ULL,
          "Exact 128-bit ray_classify_point on Sphere(20) from origin -> INSIDE (1 transverse hit)");

    i64 U = S6(1.0), R_s = S6(20.0), R_m = S6(21.0), r_m = S6(13.0);
    i64 rho = S6(16.0), zc = S6(12.0);
    u32 vpz = vb_vert(&vb, 0, 0,  R_s), vnz = vb_vert(&vb, 0, 0, -R_s);
    u32 vt[4] = {
        vb_vert(&vb,  rho, 0,  zc), vb_vert(&vb, 0,  rho,  zc),
        vb_vert(&vb, -rho, 0,  zc), vb_vert(&vb, 0, -rho,  zc)
    };
    u32 vbt[4] = {
        vb_vert(&vb,  rho, 0, -zc), vb_vert(&vb, 0,  rho, -zc),
        vb_vert(&vb, -rho, 0, -zc), vb_vert(&vb, 0, -rho, -zc)
    };
    BrepVkabStepFrame f_ct = mk_fr(mk_v3(0, 0,  zc), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    BrepVkabStepFrame f_cb = mk_fr(mk_v3(0, 0, -zc), mk_v3(0, 0, U), mk_v3(U, 0, 0));
    BrepVkabStepFrame fm_sph[4] = {
        mk_fr(mk_v3(0,0,0), mk_v3(0,-U,0), mk_v3( U,0,0)),
        mk_fr(mk_v3(0,0,0), mk_v3(U, 0,0), mk_v3( 0,U,0)),
        mk_fr(mk_v3(0,0,0), mk_v3(0, U,0), mk_v3(-U,0,0)),
        mk_fr(mk_v3(0,0,0), mk_v3(-U,0,0), mk_v3( 0,-U,0))
    };
    /* Minor torus circle frames at u = 0, pi/2, pi, 3pi/2: center at R_m*(cos u, sin u, 0),
     * ax = (-sin u, cos u, 0)? Wait: at u=0, (21,0,0), ref=(1,0,0), y=(0,0,1) -> ax=(0,-1,0)!
     * So arc from z=+12 to z=-12 along inner throat goes CCW around ax (v: pi-a -> pi -> pi+a)! */
    BrepVkabStepFrame fm_tor[4] = {
        mk_fr(mk_v3( R_m, 0, 0), mk_v3(0,-U,0), mk_v3( U,0,0)),
        mk_fr(mk_v3( 0, R_m, 0), mk_v3(U, 0,0), mk_v3( 0,U,0)),
        mk_fr(mk_v3(-R_m, 0, 0), mk_v3(0, U,0), mk_v3(-U,0,0)),
        mk_fr(mk_v3( 0,-R_m, 0), mk_v3(-U,0,0), mk_v3( 0,-U,0))
    };
    u32 ct[4], cb[4], mu_t[4], ml_b[4], tm[4];
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        ct[i]   = vb_edge_circle(&vb, vt[i],  vt[j],  f_ct,      (u64)rho);
        cb[i]   = vb_edge_circle(&vb, vbt[i], vbt[j], f_cb,      (u64)rho);
        mu_t[i] = vb_edge_circle(&vb, vt[i],  vpz,    fm_sph[i], (u64)R_s);
        ml_b[i] = vb_edge_circle(&vb, vnz,    vbt[i], fm_sph[i], (u64)R_s);
        /* Inner throat minor arc from vt[i] (v=pi-a) DOWN through inner equator (v=pi) to vbt[i] (v=pi+a) */
        tm[i]   = vb_edge_circle(&vb, vt[i],  vbt[i], fm_tor[i], (u64)r_m);
    }
    /* 4 top spherical cap faces (orient=1): +ct[i] -> +mu_t[j] -> -mu_t[i] */
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lt[3] = { (int)(ct[i]+1), (int)(mu_t[j]+1), -(int)(mu_t[i]+1) };
        vb_add_face(&vb, s_sph, 1u, 0ULL, 0ULL, lt, 3u);
    }
    /* 4 bottom spherical cap faces (orient=1): -cb[i] -> -ml_b[i] -> +ml_b[j] */
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lb[3] = { -(int)(cb[i]+1), -(int)(ml_b[i]+1), (int)(ml_b[j]+1) };
        vb_add_face(&vb, s_sph, 1u, 0ULL, 0ULL, lb, 3u);
    }
    /* 4 inner toroidal throat faces (orient=0, same_sense=.F.): +cb[i] -> -tm[j] -> -ct[i] -> +tm[i] */
    for (int i = 0; i < 4; i++) {
        int j = (i + 1) & 3;
        int lw[4] = { (int)(cb[i]+1), -(int)(tm[j]+1), -(int)(ct[i]+1), (int)(tm[i]+1) };
        vb_add_face(&vb, s_tor, 0u, 0ULL, 0ULL, lw, 4u);
    }
    vb_prepare(&vb);

    /* Run verified Fast-Path + pack_step_v3_desc through `run_analytic_bool`! */
    BrepVkabCsgNode nd_a = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL };
    BrepVkabCsgNode nd_b = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL };
    BrepVkabSolidDesc sol_a = { &vb.surfs[s_sph], 1ULL, &nd_a, 1ULL };
    BrepVkabSolidDesc sol_b = { &vb.surfs[s_tor], 1ULL, &nd_b, 1ULL };
    BrepVkabCellWitness wits[4] = {
        { 0ULL, 1ULL, 0ULL, { 100, 0,  0, 0ULL }, 0ULL },
        { 1ULL, 0ULL, 0ULL, {   0, 0,  0, 0ULL }, 0ULL }, /* Sphere \ Torus (kept!) */
        { 2ULL, 0ULL, 0ULL, {  15, 0,  0, 0ULL }, 0ULL }, /* Sphere ∩ Torus (removed!) */
        { 3ULL, 0ULL, 0ULL, {  25, 0,  0, 0ULL }, 0ULL }  /* Torus \ Sphere */
    };
    BrepVkabPatchIn pats[4] = {
        { 0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL },
        { 1ULL, 1ULL, 2ULL, 1ULL, 1ULL, 1ULL, 0LL, 0ULL },
        { 2ULL, 0ULL, 0ULL, 2ULL, 0ULL, 2ULL, 0LL, 0ULL },
        { 3ULL, 1ULL, 0ULL, 3ULL, 1ULL, 3ULL, 0LL, 0ULL }
    };
    i64 scr[16];
    BrepQcsgCell oc[4]; BrepQcsgFacePatch op[4]; BrepQcsgOutFace ob[4];
    BrepVkabFastIn fin = { &sol_a, &sol_b, wits, 4ULL, pats, 4ULL, scr, 16ULL, BREP_VKAB_OP_DIFF, 2ULL };
    BrepVkabFastOut fout = { oc, 4ULL, op, 4ULL, ob, 4ULL, 0ULL, 0ULL };
    BrepStepV3Desc step_desc;
    u64 esc_mask = 99ULL, topo_cnt = 99ULL;
    BrepVkabPipelineCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.op = BREP_VKAB_OP_DIFF;
    ctx.step_flags = BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6;
    ctx.fast_in = &fin;       ctx.fast_out = &fout;
    ctx.shell_hdr = &vb.hdr;  ctx.shell_bufs = &vb.src_bufs;
    ctx.step_bufs = &vb.dst_bufs; ctx.step_desc = &step_desc;
    ctx.out_esc_mask = &esc_mask; ctx.out_topo_cnt = &topo_cnt;

    u64 rc = leanqbe_brep_vkab_run_analytic_bool(&ctx);
    check(rc == BREP_VKAB_OK && oc[1].kept == 1ULL && oc[2].kept == 0ULL && oc[3].kept == 0ULL &&
          fout.n_bnd_faces == 2ULL && topo_cnt == 0ULL,
          "Sphere(20) - Torus(21,13) DIFF via run_analytic_bool -> pack_step_v3_desc");

    double v_inter = 2.0 * PI_C * (3549.0 * asin(12.0 / 13.0) - 1260.0);
    double v_diff  = (4.0 / 3.0) * PI_C * 8000.0 - v_inter;
    export_verify_and_save(&step_desc, "v4a_torus_sphere_diff", "v4a_torus_sphere_diff.step",
                           v_diff, 1e-6, 1, 1, 12, 1e-6, "TOROIDAL_SURFACE");
}

/* ============================================================================
 * 6. Benchmark 4: Cone-Cylinder Coaxial Intersection & Oblique Plane ELLIPSE
 * ============================================================================ */

static void bench4_cone_cyl_and_ellipse(void) {
    printf("\n=== [4/8] Cone-Cylinder Intersection & Oblique (7,24,25) Plane-Cylinder ELLIPSE ===\n");
    /* 4a. Coaxial Cone(apex=(0,0,10), 45 deg, z in [0,9]) ∩ Cyl(R=6, z in [0,9]):
     * Cylinder z in [0,4] (R=6) + Cone frustum z in [4,9] (r=6 -> r=1) -> 6 faces! */
    static VkabBuilder vb;
    vb_init(&vb, 1000000ULL);
    vb_begin_solid(&vb);
    vb_begin_shell(&vb, 0u);
    i64 U = S6(1.0), R6 = S6(6.0), R1 = S6(1.0), Z4 = S6(4.0), Z9 = S6(9.0);
    u64 ANG45 = U6(PI_C / 4.0);

    u32 s_bot  = vb_surf(&vb, BREP_VKAB_SURF_PLANE,    1ULL, 0,0, 0, 1,0,0, 0,-1,0, 0,0,-1, 0, 0);
    u32 s_top  = vb_surf(&vb, BREP_VKAB_SURF_PLANE,    1ULL, 0,0, 9, 1,0,0, 0, 1,0, 0,0, 1, 0, 0);
    u32 s_cyl  = vb_surf(&vb, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0, 0, 1,0,0, 0, 1,0, 0,0, 1, 6, 0);
    /* Cone expanding along -Z from orig=(0,0,9) with r_orig=1.0, alpha=pi/4 -> r(4)=6.0! */
    u32 s_cone = vb_surf(&vb, BREP_VKAB_SURF_CONE,     1ULL, 0,0, 9, 1,0,0, 0,-1,0, 0,0,-1, 1, 1);

    u32 vb0 = vb_vert(&vb,  R6, 0,  0), vb1 = vb_vert(&vb, -R6, 0,  0);
    u32 vm0 = vb_vert(&vb,  R6, 0, Z4), vm1 = vb_vert(&vb, -R6, 0, Z4);
    u32 vt0 = vb_vert(&vb,  R1, 0, Z9), vt1 = vb_vert(&vb, -R1, 0, Z9);

    BrepVkabStepFrame fb = mk_fr(mk_v3(0,0, 0), mk_v3(0,0,U), mk_v3(U,0,0));
    BrepVkabStepFrame fm = mk_fr(mk_v3(0,0,Z4), mk_v3(0,0,U), mk_v3(U,0,0));
    BrepVkabStepFrame ft = mk_fr(mk_v3(0,0,Z9), mk_v3(0,0,U), mk_v3(U,0,0));

    u32 eb0 = vb_edge_circle(&vb, vb0, vb1, fb, (u64)R6);
    u32 eb1 = vb_edge_circle(&vb, vb1, vb0, fb, (u64)R6);
    u32 em0 = vb_edge_circle(&vb, vm0, vm1, fm, (u64)R6);
    u32 em1 = vb_edge_circle(&vb, vm1, vm0, fm, (u64)R6);
    u32 et0 = vb_edge_circle(&vb, vt0, vt1, ft, (u64)R1);
    u32 et1 = vb_edge_circle(&vb, vt1, vt0, ft, (u64)R1);
    u32 ec0 = vb_edge_line(&vb, vb0, vm0, (u64)U);
    u32 ec1 = vb_edge_line(&vb, vb1, vm1, (u64)U);
    u32 ek0 = vb_edge_line(&vb, vm0, vt0, (u64)U);
    u32 ek1 = vb_edge_line(&vb, vm1, vt1, (u64)U);

    int l_bot[2] = { -(int)(eb1+1), -(int)(eb0+1) };
    int l_top[2] = {  (int)(et0+1),  (int)(et1+1) };
    int l_cy0[4] = {  (int)(eb0+1),  (int)(ec1+1), -(int)(em0+1), -(int)(ec0+1) };
    int l_cy1[4] = {  (int)(eb1+1),  (int)(ec0+1), -(int)(em1+1), -(int)(ec1+1) };
    int l_co0[4] = {  (int)(em0+1),  (int)(ek1+1), -(int)(et0+1), -(int)(ek0+1) };
    int l_co1[4] = {  (int)(em1+1),  (int)(ek0+1), -(int)(et1+1), -(int)(ek1+1) };

    vb_add_face(&vb, s_bot,  1u, 0ULL,   0ULL,  l_bot, 2u);
    vb_add_face(&vb, s_top,  1u, 0ULL,   0ULL,  l_top, 2u);
    vb_add_face(&vb, s_cyl,  1u, 0ULL,   0ULL,  l_cy0, 4u);
    vb_add_face(&vb, s_cyl,  1u, 0ULL,   0ULL,  l_cy1, 4u);
    vb_add_face(&vb, s_cone, 1u, (u64)R1, ANG45, l_co0, 4u);
    vb_add_face(&vb, s_cone, 1u, (u64)R1, ANG45, l_co1, 4u);
    vb_prepare(&vb);

    BrepStepV3Desc d_cc;
    u64 rc_cc = leanqbe_brep_vkab_pack_step_v3_desc(
        &vb.hdr, &vb.src_bufs, &vb.dst_bufs,
        BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6, &d_cc);
    check(rc_cc == BREP_VKAB_OK, "Cone-Cylinder intersection packed via vkab_pack_step_v3_desc");
    double vol_cc = PI_C * 36.0 * 4.0 + (PI_C * 5.0 / 3.0) * (36.0 + 6.0 + 1.0);
    export_verify_and_save(&d_cc, "v4a_cone_cyl_inter", "v4a_cone_cyl_inter.step",
                           vol_cc, 1e-5, 1, 1, 6, 1e-5, "CONICAL_SURFACE");

    /* 4b. Oblique (7,24,25) Plane ∩ Cylinder (R=4.8, ELLIPSE a=5.0, b=4.8) */
    vb_init(&vb, 1000000ULL);
    vb_begin_solid(&vb);
    vb_begin_shell(&vb, 0u);
    const double cs12[12] = { 1.0, 0.8, 0.6, 0.0, -0.6, -0.8, -1.0, -0.8, -0.6, 0.0,  0.6,  0.8 };
    const double sn12[12] = { 0.0, 0.6, 0.8, 1.0,  0.8,  0.6,  0.0, -0.6, -0.8,-1.0, -0.8, -0.6 };
    const double Re = 4.8, Ae = 1.4, Z0 = 10.0;
    /* Exact Pythagorean (7,24,25) frame with frame_scale=25:
     * U=(24,0,7), V=(0,25,0), W=(-7,0,24) -> U.U=V.V=W.W=625=25^2, det=15625=25^3 EXACT! */
    u32 se_bot = vb_surf(&vb, BREP_VKAB_SURF_PLANE,    1ULL,  0,0, 0,  1,0,0, 0,-1,0,  0,0,-1, 0, 0);
    u32 se_top = vb_surf(&vb, BREP_VKAB_SURF_PLANE,   25ULL,  0,0,10, 24,0,7, 0,25,0, -7,0,24, 0, 0);
    /* Scale cylinder R=4.8 using coord_scale=100000 -> r1=48 -> 48*100000 = 4.800000! */
    vb.coord_scale = 100000ULL;
    se_top = vb_surf(&vb, BREP_VKAB_SURF_PLANE,   25ULL, 0,0,100, 24,0,7, 0,25,0, -7,0,24,  0, 0);
    u32 se_cyl = vb_surf(&vb, BREP_VKAB_SURF_CYLINDER, 1ULL, 0,0,  0,  1,0,0, 0, 1,0,  0,0, 1, 48, 0);
    u32 v_b[12], v_t[12], e_b[12], e_t[12], e_v[12];
    for (int i = 0; i < 12; i++) {
        v_b[i] = vb_vert(&vb, S6(Re * cs12[i]), S6(Re * sn12[i]), 0);
        v_t[i] = vb_vert(&vb, S6(Re * cs12[i]), S6(Re * sn12[i]), S6(Z0 + Ae * cs12[i]));
    }
    BrepVkabStepFrame fr_cy = mk_fr(mk_v3(0,0,0), mk_v3(0,0,U), mk_v3(U,0,0));
    BrepVkabStepFrame fr_el = mk_fr(mk_v3(0,0,S6(Z0)), mk_v3(-7,0,24), mk_v3(24,0,7));
    for (int i = 0; i < 12; i++) {
        int j = (i + 1) % 12;
        e_b[i] = vb_edge_circle(&vb, v_b[i], v_b[j], fr_cy, U6(Re));
        e_t[i] = vb_edge_ellipse(&vb, v_t[i], v_t[j], fr_el, U6(5.0), U6(4.8));
        e_v[i] = vb_edge_line(&vb, v_b[i], v_t[i], (u64)U);
    }
    int lb12[12], lt12[12];
    for (int i = 0; i < 12; i++) { lb12[i] = -(int)(e_b[11-i]+1); lt12[i] = (int)(e_t[i]+1); }
    vb_add_face(&vb, se_bot, 1u, 0ULL, 0ULL, lb12, 12u);
    vb_add_face(&vb, se_top, 1u, 0ULL, 0ULL, lt12, 12u);
    for (int i = 0; i < 12; i++) {
        int j = (i + 1) % 12;
        int lw[4] = { (int)(e_b[i]+1), (int)(e_v[j]+1), -(int)(e_t[i]+1), -(int)(e_v[i]+1) };
        vb_add_face(&vb, se_cyl, 1u, 0ULL, 0ULL, lw, 4u);
    }
    vb_prepare(&vb);
    BrepStepV3Desc d_el;
    u64 rc_el = leanqbe_brep_vkab_pack_step_v3_desc(
        &vb.hdr, &vb.src_bufs, &vb.dst_bufs,
        BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, &d_el);
    check(rc_el == BREP_VKAB_OK, "Oblique (7,24,25) Plane-Cylinder ELLIPSE packed via vkab_pack_step_v3_desc");
    export_verify_and_save(&d_el, "v4a_oblique_ellipse", "v4a_oblique_ellipse.step",
                           PI_C * Re * Re * Z0, 1e-6, 1, 1, 14, 1e-6, "ELLIPSE");
}

/* ============================================================================
 * 7. Benchmark 5: External & Internal Tangent Spheres (Requicha Regularization)
 * ============================================================================ */

static void bench5_tangent_spheres_regularize(void) {
    printf("\n=== [5/8] External & Internal Tangent Spheres (Total CAD Escalation & Regularization) ===\n");
    BrepVkabSurf sa = mk_surf(0u, BREP_VKAB_SURF_SPHERE, 1ULL, -5,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0);
    BrepVkabSurf sb = mk_surf(1u, BREP_VKAB_SURF_SPHERE, 1ULL,  5,0,0, 1,0,0, 0,1,0, 0,0,1, 5, 0);
    BrepVkabCsgNode nd = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0LL, 0LL, 0ULL, 0ULL };
    BrepVkabSolidDesc sol_a = { &sa, 1ULL, &nd, 1ULL };
    BrepVkabSolidDesc sol_b = { &sb, 1ULL, &nd, 1ULL };

    /* Higher-order tangent contact (jet_ord = 2) triggers CAD Escalation mask = 1! */
    BrepVkabSsiBranchIn br_tan = { 0ULL, 2ULL, BREP_VKAB_BR_ACTIVE | BREP_VKAB_BR_TANGENT, 2ULL };
    u64 esc_mask = 0ULL;
    u64 rc_esc = leanqbe_brep_vkab_detect_escalation(&br_tan, 1ULL, NULL, 0ULL, &esc_mask);
    check(rc_esc == BREP_VKAB_OK && (esc_mask & BREP_VKAB_ESC_HIGHER_JET) != 0ULL,
          "External tangent spheres (jet_ord=2) trigger CAD Escalation mask");

    /* 3D Collins CAD stacks (odd stack_len per base cell: even=sector, odd=section):
     *   base 0 (dim2=2, over A): 0=bot_unb, 1=bot_sec, 2=open3D_A(-5,0,0), 3=top_sec, 4=top_unb
     *   base 1 (dim2=2, over B): 5=bot_unb, 6=bot_sec, 7=open3D_B(+5,0,0), 8=top_sec, 9=top_unb
     *   base 2 (dim2=0, tangent): 10=0-dim tangent contact point (0,0,0) adj to cells 2 & 7 */
    BrepAtotalBaseCell2D base[3] = {
        { 0u, 2u,  0u, 5u, 0u, 1u, 0ULL },
        { 1u, 2u,  5u, 5u, 0u, 1u, 0ULL },
        { 2u, 0u, 10u, 1u, 1u, 1u, 0ULL }
    };
    BrepVkabCellWitness wits[11] = {
        {  0ULL, 1ULL, 0ULL, { -5, 0, -50, 0ULL }, 0ULL },
        {  1ULL, 0ULL, 0ULL, { -5, 0,  -5, 0ULL }, 0ULL },
        {  2ULL, 0ULL, 0ULL, { -5, 0,   0, 0ULL }, 0ULL }, /* open 3D interior of A */
        {  3ULL, 0ULL, 0ULL, { -5, 0,   5, 0ULL }, 0ULL },
        {  4ULL, 1ULL, 0ULL, { -5, 0,  50, 0ULL }, 0ULL },
        {  5ULL, 1ULL, 0ULL, {  5, 0, -50, 0ULL }, 0ULL },
        {  6ULL, 0ULL, 0ULL, {  5, 0,  -5, 0ULL }, 0ULL },
        {  7ULL, 0ULL, 0ULL, {  5, 0,   0, 0ULL }, 0ULL }, /* open 3D interior of B */
        {  8ULL, 0ULL, 0ULL, {  5, 0,   5, 0ULL }, 0ULL },
        {  9ULL, 1ULL, 0ULL, {  5, 0,  50, 0ULL }, 0ULL },
        { 10ULL, 1ULL, 0ULL, {  0, 0,   0, 0ULL }, 0ULL }  /* 0-dim tangent point */
    };
    BrepAtotalCadAdj adjs[6] = {
        {  1u, 2u, 0u, 1u, 0ULL, 0ULL }, {  3u, 2u, 0u, 1u, 0ULL, 0ULL },
        {  6u, 7u, 0u, 1u, 0ULL, 0ULL }, {  8u, 7u, 0u, 1u, 0ULL, 0ULL },
        { 10u, 2u, 0u, 1u, 0ULL, 0ULL }, { 10u, 7u, 0u, 1u, 0ULL, 0ULL }
    };
    BrepAtotalSheet sheets[2] = {
        { 0u, 0u, 0u, 0u, 2u, 1u, 1u, 0u },
        { 1u, 1u, 1u, 5u, 7u, 2u, 1u, 0u }
    };
    i64 scr[16];
    BrepAtotalCadCell3 c3[11];
    BrepAtotalBndFace bf[2];
    BrepVkabCadIn cin = { &sol_a, &sol_b, base, 3ULL, wits, 11ULL, adjs, 6ULL,
                          sheets, 2ULL, scr, 16ULL, BREP_VKAB_OP_INTER, 0ULL };
    BrepVkabCadOut cout = { c3, 11ULL, bf, 2ULL, 0ULL, 0ULL };

    u64 rc_int = leanqbe_brep_vkab_cad_escalate_regularize(&cin, &cout);
    check(rc_int == BREP_VKAB_OK && c3[2].keep_3d == 0u && c3[7].keep_3d == 0u &&
          c3[10].in_closure == 0u && cout.n_killed_low == 5ULL && cout.n_bnd_faces == 0ULL,
          "External tangent spheres INTER: Requicha kills 0-dim tangent point (n_killed_low=5, bnd=0)");

    /* UNION keeps both spheres (cells 2 & 7) and closes tangent point cell 10 into closure */
    cin.op = BREP_VKAB_OP_UNION;
    u64 rc_uni = leanqbe_brep_vkab_cad_escalate_regularize(&cin, &cout);
    check(rc_uni == BREP_VKAB_OK && c3[2].keep_3d == 1u && c3[7].keep_3d == 1u &&
          c3[10].in_closure == 1u && cout.n_killed_low == 0ULL && cout.n_bnd_faces == 2ULL,
          "External tangent spheres UNION: keeps both 3-cells, n_bnd_faces=2");

    /* Internal tangent spheres: S_A((0,0,0), R=10) - S_B((5,0,0), R=5), touching at (10,0,0) */
    BrepVkabSurf si_a = mk_surf(0u, BREP_VKAB_SURF_SPHERE, 1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 10, 0);
    BrepVkabSolidDesc sol_ia = { &si_a, 1ULL, &nd, 1ULL };
    BrepVkabCellWitness iwits[11] = {
        {  0ULL, 1ULL, 0ULL, { -5, 0, -50, 0ULL }, 0ULL },
        {  1ULL, 0ULL, 0ULL, { -5, 0,  -8, 0ULL }, 0ULL },
        {  2ULL, 0ULL, 0ULL, { -5, 0,   0, 0ULL }, 0ULL }, /* open 3D in A \ B */
        {  3ULL, 0ULL, 0ULL, { -5, 0,   8, 0ULL }, 0ULL },
        {  4ULL, 1ULL, 0ULL, { -5, 0,  50, 0ULL }, 0ULL },
        {  5ULL, 1ULL, 0ULL, {  5, 0, -50, 0ULL }, 0ULL },
        {  6ULL, 0ULL, 0ULL, {  5, 0,  -5, 0ULL }, 0ULL },
        {  7ULL, 0ULL, 0ULL, {  5, 0,   0, 0ULL }, 0ULL }, /* open 3D in A ∩ B */
        {  8ULL, 0ULL, 0ULL, {  5, 0,   5, 0ULL }, 0ULL },
        {  9ULL, 1ULL, 0ULL, {  5, 0,  50, 0ULL }, 0ULL },
        { 10ULL, 1ULL, 0ULL, { 10, 0,   0, 0ULL }, 0ULL }  /* internal tangent pole */
    };
    cin.solid_a = &sol_ia; cin.witnesses = iwits; cin.op = BREP_VKAB_OP_DIFF;
    u64 rc_idiff = leanqbe_brep_vkab_cad_escalate_regularize(&cin, &cout);
    check(rc_idiff == BREP_VKAB_OK && c3[2].keep_3d == 1u && c3[7].keep_3d == 0u &&
          c3[10].in_closure == 1u && cout.n_killed_low == 2ULL && cout.n_bnd_faces == 1ULL,
          "Internal tangent spheres DIFF: regularizes cleanly (1 kept cell, 0 dangling artifacts)");
}

/* ============================================================================
 * 8. Benchmark 6: Nested Sphere-in-Box & Sphere-in-Sphere Hollow Cavities (WR5)
 * ============================================================================ */

static void bench6_hollow_cavities_wr5(void) {
    printf("\n=== [6/8] Nested Sphere-in-Box & Sphere-in-Sphere Cavities (BREP_WITH_VOIDS + WR5) ===\n");
    /* 6a. Box([-10,10]^3) - Sphere(R=5) via full run_analytic_bool + TopoName WR5 flip! */
    static VkabBuilder vb;
    vb_init(&vb, 1000000ULL);
    vb_begin_solid(&vb);
    vb_append_box_shell(&vb, -10, -10, -10, 10, 10, 10, 0u);  /* outer shell: 6 faces */
    vb_append_sphere_shell(&vb, 5, 1u);                        /* void cavity: 8 faces (WR5 .F.) */
    vb_prepare(&vb);

    /* CSG solid A = Box[-10,10]^3 (6 planes), solid B = Sphere(R=5) */
    BrepVkabCsgNode nd_box[11] = {
        { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_LEAF, 1ULL, 0ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_LEAF, 2ULL, 0ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_LEAF, 3ULL, 0ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_LEAF, 4ULL, 0ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_LEAF, 5ULL, 0ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_INTER, 0ULL, 1ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_INTER, 6ULL, 2ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_INTER, 7ULL, 3ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_INTER, 8ULL, 4ULL, 0ULL, 0, 0, 0, 0 },
        { BREP_VKAB_CSG_INTER, 9ULL, 5ULL, 0ULL, 0, 0, 0, 0 }
    };
    BrepVkabCsgNode nd_sp = { BREP_VKAB_CSG_LEAF, 0ULL, 0ULL, 0ULL, 0, 0, 0, 0 };
    BrepVkabSolidDesc sol_box = { &vb.surfs[0], 6ULL, nd_box, 11ULL };
    BrepVkabSolidDesc sol_sph = { &vb.surfs[6], 1ULL, &nd_sp,  1ULL };

    BrepVkabCellWitness wits[3] = {
        { 0ULL, 1ULL, 0ULL, { 50, 0, 0, 0ULL }, 0ULL },
        { 1ULL, 0ULL, 0ULL, {  8, 0, 0, 0ULL }, 0ULL }, /* in Box \ Sphere */
        { 2ULL, 0ULL, 0ULL, {  0, 0, 0, 0ULL }, 0ULL }  /* in Sphere cavity */
    };
    BrepVkabPatchIn pats[2] = {
        { 0ULL, 0ULL, 0ULL, 1ULL, 0ULL, 0ULL, 0LL, 0ULL },
        { 1ULL, 6ULL, 2ULL, 1ULL, 1ULL, 1ULL, 0LL, 0ULL }
    };
    i64 scr[16];
    BrepQcsgCell oc[3]; BrepQcsgFacePatch op[2]; BrepQcsgOutFace ob[2];
    BrepVkabFastIn fin = { &sol_box, &sol_sph, wits, 3ULL, pats, 2ULL, scr, 16ULL, BREP_VKAB_OP_DIFF, 7ULL };
    BrepVkabFastOut fout = { oc, 3ULL, op, 2ULL, ob, 2ULL, 0ULL, 0ULL };

    BrepVkabTopoName lin_src[2] = {
        { 0ULL, 0ULL, 0xFFFFFFFFFFFFFFFFULL, 0ULL, 0ULL, 0ULL }, /* outer box face */
        { 1ULL, 0ULL, 0xFFFFFFFFFFFFFFFFULL, 0ULL, 0ULL, 0ULL }  /* inner sphere void face (DIFF+WR5!) */
    };
    u64 lin_void[2] = { 0ULL, 1ULL };
    BrepVkabLineageIn lin_in = { lin_src, lin_void, 2ULL, 0ULL };
    BrepVkabTopoName topo_out[2];
    BrepStepV3Desc d_cav;
    u64 esc_mask = 99ULL, topo_cnt = 99ULL;

    BrepVkabPipelineCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.op = BREP_VKAB_OP_DIFF;
    ctx.step_flags = BREP_STEPV3_FLAG_AP214 | BREP_STEPV3_FLAG_SCALE6;
    ctx.fast_in = &fin;       ctx.fast_out = &fout;
    ctx.lineage_in = &lin_in; ctx.topo_out = topo_out; ctx.topo_cap = 2ULL;
    ctx.shell_hdr = &vb.hdr;  ctx.shell_bufs = &vb.src_bufs;
    ctx.step_bufs = &vb.dst_bufs; ctx.step_desc = &d_cav;
    ctx.out_esc_mask = &esc_mask; ctx.out_topo_cnt = &topo_cnt;

    u64 rc1 = leanqbe_brep_vkab_run_analytic_bool(&ctx);
    /* For DIFF + is_void=1 on src_solid=1: (0 ^ 1) ^ 1 == 0! (Double flip parity verified!) */
    check(rc1 == BREP_VKAB_OK && oc[1].kept == 1ULL && oc[2].kept == 0ULL &&
          topo_cnt == 2ULL && topo_out[0].orient_bit == 0ULL && topo_out[1].orient_bit == 0ULL,
          "Box - Sphere cavity via run_analytic_bool (11-node CSG DAG + WR5 double-flip TopoName)");

    double v_box_cav = 8000.0 - (4.0 / 3.0) * PI_C * 125.0;
    export_verify_and_save(&d_cav, "v4a_sphere_in_box_void", "v4a_sphere_in_box_void.step",
                           v_box_cav, 1e-6, 1, 2, 14, 1e-6, "BREP_WITH_VOIDS");

    /* 6b. Sphere(R=10) - Sphere(R=5) concentric hollow sphere (BREP_WITH_VOIDS + AP242) */
    vb_init(&vb, 1000000ULL);
    vb_begin_solid(&vb);
    vb_append_sphere_shell(&vb, 10, 0u);
    vb_append_sphere_shell(&vb,  5, 1u);
    vb_prepare(&vb);
    BrepStepV3Desc d_hsph;
    u64 rc2 = leanqbe_brep_vkab_pack_step_v3_desc(
        &vb.hdr, &vb.src_bufs, &vb.dst_bufs,
        BREP_STEPV3_FLAG_AP242 | BREP_STEPV3_FLAG_SCALE6, &d_hsph);
    check(rc2 == BREP_VKAB_OK, "Sphere(10) - Sphere(5) hollow shell packed via vkab_pack_step_v3_desc");
    double v_hsph = (4.0 / 3.0) * PI_C * (1000.0 - 125.0);
    export_verify_and_save(&d_hsph, "v4a_hollow_sphere_void", "v4a_hollow_sphere_void.step",
                           v_hsph, 1e-6, 1, 2, 16, 1e-6, "ORIENTED_CLOSED_SHELL");
}

/* ============================================================================
 * 9. Benchmark 7: Triple-Surface Vertex (d=3 CAD Escalation + Star Balance)
 * ============================================================================ */

static void bench7_triple_vertex_and_dcel2d(void) {
    printf("\n=== [7/8] Triple-Surface Vertex (d=3 CAD Escalation + Vertex-Star + 2D UV DCEL) ===\n");
    /* 7a. Stage V2 live Sturm root count on x^2 - 2 over [1, 2] (exact algebraic root isolation!) */
    static u64 limbs[32768];
    static BrepVkAlgNum atmp[64];
    static BrepVkAlgNum s_nums[4096];
    static BrepVkAlgPoly1 s_polys[32];
    static BrepVkAlgPoly2 s_bivs[8];
    static BrepVkAlgRat s_rats[16];
    limbs[0] = 2ULL; limbs[1] = 1ULL;
    BrepVkAlgArena arena = { limbs, 2ULL, 32768ULL, atmp };
    BrepVkAlgNum p_coeffs[3] = {
        { 0ULL, 1ULL, 1ULL, 0ULL }, /* -2 */
        { 0ULL, 0ULL, 0ULL, 0ULL }, /*  0 */
        { 1ULL, 1ULL, 0ULL, 0ULL }  /* +1 */
    };
    BrepVkAlgPoly1 p = { p_coeffs, 3ULL, 3ULL, 0ULL };
    BrepVkAlgRat r1 = { { 1ULL, 1ULL, 0ULL, 0ULL }, { 1ULL, 1ULL, 0ULL, 0ULL } }; /* 1/1 */
    BrepVkAlgRat r2 = { { 0ULL, 1ULL, 0ULL, 0ULL }, { 1ULL, 1ULL, 0ULL, 0ULL } }; /* 2/1 */
    BrepVkAlgScratch alg_scr = { s_nums, 4096ULL, s_polys, 32ULL, s_bivs, 8ULL, s_rats, 16ULL };
    u64 n_roots = 0ULL;
    u64 rc_st = leanqbe_brep_vkalg_poly1_sturm_count(&arena, &p, &r1, &r2, &n_roots, &alg_scr);
    check(rc_st == 1ULL && n_roots == 1ULL,
          "Stage V2 live poly1_sturm_count isolates unique sqrt(2) root in [1,2]");

    /* 7b. Triple-surface vertex (surf_valence = 3) triggers BREP_VKAB_ESC_TRIPLE_VERT (8)! */
    BrepVkabVertIn vt3 = { 0ULL, 3ULL, 0ULL, 0ULL };
    u64 mask = 0ULL;
    u64 rc_e = leanqbe_brep_vkab_detect_escalation(NULL, 0ULL, &vt3, 1ULL, &mask);
    check(rc_e == BREP_VKAB_OK && mask == BREP_VKAB_ESC_TRIPLE_VERT,
          "Triple-surface vertex (surf_valence=3) triggers BREP_VKAB_ESC_TRIPLE_VERT (8)");

    /* 7c. Balanced triple-surface vertex star: 3 surviving sheets, 6 incidences (in==out per sheet) */
    BrepAtotalCadCell3 cells[2];
    memset(cells, 0, sizeof(cells));
    cells[0].cell_id = 0u; cells[0].keep_3d = 0u;
    cells[1].cell_id = 1u; cells[1].keep_3d = 1u;
    BrepAtotalSheet sheets[3] = {
        { 0u, 0u, 0u, 0u, 1u, 1u, 1u, 0u },
        { 1u, 1u, 1u, 0u, 1u, 2u, 1u, 0u },
        { 2u, 2u, 2u, 0u, 1u, 3u, 1u, 0u }
    };
    BrepAtotalVertStar vs = { 0u, 3u, 0u, 6u, 1u, 1u, 0ULL };
    BrepAtotalVertIncid inc[6] = {
        { 0u, 0u, 0u, 1u, 1u, 1u, 0ULL }, { 0u, 1u, 0u, 0u, 0u, 1u, 0ULL },
        { 0u, 1u, 1u, 1u, 3u, 1u, 0ULL }, { 0u, 2u, 1u, 0u, 2u, 1u, 0ULL },
        { 0u, 2u, 2u, 1u, 5u, 1u, 0ULL }, { 0u, 0u, 2u, 0u, 4u, 1u, 0ULL }
    };
    BrepVkabStarView sv = { &vs, 1ULL, inc, 6ULL, 3ULL, 0ULL };
    check(leanqbe_brep_vkab_check_vertex_stars(cells, 2ULL, sheets, 3ULL, &sv) == BREP_VKAB_OK,
          "Balanced d=3 triple-surface vertex star passes vkab_check_vertex_stars (d(dC)=0)");
    /* Negative test: break incoming/outgoing balance on sheet 2 -> fail-closed BREP_VKAB_ERR_CERT_FAIL */
    inc[5].dir_in = 1u;
    check(leanqbe_brep_vkab_check_vertex_stars(cells, 2ULL, sheets, 3ULL, &sv) ==
          BREP_VKAB_ERR_CERT_FAIL,
          "Unbalanced d=3 triple-surface vertex star rejected fail-closed (rc=6)");

    /* 7d. 2D UV trim DCEL validation via vkab_check_trim_dcel2d (single triangle V=3,E=3,F=2,C=1) */
    BrepDcel2DEuler eu = { 3ULL, 6ULL, 2ULL, 2ULL, 1ULL, 0ULL, 0ULL, 1ULL };
    BrepDcel2DHe hes[6] = {
        { 0u, 1u, 3u, 1u, 2u, 0u, 0u, 1u },
        { 1u, 2u, 4u, 2u, 0u, 0u, 1u, 1u },
        { 2u, 0u, 5u, 0u, 1u, 0u, 2u, 1u },
        { 1u, 0u, 0u, 5u, 4u, 1u, 0u, 1u },
        { 2u, 1u, 1u, 3u, 5u, 1u, 1u, 1u },
        { 0u, 2u, 2u, 4u, 3u, 1u, 2u, 1u }
    };
    BrepDcel2DCycle cyc[2] = {
        { 0u, 0u, 3u, 0u, 0u, 0u, 0u, 0u },
        { 1u, 3u, 3u, 1u, 0u, 2u, 3u, 0u }
    };
    BrepVkabDcel2DView dv = { &eu, hes, 6ULL, cyc, 2ULL, 0ULL };
    check(leanqbe_brep_vkab_check_trim_dcel2d(&dv) == BREP_VKAB_OK,
          "Planar 2D UV trim DCEL (V=3,E=3,F=2,C=1) passes vkab_check_trim_dcel2d");

    /* 7e. R1 duplicate-cycle negative test: 8-HE DCEL with 3 true cycles where cycles[] repeats
     * {face_id=0, rep_he=0, cycle_len=2} 4 times (passes Euler + sum_len==8 + local walks, must
     * be rejected fail-closed by strict prev_rep < rep with BREP_VKAB_ERR_CERT_FAIL = 6). */
    BrepDcel2DEuler eu_dup = { 4ULL, 8ULL, 3ULL, 4ULL, 2ULL, 0ULL, 0ULL, 1ULL };
    BrepDcel2DHe hes_dup[8] = {
        { 0u, 1u, 2u, 1u, 1u, 0u, 0u, 1u },
        { 1u, 0u, 3u, 0u, 0u, 0u, 1u, 1u },
        { 1u, 0u, 0u, 3u, 3u, 1u, 0u, 1u },
        { 0u, 1u, 1u, 2u, 2u, 1u, 1u, 1u },
        { 2u, 3u, 5u, 5u, 7u, 2u, 2u, 1u },
        { 3u, 2u, 4u, 6u, 4u, 2u, 2u, 1u },
        { 2u, 3u, 7u, 7u, 5u, 2u, 3u, 1u },
        { 3u, 2u, 6u, 4u, 6u, 2u, 3u, 1u }
    };
    BrepDcel2DCycle cyc_dup[4] = {
        { 0u, 0u, 2u, 0u, 0u, 0u, 0u, 0u },
        { 0u, 0u, 2u, 0u, 0u, 0u, 0u, 0u },
        { 0u, 0u, 2u, 0u, 0u, 0u, 0u, 0u },
        { 0u, 0u, 2u, 0u, 0u, 0u, 0u, 0u }
    };
    BrepVkabDcel2DView dv_dup = { &eu_dup, hes_dup, 8ULL, cyc_dup, 4ULL, 0ULL };
    check(leanqbe_brep_vkab_check_trim_dcel2d(&dv_dup) == BREP_VKAB_ERR_CERT_FAIL,
          "Negative: 8-HE DCEL with 4x repeated {face=0,rep=0,len=2} cycle -> ERR_CERT_FAIL (6)");
}

/* ============================================================================
 * 10. Benchmark 8: 2k-Sheet Pinches + Guard-Page OOB Probes + Fail-Closed Suite
 * ============================================================================ */

static BrepAtotalJetSector mk_jet_sec(u32 br, u32 sec, i64 tx, i64 ty, u32 ord,
                                      i64 k2n, i64 k3n, u32 cb, u32 ca, u32 fid) {
    BrepAtotalJetSector s;
    memset(&s, 0, sizeof(s));
    s.tx = tx; s.ty = ty; s.jet_ord = ord;
    s.jet_c[0] = k2n; s.jet_c[1] = k3n;
    s.surf_id = sec;
    s.cell_below = cb; s.cell_above = ca; s.face_id = fid; s.flags = 1u;
    s.branch_id = br;
    return s;
}

static void *alloc_tail_guarded(size_t nbytes, void **out_page_base, size_t *out_map_len) {
    long pgsz = sysconf(_SC_PAGESIZE);
    size_t pg = (pgsz > 0) ? (size_t)pgsz : 4096u;
    size_t data_pages = (nbytes + pg - 1u) / pg;
    if (data_pages == 0u) data_pages = 1u;
    size_t total = (data_pages + 1u) * pg;
    void *base = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return NULL;
    if (mprotect((u8 *)base + data_pages * pg, pg, PROT_NONE) != 0) {
        munmap(base, total);
        return NULL;
    }
    *out_page_base = base;
    *out_map_len = total;
    /* Align returned pointer to 16B right up against the PROT_NONE guard page! */
    size_t aligned = (nbytes + 15u) & ~15u;
    return (u8 *)base + data_pages * pg - aligned;
}

static void bench8_pinches_guardpages_and_negatives(void) {
    printf("\n=== [8/8] 2k-Sheet Pinches + mprotect(PROT_NONE) Guard Pages + Fail-Closed Suite ===\n");
    /* 8a. Cross-stage live check of Track T2a (QuadricCsgProd) & Track T2b (AnalyticTotal) .o */
    BrepQcsgSurf qsp = {
        0ULL, BREP_QCSG_SURF_SPHERE, 0ULL, 0ULL, 0,0,0, 0,0,0, 10, 0, 0, 0, 1ULL,
        BREP_QCSG_SURF_ACTIVE
    };
    check(leanqbe_brep_qcsg_check_surf(&qsp) == BREP_VKAB_OK &&
          leanqbe_brep_qcsg_eval_surf_sign(&qsp, 0, 0, 0) == -1LL,
          "Track T2a live verified NativeBRepQuadricCsgProd linked & passing");

    /* 8b. 4-sheet (k=2) & 6-sheet (k=3) non-manifold pinch decomposition + order-8 jet sorting */
    BrepAtotalCadCell3 cells[6];
    memset(cells, 0, sizeof(cells));
    for (u32 i = 0u; i < 6u; i++) { cells[i].cell_id = i; cells[i].keep_3d = (i & 1u); }

    BrepAtotalJetSector secs4[4] = {
        /* Intentionally unsorted; order-3 jet separates identical tangents! */
        mk_jet_sec(0u, 2u, -1,  0, 2u, 0, 0, 0u, 1u, 20u),
        mk_jet_sec(0u, 0u,  1,  0, 3u, 5, 1, 0u, 1u, 10u),
        mk_jet_sec(0u, 3u,  0, -1, 2u, 0, 0, 1u, 0u, 30u),
        mk_jet_sec(0u, 1u,  1,  0, 3u, 5, 2, 1u, 0u, 11u)
    };
    check(leanqbe_brep_vkab_jet8_lt(&secs4[1], &secs4[3]) == 1ULL &&
          leanqbe_brep_atotal_jet_lt(&secs4[1], &secs4[3]) == 1ULL,
          "Stage V4a vkab_jet8_lt agrees with Track T2b atotal_jet_lt at order K=3");

    BrepAtotalBranch br4 = { 0u, 0u, 4u, 0u, 0u, 1u, 0ULL };
    BrepAtotalPinchTwin twins4[4];
    BrepVkabPinchOut po4 = { twins4, 4ULL, 0ULL, 4ULL };
    u64 rc_p4 = leanqbe_brep_vkab_decompose_branch_pinches(cells, 2ULL, &br4, 1ULL, secs4, &po4);
    bool inv4 = (rc_p4 == BREP_VKAB_OK && po4.n_twins == 4ULL);
    for (u32 i = 0u; inv4 && i < 4u; i++) {
        u32 tw = twins4[i].twin_slot;
        if (tw >= 4u || tw == i || twins4[tw].twin_slot != i ||
            twins4[tw].shell_pair != twins4[i].shell_pair) inv4 = false;
    }
    check(inv4 && twins4[0].shell_pair != twins4[2].shell_pair,
          "4-sheet (k=2) non-manifold pinch splits into 2 manifold twin-involution shell pairs");

    /* 6-sheet (k=3) pinch ring */
    BrepAtotalJetSector secs6[6] = {
        mk_jet_sec(0u, 0u,  1,  0, 2u, 0, 0, 0u, 1u, 0u),
        mk_jet_sec(0u, 1u,  1,  1, 2u, 0, 0, 1u, 0u, 1u),
        mk_jet_sec(0u, 2u,  0,  1, 2u, 0, 0, 0u, 1u, 2u),
        mk_jet_sec(0u, 3u, -1,  0, 2u, 0, 0, 1u, 0u, 3u),
        mk_jet_sec(0u, 4u, -1, -1, 2u, 0, 0, 0u, 1u, 4u),
        mk_jet_sec(0u, 5u,  0, -1, 2u, 0, 0, 1u, 0u, 5u)
    };
    BrepAtotalBranch br6 = { 0u, 0u, 6u, 0u, 0u, 1u, 0ULL };
    BrepAtotalPinchTwin twins6[6];
    BrepVkabPinchOut po6 = { twins6, 6ULL, 0ULL, 6ULL };
    u64 rc_p6 = leanqbe_brep_vkab_decompose_branch_pinches(cells, 2ULL, &br6, 1ULL, secs6, &po6);
    bool inv6 = (rc_p6 == BREP_VKAB_OK && po6.n_twins == 6ULL);
    for (u32 i = 0u; inv6 && i < 6u; i++) {
        u32 tw = twins6[i].twin_slot;
        if (tw >= 6u || tw == i || twins6[tw].twin_slot != i) inv6 = false;
    }
    check(inv6, "6-sheet (k=3) non-manifold pinch yields exact fixed-point-free twin involution");

    /* 8c. Live `mprotect(..., PROT_NONE)` guard-page OOB hardware probes! */
    void *b1 = NULL, *b2 = NULL, *b3 = NULL, *b4 = NULL;
    size_t l1 = 0, l2 = 0, l3 = 0, l4 = 0;
    BrepVkabSurf *g_surf = (BrepVkabSurf *)alloc_tail_guarded(sizeof(BrepVkabSurf), &b1, &l1);
    BrepVkabGradOut *g_grad = (BrepVkabGradOut *)alloc_tail_guarded(sizeof(BrepVkabGradOut), &b2, &l2);
    BrepAtotalJetSector *g_secs =
        (BrepAtotalJetSector *)alloc_tail_guarded(2u * sizeof(BrepAtotalJetSector), &b3, &l3);
    BrepVkabTopoName *g_topo =
        (BrepVkabTopoName *)alloc_tail_guarded(2u * sizeof(BrepVkabTopoName), &b4, &l4);
    check(g_surf && g_grad && g_secs && g_topo, "Allocated PROT_NONE tail-guarded pages");
    if (g_surf && g_grad && g_secs && g_topo) {
        *g_surf = mk_surf(0u, BREP_VKAB_SURF_TORUS, 1ULL, 0,0,0, 1,0,0, 0,1,0, 0,0,1, 21, 13);
        i64 gs = leanqbe_brep_vkab_eval_surf_sign(g_surf, 16, 0, 12, 0ULL);
        u64 gg = leanqbe_brep_vkab_eval_surf_grad(g_surf, 16, 0, 12, g_grad);
        g_secs[0] = mk_jet_sec(0u, 0u, -1, 0, 2u, 0, 0, 0u, 1u, 0u);
        g_secs[1] = mk_jet_sec(0u, 1u,  1, 0, 2u, 0, 0, 1u, 0u, 1u);
        u64 gsort = leanqbe_brep_vkab_sort_jet8_sectors(g_secs, 2ULL);
        BrepVkabTopoName tsrc[2] = {
            { 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL }, { 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL }
        };
        u64 tvd[2] = { 0ULL, 1ULL };
        BrepVkabLineageIn tlin = { tsrc, tvd, 2ULL, 0ULL };
        u64 tcnt = 0ULL;
        u64 gtn = leanqbe_brep_vkab_emit_toponames(&tlin, BREP_VKAB_OP_DIFF, g_topo, 2ULL, &tcnt);
        check(gs == 0LL && gg == BREP_VKAB_OK && gsort == BREP_VKAB_OK &&
              gtn == BREP_VKAB_OK && tcnt == 2ULL,
              "Live PROT_NONE tail guard-page probes: ZERO OOB reads/writes across 4 kernels");
    }
    if (b1) munmap(b1, l1);
    if (b2) munmap(b2, l2);
    if (b3) munmap(b3, l3);
    if (b4) munmap(b4, l4);

    /* 8d. Adversarial fail-closed negative test suite */
    check(leanqbe_brep_vkab_check_surf(NULL) == BREP_VKAB_ERR_DEGENERATE,
          "Negative: check_surf(NULL) -> ERR_DEGENERATE (3)");
    check(leanqbe_brep_vkab_eval_surf_sign(NULL, 0, 0, 0, 0ULL) == BREP_VKAB_EVAL_ERR,
          "Negative: eval_surf_sign(NULL) -> EVAL_ERR (2)");
    check(leanqbe_brep_vkab_run_analytic_bool(NULL) == BREP_VKAB_ERR_DEGENERATE,
          "Negative: run_analytic_bool(NULL) -> ERR_DEGENERATE (3)");
    BrepVkabPipelineCtx bad_ctx;
    memset(&bad_ctx, 0, sizeof(bad_ctx));
    u64 dum1 = 0ULL, dum2 = 0ULL;
    bad_ctx.op = 3ULL; bad_ctx.out_esc_mask = &dum1; bad_ctx.out_topo_cnt = &dum2;
    check(leanqbe_brep_vkab_run_analytic_bool(&bad_ctx) == BREP_VKAB_ERR_DEGENERATE,
          "Negative: run_analytic_bool(op=3) -> ERR_DEGENERATE (3)");

    /* Duplicate TopoName rejected fail-closed */
    BrepVkabTopoName dup_src[2] = {
        { 0ULL, 5ULL, 0ULL, 0ULL, 2ULL, 0ULL }, { 0ULL, 5ULL, 9ULL, 1ULL, 2ULL, 0ULL }
    };
    u64 dup_vd[2] = { 0ULL, 0ULL };
    BrepVkabLineageIn dup_lin = { dup_src, dup_vd, 2ULL, 0ULL };
    BrepVkabTopoName dup_out[2];
    u64 dup_cnt = 0ULL;
    check(leanqbe_brep_vkab_emit_toponames(&dup_lin, 0ULL, dup_out, 2ULL, &dup_cnt) ==
          BREP_VKAB_ERR_CERT_FAIL,
          "Negative: duplicate (src_solid, src_face, patch_id) TopoName -> ERR_CERT_FAIL (6)");
    check(leanqbe_brep_vkab_emit_toponames(&dup_lin, 0ULL, dup_out, 1ULL, &dup_cnt) ==
          BREP_VKAB_ERR_CAPACITY,
          "Negative: TopoName capacity overflow (n=2 > cap=1) -> ERR_CAPACITY (5)");

    /* Duplicate contact jet rejected fail-closed */
    BrepAtotalJetSector dup_sec[2] = {
        mk_jet_sec(0u, 0u, 1, 0, 2u, 3, 0, 0u, 1u, 0u),
        mk_jet_sec(0u, 1u, 1, 0, 2u, 3, 0, 1u, 0u, 1u)
    };
    check(leanqbe_brep_vkab_sort_jet8_sectors(dup_sec, 2ULL) == BREP_VKAB_ERR_CERT_FAIL,
          "Negative: duplicate jet8 sector -> ERR_CERT_FAIL (6)");

    /* Slit zero-length LINE edge & step_flags > 3 rejected fail-closed */
    static VkabBuilder bad_vb;
    vb_init(&bad_vb, 1000000ULL);
    vb_begin_solid(&bad_vb);
    vb_append_box_shell(&bad_vb, 0, 0, 0, 10, 10, 10, 0u);
    vb_prepare(&bad_vb);
    BrepStepV3Desc bad_desc;
    check(leanqbe_brep_vkab_pack_step_v3_desc(&bad_vb.hdr, &bad_vb.src_bufs,
            &bad_vb.dst_bufs, 4ULL, &bad_desc) == BREP_VKAB_ERR_CERT_FAIL,
          "Negative: pack_step_v3_desc(step_flags=4) -> ERR_CERT_FAIL (6)");
    bad_vb.dst_bufs.faces_cap = 2ULL;
    check(leanqbe_brep_vkab_pack_step_v3_desc(&bad_vb.hdr, &bad_vb.src_bufs,
            &bad_vb.dst_bufs, 0ULL, &bad_desc) == BREP_VKAB_ERR_CAPACITY,
          "Negative: pack_step_v3_desc(faces_cap=2 < 6) -> ERR_CAPACITY (5)");
    bad_vb.dst_bufs.faces_cap = VB_MAX_FACES;
    bad_vb.edges[0].v_end = bad_vb.edges[0].v_start; /* slit LINE edge! */
    check(leanqbe_brep_vkab_check_shell_watertight(&bad_vb.hdr, &bad_vb.src_bufs) ==
          BREP_VKAB_ERR_CERT_FAIL,
          "Negative: zero-length slit LINE edge -> check_shell_watertight ERR_CERT_FAIL (6)");

    /* BR_TANGENT escalates to HIGHER_JET even at max_jet_ord == 1 */
    BrepVkabSsiBranchIn tan_br = { 0ULL, 1ULL, BREP_VKAB_BR_TANGENT, 2ULL };
    u64 tan_mask = 0ULL;
    check(leanqbe_brep_vkab_detect_escalation(&tan_br, 1ULL, NULL, 0ULL, &tan_mask) ==
          BREP_VKAB_OK && (tan_mask & BREP_VKAB_ESC_HIGHER_JET) != 0ULL,
          "BR_TANGENT with max_jet_ord=1 escalates via BREP_VKAB_ESC_HIGHER_JET");

    /* ctx->op != fast_in->op rejected fail-closed with ERR_CERT_FAIL (6) */
    BrepVkabFastIn mis_fast;
    memset(&mis_fast, 0, sizeof(mis_fast));
    mis_fast.op = BREP_VKAB_OP_DIFF;
    BrepVkabPipelineCtx mis_ctx;
    memset(&mis_ctx, 0, sizeof(mis_ctx));
    u64 mis_esc = 0ULL, mis_topo = 0ULL;
    mis_ctx.op = BREP_VKAB_OP_UNION;
    mis_ctx.fast_in = &mis_fast;
    mis_ctx.out_esc_mask = &mis_esc;
    mis_ctx.out_topo_cnt = &mis_topo;
    check(leanqbe_brep_vkab_run_analytic_bool(&mis_ctx) == BREP_VKAB_ERR_CERT_FAIL,
          "Negative: run_analytic_bool(ctx->op != fast_in->op) -> ERR_CERT_FAIL (6)");
}

int main(int argc, char **argv) {
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) g_step_dir = argv[++i];
    }
    printf("=== Stage V4a NativeBRepVKernelAnalyticBool Zero-brep_exact_core.c Live E2E ===\n");
    bench1_steinmetz_cylinders();
    bench2_viviani_sphere_minus_cyl();
    bench3_torus_sphere_boolean();
    bench4_cone_cyl_and_ellipse();
    bench5_tangent_spheres_regularize();
    bench6_hollow_cavities_wr5();
    bench7_triple_vertex_and_dcel2d();
    bench8_pinches_guardpages_and_negatives();
    write_manifest();
    printf("\n=== V4a Summary: %d passed, %d failed (%u STEP files emitted) ===\n",
           g_pass, g_fail, g_n_cases);
    return (g_fail == 0) ? 0 : 1;
}
#endif
