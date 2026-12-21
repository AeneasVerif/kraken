/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage V5b Zero-Unverified-C11 Live Silicon E2E & AP214 STEP Suite
 * (`verified_vkernel_fillet_e2e_test.c`) for `NativeBRepVKernelFillet`
 * (`12` exported pure-GPR symbols / `24` verified fns, `<= std3`, `0 sorry`,
 * `0` relocations).
 *
 * Linked EXCLUSIVELY against `verified_brep_vkernel_fillet_x64.o`
 * (+ `verified_brep_step_verify_x64.o` to machine-verify exported AP214 STEP) —
 * ZERO `brep_minkowski.c`, ZERO `brep_exact_core.c`, ZERO OCCT linked!
 *
 * Exercises ALL 12 exported symbols live on x86-64 silicon:
 *   1.  leanqbe_brep_vkfillet_check_plane
 *   2.  leanqbe_brep_vkfillet_check_box
 *   3.  leanqbe_brep_vkfillet_plane_plane_cyl (orthogonal + 3-4-5 Pythagorean + concave/convex)
 *   4.  leanqbe_brep_vkfillet_plane_cyl_torus (internal + external coaxial non-spindle torus)
 *   5.  leanqbe_brep_vkfillet_3plane_sphere (orthogonal + 3-4-5 trihedral Cramer corner sphere)
 *   6.  leanqbe_brep_vkfillet_check_cyl_g1_cert (positive + 1-field tamper rejection)
 *   7.  leanqbe_brep_vkfillet_check_torus_g1_cert (positive + 1-field tamper rejection)
 *   8.  leanqbe_brep_vkfillet_check_sphere_g1_cert (positive + 1-field tamper rejection)
 *   9.  leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign (interior, all 26 boundary zones, exterior)
 *  10.  leanqbe_brep_vkfillet_check_shell_watertight (valid + twin/next/Euler/n_surfs tamper)
 *  11.  leanqbe_brep_vkfillet_produce_rounded_box (26-face complete Box(10,12,14) (+) B_2^2)
 *  12.  leanqbe_brep_vkfillet_produce_filleted_box (7-face single-edge & 18-face 4-top-edge+4-sph)
 *  13.  AP214 STEP export directly from verified flat buffers -> `leanqbe_brep_step_verify_bytes`
 *       + optional `--step-dir <dir>` manifest for FreeCAD 1.1.3 `BRepCheck=OK + BOPCheck=OK`.
 */

#define BREP_LINK_VERIFIED_X64_VKERNEL_FILLET 1
#define BREP_LINK_VERIFIED_STEP_VERIFY_X64    1
#include "brep_vkernel_fillet_proto.h"
#include "brep_step_v2_proto.h"

#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int g_pass = 0;
static int g_fail = 0;

#define VKF_CHECK(cond, msg) do {                                            \
    if (cond) {                                                              \
        g_pass++;                                                            \
    } else {                                                                 \
        g_fail++;                                                            \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));    \
    }                                                                        \
} while (0)

/* ============================================================================
 * 1. Small 3D Vector Helpers & Direct AP214 STEP Serializer (Zero Unverified Core)
 * ============================================================================ */

static double v3_dot(const double a[3], const double b[3]) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static void v3_cross(const double a[3], const double b[3], double out[3]) {
    double x = a[1] * b[2] - a[2] * b[1];
    double y = a[2] * b[0] - a[0] * b[2];
    double z = a[0] * b[1] - a[1] * b[0];
    out[0] = x; out[1] = y; out[2] = z;
}

static double v3_norm(const double a[3]) {
    return sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2]);
}

static bool v3_normalize(const double a[3], double out[3]) {
    double len = v3_norm(a);
    if (!(len > 1e-15)) return false;
    out[0] = a[0] / len; out[1] = a[1] / len; out[2] = a[2] / len;
    return true;
}

static void v3_ortho_x(const double z[3], const double hint[3], double out[3]) {
    double d = v3_dot(hint, z);
    double p[3] = { hint[0] - d * z[0], hint[1] - d * z[1], hint[2] - d * z[2] };
    if (v3_normalize(p, out)) return;
    double fb[3] = { (fabs(z[0]) < 0.9) ? 1.0 : 0.0, (fabs(z[0]) < 0.9) ? 0.0 : 1.0, 0.0 };
    double c[3];
    v3_cross(z, fb, c);
    v3_normalize(c, out);
}

static void fmt_step_real(double v, char *buf, size_t sz) {
    if (fabs(v) < 1e-15) v = 0.0;
    char tmp[64];
    int n = snprintf(tmp, sizeof(tmp), "%.17g", v);
    if (n <= 0) { snprintf(buf, sz, "0."); return; }
    size_t len = (size_t)n;
    if (len >= sizeof(tmp)) len = sizeof(tmp) - 1u;
    size_t e_idx = len;
    bool has_dot = false;
    for (size_t i = 0; i < len; i++) {
        if (tmp[i] == ',') tmp[i] = '.';
        if (tmp[i] == 'e') tmp[i] = 'E';
        if (tmp[i] == 'E' && e_idx == len) e_idx = i;
        if (tmp[i] == '.') has_dot = true;
    }
    size_t out = 0;
    for (size_t i = 0; i < len && out + 1u < sz; i++) {
        if (!has_dot && i == e_idx && out + 2u < sz) buf[out++] = '.';
        buf[out++] = tmp[i];
    }
    if (!has_dot && e_idx == len && out + 1u < sz) buf[out++] = '.';
    buf[out] = '\0';
}

static uint32_t emit_pt(FILE *fp, uint32_t *nid, const double p[3]) {
    char sx[64], sy[64], sz[64];
    fmt_step_real(p[0], sx, sizeof(sx));
    fmt_step_real(p[1], sy, sizeof(sy));
    fmt_step_real(p[2], sz, sizeof(sz));
    uint32_t id = (*nid)++;
    fprintf(fp, "#%u=CARTESIAN_POINT('',(%s,%s,%s));\n", id, sx, sy, sz);
    return id;
}

static uint32_t emit_dir(FILE *fp, uint32_t *nid, const double d[3]) {
    char sx[64], sy[64], sz[64];
    fmt_step_real(d[0], sx, sizeof(sx));
    fmt_step_real(d[1], sy, sizeof(sy));
    fmt_step_real(d[2], sz, sizeof(sz));
    uint32_t id = (*nid)++;
    fprintf(fp, "#%u=DIRECTION('',(%s,%s,%s));\n", id, sx, sy, sz);
    return id;
}

static uint32_t emit_ax2(FILE *fp, uint32_t *nid,
                         const double o[3], const double z[3], const double x[3]) {
    uint32_t pid = emit_pt(fp, nid, o);
    uint32_t zid = emit_dir(fp, nid, z);
    uint32_t xid = emit_dir(fp, nid, x);
    uint32_t pl = (*nid)++;
    fprintf(fp, "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n", pl, pid, zid, xid);
    return pl;
}

static bool export_vkfillet_shell_ap214(const char *path, const char *name,
                                        const BrepVkFilletShellBufs *bufs,
                                        const BrepVkFilletCounts *cnt) {
    FILE *fp = fopen(path, "wb");
    if (!fp) return false;

    fprintf(fp,
        "ISO-10303-21;\nHEADER;\n"
        "FILE_DESCRIPTION(('LeanQbe Stage V5b Verified NativeBRepVKernelFillet Solid'),'2;1');\n"
        "FILE_NAME('%s','2026-12-20T00:00:00',('LeanQbe'),('LeanQbe'),"
        "'LeanQbe NativeBRepVKernelFillet','LeanQbe BRep','');\n"
        "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n"
        "ENDSEC;\nDATA;\n"
        "#1=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2010,#2);\n"
        "#2=APPLICATION_CONTEXT('core data for automotive mechanical design processes');\n"
        "#3=SHAPE_DEFINITION_REPRESENTATION(#4,#10);\n"
        "#4=PRODUCT_DEFINITION_SHAPE('','',#5);\n"
        "#5=PRODUCT_DEFINITION('design','',#6,#9);\n"
        "#6=PRODUCT_DEFINITION_FORMATION('','',#7);\n"
        "#7=PRODUCT('%s','%s','',(#8));\n"
        "#8=PRODUCT_CONTEXT('',#2,'mechanical');\n"
        "#9=PRODUCT_DEFINITION_CONTEXT('part definition',#2,'design');\n"
        "#11=AXIS2_PLACEMENT_3D('',#12,#13,#14);\n"
        "#12=CARTESIAN_POINT('',(0.,0.,0.));\n"
        "#13=DIRECTION('',(0.,0.,1.));\n"
        "#14=DIRECTION('',(1.,0.,0.));\n"
        "#15=( GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#19)) "
        "GLOBAL_UNIT_ASSIGNED_CONTEXT((#16,#17,#18)) "
        "REPRESENTATION_CONTEXT('Context #1','3D Context with UNIT and UNCERTAINTY') );\n"
        "#16=( LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.) );\n"
        "#17=( NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.) );\n"
        "#18=( NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT() );\n"
        "#19=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#16,"
        "'distance_accuracy_value','confusion accuracy');\n"
        "#20=PRODUCT_RELATED_PRODUCT_CATEGORY('part',$,(#7));\n",
        name, name, name);

    uint32_t nid = 21u;
    uint32_t vp[128] = {0};
    uint32_t sf[128] = {0};
    uint32_t ec[128] = {0};
    uint64_t ev0[128] = {0}, ev1[128] = {0};
    uint32_t af[128] = {0};

    if (cnt->n_verts > 128u || cnt->n_faces > 128u || cnt->n_edges > 128u) {
        fclose(fp);
        return false;
    }

    /* 1. Vertices */
    for (uint64_t i = 0; i < cnt->n_verts; i++) {
        double p[3] = { (double)bufs->verts[i].x,
                        (double)bufs->verts[i].y,
                        (double)bufs->verts[i].z };
        uint32_t cp = emit_pt(fp, &nid, p);
        vp[i] = nid++;
        fprintf(fp, "#%u=VERTEX_POINT('',#%u);\n", vp[i], cp);
    }

    /* 2. Surfaces (seam/pole-free AXIS2_PLACEMENT_3D per face!) */
    for (uint64_t fi = 0; fi < cnt->n_faces; fi++) {
        const BrepVkFilletFace *f = &bufs->faces[fi];
        const BrepVkFilletSurf *s = &bufs->surfs[f->surf_id];
        double o[3] = { (double)s->ox, (double)s->oy, (double)s->oz };
        double a_raw[3] = { (double)s->ax, (double)s->ay, (double)s->az };
        double r_raw[3] = { (double)s->rx, (double)s->ry, (double)s->rz };
        double z[3], x[3];
        char sr[64];

        if (s->kind == BREP_VKFILLET_SURF_PLANE) {
            if (!v3_normalize(a_raw, z)) { fclose(fp); return false; }
            v3_ortho_x(z, r_raw, x);
            uint32_t pl = emit_ax2(fp, &nid, o, z, x);
            sf[fi] = nid++;
            fprintf(fp, "#%u=PLANE('',#%u);\n", sf[fi], pl);
        } else if (s->kind == BREP_VKFILLET_SURF_CYLINDER) {
            if (!v3_normalize(a_raw, z)) { fclose(fp); return false; }
            double avg[3] = {0.0, 0.0, 0.0};
            uint64_t cur = f->first_he;
            for (uint64_t k = 0; k < f->n_hes; k++) {
                const BrepVkFilletVert *v = &bufs->verts[bufs->hes[cur].v0];
                double d[3] = { (double)v->x - o[0], (double)v->y - o[1], (double)v->z - o[2] };
                double proj = v3_dot(d, z);
                avg[0] += d[0] - proj * z[0];
                avg[1] += d[1] - proj * z[1];
                avg[2] += d[2] - proj * z[2];
                cur = bufs->hes[cur].next;
            }
            /* Place x_ref OPPOSITE the arc midpoint so u lies in [3*pi/4, 5*pi/4], clear of u=0 seam! */
            double opp[3] = { -avg[0], -avg[1], -avg[2] };
            v3_ortho_x(z, opp, x);
            uint32_t pl = emit_ax2(fp, &nid, o, z, x);
            fmt_step_real((double)s->r_maj, sr, sizeof(sr));
            sf[fi] = nid++;
            fprintf(fp, "#%u=CYLINDRICAL_SURFACE('',#%u,%s);\n", sf[fi], pl, sr);
        } else if (s->kind == BREP_VKFILLET_SURF_SPHERE) {
            /* Standard axis z=(0,0,1) so all 3 octant arcs are exact meridian/equator curves,
             * with x_ref opposite the XY quadrant midpoint so u lies in [3*pi/4, 5*pi/4]! */
            double avg[3] = {0.0, 0.0, 0.0};
            uint64_t cur = f->first_he;
            for (uint64_t k = 0; k < f->n_hes && k < 3u; k++) {
                const BrepVkFilletVert *v = &bufs->verts[bufs->hes[cur].v0];
                avg[0] += (double)v->x - o[0];
                avg[1] += (double)v->y - o[1];
                avg[2] += (double)v->z - o[2];
                cur = bufs->hes[cur].next;
            }
            z[0] = 0.0; z[1] = 0.0; z[2] = 1.0;
            double opp[3] = { -avg[0], -avg[1], 0.0 };
            v3_ortho_x(z, opp, x);
            uint32_t pl = emit_ax2(fp, &nid, o, z, x);
            fmt_step_real((double)s->r_maj, sr, sizeof(sr));
            sf[fi] = nid++;
            fprintf(fp, "#%u=SPHERICAL_SURFACE('',#%u,%s);\n", sf[fi], pl, sr);
        } else {
            fclose(fp);
            return false;
        }
    }

    /* 3. Canonical undirected edges (exact LINE or exact 90-deg CIRCLE arc) */
    for (uint64_t h = 0; h < cnt->n_hes; h++) {
        const BrepVkFilletHe *he = &bufs->hes[h];
        uint64_t e = he->edge_id;
        if (e >= cnt->n_edges || ec[e] != 0u) continue;
        ev0[e] = he->v0;
        ev1[e] = he->v1;
        double p0[3] = { (double)bufs->verts[he->v0].x,
                         (double)bufs->verts[he->v0].y,
                         (double)bufs->verts[he->v0].z };
        double p1[3] = { (double)bufs->verts[he->v1].x,
                         (double)bufs->verts[he->v1].y,
                         (double)bufs->verts[he->v1].z };
        uint32_t crv = 0u;
        if (he->flags == BREP_VKFILLET_HE_LINE) {
            double d[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] }, du[3];
            if (!v3_normalize(d, du)) { fclose(fp); return false; }
            uint32_t lpt = emit_pt(fp, &nid, p0);
            uint32_t ldir = emit_dir(fp, &nid, du);
            uint32_t lvec = nid++;
            fprintf(fp, "#%u=VECTOR('',#%u,1.);\n", lvec, ldir);
            crv = nid++;
            fprintf(fp, "#%u=LINE('',#%u,#%u);\n", crv, lpt, lvec);
        } else {
            const BrepVkFilletHe *tw = &bufs->hes[he->twin];
            const BrepVkFilletSurf *s0 = &bufs->surfs[bufs->faces[he->face].surf_id];
            const BrepVkFilletSurf *s1 = &bufs->surfs[bufs->faces[tw->face].surf_id];
            double c[3], R = 0.0;
            if (s0->kind == BREP_VKFILLET_SURF_SPHERE) {
                c[0] = (double)s0->ox; c[1] = (double)s0->oy; c[2] = (double)s0->oz;
                R = (double)s0->r_maj;
            } else if (s1->kind == BREP_VKFILLET_SURF_SPHERE) {
                c[0] = (double)s1->ox; c[1] = (double)s1->oy; c[2] = (double)s1->oz;
                R = (double)s1->r_maj;
            } else {
                const BrepVkFilletSurf *cs =
                    (s0->kind == BREP_VKFILLET_SURF_CYLINDER) ? s0 : s1;
                double co[3] = { (double)cs->ox, (double)cs->oy, (double)cs->oz };
                double ca_raw[3] = { (double)cs->ax, (double)cs->ay, (double)cs->az }, ca[3];
                if (!v3_normalize(ca_raw, ca)) { fclose(fp); return false; }
                double dp[3] = { p0[0] - co[0], p0[1] - co[1], p0[2] - co[2] };
                double t = v3_dot(dp, ca);
                c[0] = co[0] + t * ca[0];
                c[1] = co[1] + t * ca[1];
                c[2] = co[2] + t * ca[2];
                R = (double)cs->r_maj;
            }
            double r0[3] = { p0[0] - c[0], p0[1] - c[1], p0[2] - c[2] };
            double r1[3] = { p1[0] - c[0], p1[1] - c[1], p1[2] - c[2] };
            double xr[3], yr[3], nrm[3];
            if (!v3_normalize(r0, xr) || !v3_normalize(r1, yr)) { fclose(fp); return false; }
            v3_cross(xr, yr, nrm);
            if (!v3_normalize(nrm, nrm)) { fclose(fp); return false; }
            uint32_t pl = emit_ax2(fp, &nid, c, nrm, xr);
            char sr[64];
            fmt_step_real(R, sr, sizeof(sr));
            crv = nid++;
            fprintf(fp, "#%u=CIRCLE('',#%u,%s);\n", crv, pl, sr);
        }
        ec[e] = nid++;
        fprintf(fp, "#%u=EDGE_CURVE('',#%u,#%u,#%u,.T.);\n", ec[e], vp[ev0[e]], vp[ev1[e]], crv);
    }

    /* 4. Faces, edge loops, closed shell, manifold solid B-Rep */
    for (uint64_t fi = 0; fi < cnt->n_faces; fi++) {
        const BrepVkFilletFace *f = &bufs->faces[fi];
        uint32_t oe[16];
        if (f->n_hes > 16u) { fclose(fp); return false; }
        uint64_t cur = f->first_he;
        for (uint64_t k = 0; k < f->n_hes; k++) {
            const BrepVkFilletHe *he = &bufs->hes[cur];
            uint64_t e = he->edge_id;
            bool same = (he->v0 == ev0[e] && he->v1 == ev1[e]);
            oe[k] = nid++;
            fprintf(fp, "#%u=ORIENTED_EDGE('',*,*,#%u,%s);\n", oe[k], ec[e], same ? ".T." : ".F.");
            cur = he->next;
        }
        uint32_t el = nid++;
        fprintf(fp, "#%u=EDGE_LOOP('',(", el);
        for (uint64_t k = 0; k < f->n_hes; k++) {
            fprintf(fp, "%s#%u", k ? "," : "", oe[k]);
        }
        fprintf(fp, "));\n");
        uint32_t fb = nid++;
        fprintf(fp, "#%u=FACE_OUTER_BOUND('',#%u,.T.);\n", fb, el);
        af[fi] = nid++;
        fprintf(fp, "#%u=ADVANCED_FACE('',(#%u),#%u,.T.);\n", af[fi], fb, sf[fi]);
    }

    uint32_t cs = nid++;
    fprintf(fp, "#%u=CLOSED_SHELL('',(", cs);
    for (uint64_t fi = 0; fi < cnt->n_faces; fi++) {
        fprintf(fp, "%s#%u", fi ? "," : "", af[fi]);
    }
    fprintf(fp, "));\n");
    uint32_t msb = nid++;
    fprintf(fp, "#%u=MANIFOLD_SOLID_BREP('%s',#%u);\n", msb, name, cs);
    fprintf(fp, "#10=ADVANCED_BREP_SHAPE_REPRESENTATION('%s',(#11,#%u),#15);\n"
                "ENDSEC;\nEND-ISO-10303-21;\n", name, msb);
    bool ok = (ferror(fp) == 0);
    if (fclose(fp) != 0) ok = false;
    return ok;
}

static bool verify_step_file_with_x64_verifier(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return false; }
    long sz = ftell(fp);
    if (sz <= 0 || fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return false; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(fp); return false; }
    bool rd = (fread(buf, 1u, (size_t)sz, fp) == (size_t)sz);
    fclose(fp);
    if (!rd) { free(buf); return false; }

    BrepStepVSlot *slots = (BrepStepVSlot *)calloc(4096u, sizeof(BrepStepVSlot));
    if (!slots) { free(buf); return false; }
    BrepStepVerifyDesc vd;
    memset(&vd, 0, sizeof(vd));
    vd.buf = buf;
    vd.len = (uint64_t)sz;
    vd.slots = slots;
    vd.max_slots = 4096u;
    vd.flags = 1ULL; /* strict AP214 Ed.3 + Part21:2002 REAL */
    uint64_t rc = leanqbe_brep_step_verify_bytes(&vd);
    free(slots);
    free(buf);
    return (rc == BREP_VKFILLET_OK && vd.err_code == 0ULL);
}

/* ============================================================================
 * 2. Exact G1 & Geometric Oracle Helpers + Test Suites
 * ============================================================================ */

static void test_planes_and_boxes(void) {
    BrepVkFilletPlane px = { 1, 0, 0, 1, 10, 0, 0, 0 };
    BrepVkFilletPlane p345 = { 3, 4, 0, 5, 25, 0, 0, 0 };
    BrepVkFilletPlane p236 = { 2, 3, 6, 7, -42, 0, 0, 0 };
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&px) == BREP_VKFILLET_OK, "check_plane unit X");
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&p345) == BREP_VKFILLET_OK, "check_plane 3-4-5");
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&p236) == BREP_VKFILLET_OK, "check_plane 2-3-6");

    /* Adversarial planes */
    BrepVkFilletPlane bad = px; bad.norm_s = 0;
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&bad) == BREP_VKFILLET_ERR_CERT_FAIL, "norm_s=0");
    bad = px; bad.nx = 0;
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&bad) == BREP_VKFILLET_ERR_CERT_FAIL, "zero normal");
    bad = p345; bad.norm_s = 6;
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&bad) == BREP_VKFILLET_ERR_CERT_FAIL, "||n||!=s");
    bad = px; bad.nx = 129; bad.norm_s = 129;
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&bad) == BREP_VKFILLET_ERR_CERT_FAIL, "|n|>128");
    bad = px; bad.d = 16777217LL;
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&bad) == BREP_VKFILLET_ERR_CERT_FAIL, "|d|>2^24");
    bad = px; bad.d = INT64_MIN;
    VKF_CHECK(leanqbe_brep_vkfillet_check_plane(&bad) == BREP_VKFILLET_ERR_CERT_FAIL, "d=INT64_MIN");

    /* Boxes */
    BrepVkFilletBox b_ok = { 0, 10, 0, 12, 0, 14, 2, BREP_VKFILLET_MODE_ROUNDED };
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_ok) == BREP_VKFILLET_OK, "check_box rounded");
    b_ok.mode = BREP_VKFILLET_MODE_FILLET1;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_ok) == BREP_VKFILLET_OK, "check_box fillet1");
    b_ok.mode = BREP_VKFILLET_MODE_FILLET4TOP;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_ok) == BREP_VKFILLET_OK, "check_box fillet4top");

    /* Adversarial boxes */
    BrepVkFilletBox b_bad = b_ok; b_bad.r = 0;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "r=0");
    b_bad = b_ok; b_bad.r = -1;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "r=-1");
    b_bad = b_ok; b_bad.r = 5; /* 2*5 == 10 == Lx */
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "2r>=Lx");
    b_bad = b_ok; b_bad.x0 = 10; b_bad.x1 = 10;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "x0>=x1");
    b_bad = b_ok; b_bad.x1 = 65537LL;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "coord>2^16");
    b_bad = b_ok; b_bad.x0 = -65537LL;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "coord<-2^16");
    b_bad = b_ok; b_bad.x0 = INT64_MIN;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "INT64_MIN");
    b_bad = b_ok; b_bad.mode = 3ULL;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "bad mode");
    b_bad = b_ok; b_bad.mode = UINT64_MAX;
    VKF_CHECK(leanqbe_brep_vkfillet_check_box(&b_bad) == BREP_VKFILLET_ERR_CERT_FAIL, "mode U64MAX");
}

static void test_plane_plane_cyl(void) {
    /* 1. Orthogonal planes x = 10, z = 14, r = 2, convex = +1 (outer round) */
    BrepVkFilletPlane p1 = { 1, 0, 0, 1, 10, 0, 0, 0 };
    BrepVkFilletPlane p2 = { 0, 0, 1, 1, 14, 0, 0, 0 };
    BrepVkFilletCylOut out;
    memset(&out, 0, sizeof(out));
    VKF_CHECK(leanqbe_brep_vkfillet_plane_plane_cyl(&p1, &p2, 2, 1, &out) == BREP_VKFILLET_OK,
              "ortho plane-plane cyl convex");
    VKF_CHECK(out.surf_kind == BREP_VKFILLET_SURF_CYLINDER && out.orient == 1 && out.radius == 2,
              "ortho cyl descriptor");
    /* Spine at x=8, z=12, axis=(0,-1,0); contact T1=(10,0,12), T2=(8,0,14) */
    VKF_CHECK(out.denom > 0 && out.c0x == 8 * out.denom && out.c0z == 12 * out.denom,
              "ortho cyl spine (8,0,12)");
    VKF_CHECK(out.t1x == 10 * out.t1_denom && out.t1z == 12 * out.t1_denom, "ortho cyl T1");
    VKF_CHECK(out.t2x == 8 * out.t2_denom && out.t2z == 14 * out.t2_denom, "ortho cyl T2");
    VKF_CHECK(leanqbe_brep_vkfillet_check_cyl_g1_cert(&p1, &p2, &out) == BREP_VKFILLET_OK,
              "ortho cyl G1 cert ok");

    /* 2. Inner concave fillet (convex = -1) */
    BrepVkFilletCylOut out_in;
    memset(&out_in, 0, sizeof(out_in));
    VKF_CHECK(leanqbe_brep_vkfillet_plane_plane_cyl(&p1, &p2, 3, -1, &out_in) == BREP_VKFILLET_OK,
              "ortho plane-plane cyl concave");
    VKF_CHECK(out_in.c0x == 13 * out_in.denom && out_in.c0z == 17 * out_in.denom,
              "concave cyl spine (13,0,17)");
    VKF_CHECK(leanqbe_brep_vkfillet_check_cyl_g1_cert(&p1, &p2, &out_in) == BREP_VKFILLET_OK,
              "concave cyl G1 cert ok");

    /* 3. Non-orthogonal 3-4-5 Pythagorean planes! (3x + 4y = 50, z = 20, r = 5) */
    BrepVkFilletPlane p345 = { 3, 4, 0, 5, 50, 0, 0, 0 };
    BrepVkFilletPlane pz = { 0, 0, 1, 1, 20, 0, 0, 0 };
    BrepVkFilletCylOut out345;
    memset(&out345, 0, sizeof(out345));
    VKF_CHECK(leanqbe_brep_vkfillet_plane_plane_cyl(&p345, &pz, 5, 1, &out345) == BREP_VKFILLET_OK,
              "3-4-5 Pythagorean cyl fillet");
    VKF_CHECK(leanqbe_brep_vkfillet_check_cyl_g1_cert(&p345, &pz, &out345) == BREP_VKFILLET_OK,
              "3-4-5 Pythagorean cyl G1 cert ok");

    /* 4. Non-orthogonal acute angle: (3,4,0)/5 and (4,3,0)/5, r = 3 */
    BrepVkFilletPlane p435 = { 4, 3, 0, 5, 40, 0, 0, 0 };
    BrepVkFilletCylOut out_oblique;
    memset(&out_oblique, 0, sizeof(out_oblique));
    VKF_CHECK(leanqbe_brep_vkfillet_plane_plane_cyl(&p345, &p435, 3, 1, &out_oblique)
              == BREP_VKFILLET_OK, "oblique 3-4-5 / 4-3-5 cyl fillet");
    VKF_CHECK(leanqbe_brep_vkfillet_check_cyl_g1_cert(&p345, &p435, &out_oblique)
              == BREP_VKFILLET_OK, "oblique cyl G1 cert ok");
    /* Verify G1 outward normal alignment in double precision on T1 and T2 */
    double c0[3] = { (double)out_oblique.c0x / (double)out_oblique.denom,
                     (double)out_oblique.c0y / (double)out_oblique.denom,
                     (double)out_oblique.c0z / (double)out_oblique.denom };
    double t1[3] = { (double)out_oblique.t1x / (double)out_oblique.t1_denom,
                     (double)out_oblique.t1y / (double)out_oblique.t1_denom,
                     (double)out_oblique.t1z / (double)out_oblique.t1_denom };
    double t2[3] = { (double)out_oblique.t2x / (double)out_oblique.t2_denom,
                     (double)out_oblique.t2y / (double)out_oblique.t2_denom,
                     (double)out_oblique.t2z / (double)out_oblique.t2_denom };
    double r1[3] = { t1[0] - c0[0], t1[1] - c0[1], t1[2] - c0[2] };
    double r2[3] = { t2[0] - c0[0], t2[1] - c0[1], t2[2] - c0[2] };
    VKF_CHECK(fabs(v3_norm(r1) - 3.0) < 1e-12 && fabs(v3_norm(r2) - 3.0) < 1e-12,
              "oblique exact dist(T_i, spine) == r");
    double n1[3] = { 0.6, 0.8, 0.0 }, n2[3] = { 0.8, 0.6, 0.0 };
    VKF_CHECK(fabs(v3_dot(r1, n1) - 3.0) < 1e-12 && fabs(v3_dot(r2, n2) - 3.0) < 1e-12,
              "oblique exact G1 outward normal match");

    /* 5. Adversarial: parallel planes, r <= 0, bad convex, tampered G1 cert */
    BrepVkFilletPlane p1_par = { 1, 0, 0, 1, 20, 0, 0, 0 };
    VKF_CHECK(leanqbe_brep_vkfillet_plane_plane_cyl(&p1, &p1_par, 2, 1, &out)
              == BREP_VKFILLET_ERR_CERT_FAIL, "parallel planes rejected");
    VKF_CHECK(leanqbe_brep_vkfillet_plane_plane_cyl(&p1, &p2, 0, 1, &out)
              == BREP_VKFILLET_ERR_CERT_FAIL, "cyl r=0 rejected");
    VKF_CHECK(leanqbe_brep_vkfillet_plane_plane_cyl(&p1, &p2, 2, 0, &out)
              == BREP_VKFILLET_ERR_CERT_FAIL, "cyl convex=0 rejected");
    BrepVkFilletCylOut tam = out345;
    tam.t1x += 1;
    VKF_CHECK(leanqbe_brep_vkfillet_check_cyl_g1_cert(&p345, &pz, &tam)
              == BREP_VKFILLET_ERR_CERT_FAIL, "cyl G1 cert tamper t1x rejected");
    tam = out345; tam.c0z -= 1;
    VKF_CHECK(leanqbe_brep_vkfillet_check_cyl_g1_cert(&p345, &pz, &tam)
              == BREP_VKFILLET_ERR_CERT_FAIL, "cyl G1 cert tamper c0z rejected");
    tam = out345; tam.surf_kind = BREP_VKFILLET_SURF_PLANE;
    VKF_CHECK(leanqbe_brep_vkfillet_check_cyl_g1_cert(&p345, &pz, &tam)
              == BREP_VKFILLET_ERR_CERT_FAIL, "cyl G1 cert wrong kind rejected");
}

static void test_plane_cyl_torus(void) {
    /* 1. External boss fillet: z = 0 (n = +Z), cyl R = 10 (out = +1), r = 3, convex = -1 -> R_maj = 13 */
    BrepVkFilletTorusIn tin_ext = { 0, 1, 5, -7, 10, 1, 3, -1 };
    BrepVkFilletTorusOut tout_ext;
    memset(&tout_ext, 0, sizeof(tout_ext));
    VKF_CHECK(leanqbe_brep_vkfillet_plane_cyl_torus(&tin_ext, &tout_ext) == BREP_VKFILLET_OK,
              "torus external boss fillet");
    VKF_CHECK(tout_ext.surf_kind == BREP_VKFILLET_SURF_TORUS && tout_ext.non_spindle == 1ULL &&
              tout_ext.r_maj == 13 && tout_ext.r_min == 3 && tout_ext.cz == 3 &&
              tout_ext.ring1_z == 0 && tout_ext.ring1_rho == 13 &&
              tout_ext.ring2_z == 3 && tout_ext.ring2_rho == 10,
              "torus external boss fields exact");
    VKF_CHECK(leanqbe_brep_vkfillet_check_torus_g1_cert(&tin_ext, &tout_ext) == BREP_VKFILLET_OK,
              "torus external G1 cert ok");

    /* 2. Internal outer round on cylinder rim: z = 20 (n=+Z), cyl R=10 (out=+1), r=2, convex=+1 -> R_maj=8 > 2 */
    BrepVkFilletTorusIn tin_rim = { 20, 1, 0, 0, 10, 1, 2, 1 };
    BrepVkFilletTorusOut tout_rim;
    memset(&tout_rim, 0, sizeof(tout_rim));
    VKF_CHECK(leanqbe_brep_vkfillet_plane_cyl_torus(&tin_rim, &tout_rim) == BREP_VKFILLET_OK,
              "torus cylinder rim round");
    VKF_CHECK(tout_rim.r_maj == 8 && tout_rim.r_min == 2 && tout_rim.cz == 18 &&
              tout_rim.ring1_z == 20 && tout_rim.ring1_rho == 8 &&
              tout_rim.ring2_z == 18 && tout_rim.ring2_rho == 10,
              "torus rim fields exact");
    VKF_CHECK(leanqbe_brep_vkfillet_check_torus_g1_cert(&tin_rim, &tout_rim) == BREP_VKFILLET_OK,
              "torus rim G1 cert ok");

    /* 3. Adversarial spindle torus (r_maj <= r_min): R_cyl=6, r=3, convex=+1 -> R_maj=3 == r_min */
    BrepVkFilletTorusIn tin_bad = { 20, 1, 0, 0, 6, 1, 3, 1 };
    BrepVkFilletTorusOut tout_bad;
    VKF_CHECK(leanqbe_brep_vkfillet_plane_cyl_torus(&tin_bad, &tout_bad)
              == BREP_VKFILLET_ERR_CERT_FAIL, "spindle torus R_maj==r rejected");
    tin_bad.r_cyl = 5; tin_bad.radius = 4; /* R_maj = 1 < 4 */
    VKF_CHECK(leanqbe_brep_vkfillet_plane_cyl_torus(&tin_bad, &tout_bad)
              == BREP_VKFILLET_ERR_CERT_FAIL, "spindle torus R_maj<r rejected");
    tin_bad = tin_ext; tin_bad.radius = 0;
    VKF_CHECK(leanqbe_brep_vkfillet_plane_cyl_torus(&tin_bad, &tout_bad)
              == BREP_VKFILLET_ERR_CERT_FAIL, "torus r=0 rejected");
    tin_bad = tin_ext; tin_bad.plane_nz = 2;
    VKF_CHECK(leanqbe_brep_vkfillet_plane_cyl_torus(&tin_bad, &tout_bad)
              == BREP_VKFILLET_ERR_CERT_FAIL, "torus plane_nz!=+-1 rejected");
    BrepVkFilletTorusOut tam = tout_rim;
    tam.ring1_rho += 1;
    VKF_CHECK(leanqbe_brep_vkfillet_check_torus_g1_cert(&tin_rim, &tam)
              == BREP_VKFILLET_ERR_CERT_FAIL, "torus G1 tamper ring1_rho rejected");
    tam = tout_rim; tam.non_spindle = 0ULL;
    VKF_CHECK(leanqbe_brep_vkfillet_check_torus_g1_cert(&tin_rim, &tam)
              == BREP_VKFILLET_ERR_CERT_FAIL, "torus G1 tamper non_spindle rejected");
}

static void test_3plane_sphere(void) {
    /* 1. Orthogonal corner x=10, y=12, z=14, r=2, convex=+1 -> center (8,10,12) */
    BrepVkFilletPlane px = { 1, 0, 0, 1, 10, 0, 0, 0 };
    BrepVkFilletPlane py = { 0, 1, 0, 1, 12, 0, 0, 0 };
    BrepVkFilletPlane pz = { 0, 0, 1, 1, 14, 0, 0, 0 };
    BrepVkFilletSphereOut sout;
    memset(&sout, 0, sizeof(sout));
    VKF_CHECK(leanqbe_brep_vkfillet_3plane_sphere(&px, &py, &pz, 2, 1, &sout) == BREP_VKFILLET_OK,
              "3-plane ortho sphere");
    VKF_CHECK(sout.surf_kind == BREP_VKFILLET_SURF_SPHERE && sout.denom == 1 &&
              sout.cx == 8 && sout.cy == 10 && sout.cz == 12 &&
              sout.p1x == 10 && sout.p1y == 10 && sout.p1z == 12 &&
              sout.p2x == 8 && sout.p2y == 12 && sout.p2z == 12 &&
              sout.p3x == 8 && sout.p3y == 10 && sout.p3z == 14,
              "3-plane ortho sphere center & 3 G1 contacts exact");
    VKF_CHECK(leanqbe_brep_vkfillet_check_sphere_g1_cert(&px, &py, &pz, &sout) == BREP_VKFILLET_OK,
              "3-plane ortho sphere G1 cert ok");

    /* 2. Non-orthogonal Pythagorean trihedral corner (3,4,0)/5, (0,3,4)/5, (0,0,1)/1, r=5 */
    BrepVkFilletPlane q1 = { 3, 4, 0, 5, 50, 0, 0, 0 };
    BrepVkFilletPlane q2 = { 0, 3, 4, 5, 60, 0, 0, 0 };
    BrepVkFilletPlane q3 = { 0, 0, 1, 1, 20, 0, 0, 0 };
    BrepVkFilletSphereOut sout_pyth;
    memset(&sout_pyth, 0, sizeof(sout_pyth));
    VKF_CHECK(leanqbe_brep_vkfillet_3plane_sphere(&q1, &q2, &q3, 5, 1, &sout_pyth)
              == BREP_VKFILLET_OK, "3-plane Pythagorean trihedral sphere");
    VKF_CHECK(leanqbe_brep_vkfillet_check_sphere_g1_cert(&q1, &q2, &q3, &sout_pyth)
              == BREP_VKFILLET_OK, "3-plane Pythagorean sphere G1 cert ok");

    /* 3. Adversarial: coplanar normals (det == 0), tampered cert */
    BrepVkFilletPlane q_cop = { 4, 3, 0, 5, 30, 0, 0, 0 };
    BrepVkFilletPlane q_cop2 = { 1, 0, 0, 1, 10, 0, 0, 0 };
    VKF_CHECK(leanqbe_brep_vkfillet_3plane_sphere(&q1, &q_cop, &q_cop2, 2, 1, &sout)
              == BREP_VKFILLET_ERR_CERT_FAIL, "coplanar 3-plane det=0 rejected");
    BrepVkFilletSphereOut tam = sout_pyth;
    tam.p2y += 1;
    VKF_CHECK(leanqbe_brep_vkfillet_check_sphere_g1_cert(&q1, &q2, &q3, &tam)
              == BREP_VKFILLET_ERR_CERT_FAIL, "sphere G1 cert tamper p2y rejected");
    tam = sout_pyth; tam.cx -= 1;
    VKF_CHECK(leanqbe_brep_vkfillet_check_sphere_g1_cert(&q1, &q2, &q3, &tam)
              == BREP_VKFILLET_ERR_CERT_FAIL, "sphere G1 cert tamper cx rejected");
}

static void test_rounded_box_sdf(void) {
    /* Box([0,10] x [0,12] x [0,14]) (+) B_5^2 (radius 5 -> Pythagorean 3-4-5 boundary points!) */
    BrepVkFilletBox b = { 0, 10, 0, 12, 0, 14, 5, BREP_VKFILLET_MODE_ROUNDED };
    /* Deep interior & box corners (inside Minkowski sum) */
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 5, 6, 7) == -1LL, "SDF center IN");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 0, 0, 0) == -1LL, "SDF corner IN");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 14, 6, 7) == -1LL, "SDF near+X IN");
    /* Exact boundary on all 6 shifted planar faces */
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, -5, 6, 7) == 0LL, "SDF -X face ON");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 15, 6, 7) == 0LL, "SDF +X face ON");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 5, -5, 7) == 0LL, "SDF -Y face ON");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 5, 17, 7) == 0LL, "SDF +Y face ON");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 5, 6, -5) == 0LL, "SDF -Z face ON");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 5, 6, 19) == 0LL, "SDF +Z face ON");
    /* Exact Pythagorean boundary on cylindrical edge blend: (10+3, 6, 14+4) -> dx=3, dz=4, d^2=25 */
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 13, 6, 18) == 0LL, "SDF cyl ON");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 13, 6, 17) == -1LL, "SDF cyl IN");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 13, 6, 19) == 1LL, "SDF cyl OUT");
    /* Exact Pythagorean 2-3-6 corner sphere with r=7 */
    BrepVkFilletBox b7 = { 0, 10, 0, 12, 0, 14, 7, BREP_VKFILLET_MODE_ROUNDED };
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b7, 12, 15, 20) == 0LL, "SDF sph ON");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b7, 12, 15, 19) == -1LL, "SDF sph IN");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b7, 12, 15, 21) == 1LL, "SDF sph OUT");
    /* Adversarial: out-of-range point & invalid box */
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, 131073LL, 0, 0)
              == BREP_VKFILLET_SDF_ERR, "SDF px > 2^17 err");
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b, INT64_MIN, 0, 0)
              == BREP_VKFILLET_SDF_ERR, "SDF px = INT64_MIN err");
    BrepVkFilletBox b_bad = b; b_bad.r = 0;
    VKF_CHECK(leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&b_bad, 0, 0, 0)
              == BREP_VKFILLET_SDF_ERR, "SDF invalid box err");
}

typedef struct {
    char   name[64];
    char   path[512];
    double expected_vol;
    int    expected_faces;
} StepCase;

static void test_shells_and_step(const char *step_dir) {
    BrepVkFilletVert verts[64];
    BrepVkFilletSurf surfs[64];
    BrepVkFilletFace faces[64];
    BrepVkFilletHe   hes[128];
    BrepVkFilletShellBufs bufs = { verts, 64u, surfs, 64u, faces, 64u, hes, 128u };
    BrepVkFilletCounts cnt;

    StepCase cases[3];
    int n_cases = 0;

    /* 1. Complete 26-face Rounded Box: Box([0,10] x [0,12] x [0,14]) (+) B_2^2 */
    BrepVkFilletBox br = { 0, 10, 0, 12, 0, 14, 2, BREP_VKFILLET_MODE_ROUNDED };
    memset(&cnt, 0, sizeof(cnt));
    VKF_CHECK(leanqbe_brep_vkfillet_produce_rounded_box(&br, &bufs, &cnt) == BREP_VKFILLET_OK,
              "produce_rounded_box ok");
    VKF_CHECK(cnt.n_verts == 24u && cnt.n_surfs == 26u && cnt.n_faces == 26u &&
              cnt.n_edges == 48u && cnt.n_hes == 96u && cnt.euler == 2LL &&
              cnt.n_cyls == 12u && cnt.n_spheres == 8u,
              "rounded_box exact counts 24V/26F/48E/96HE/chi=2/12cyl/8sph");
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &cnt) == BREP_VKFILLET_OK,
              "rounded_box watertight check ok");
    /* Every emitted vertex lies strictly ON ∂(Box (+) B_r^2) via verified SDF! */
    bool all_on = true;
    for (uint64_t i = 0; i < cnt.n_verts; i++) {
        if (leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(
                &br, verts[i].x, verts[i].y, verts[i].z) != 0LL) {
            all_on = false;
        }
    }
    VKF_CHECK(all_on, "rounded_box all 24 vertices have exact SDF == 0");

    /* Exact analytical volume: Lx*Ly*Lz + 2r(LxLy+LyLz+LzLx) + pi*r^2(Lx+Ly+Lz) + (4/3)pi*r^3 */
    double vol_rbox = 10.0 * 12.0 * 14.0
        + 2.0 * 2.0 * (10.0 * 12.0 + 12.0 * 14.0 + 14.0 * 10.0)
        + M_PI * 4.0 * (10.0 + 12.0 + 14.0)
        + (4.0 / 3.0) * M_PI * 8.0;
    if (step_dir && step_dir[0] != '\0') {
        StepCase *sc = &cases[n_cases++];
        const char *cname = "v5b_rounded_box_10_12_14_r2";
        snprintf(sc->name, sizeof(sc->name), "%s", cname);
        snprintf(sc->path, sizeof(sc->path), "%s/%s.step", step_dir, cname);
        sc->expected_vol = vol_rbox;
        sc->expected_faces = 26;
        VKF_CHECK(export_vkfillet_shell_ap214(sc->path, sc->name, &bufs, &cnt),
                  "export rounded_box AP214 STEP");
        VKF_CHECK(verify_step_file_with_x64_verifier(sc->path),
                  "NativeBRepStepVerify rounded_box AP214 STEP");
    }

    /* Adversarial watertightness & capacity checks on rounded_box */
    BrepVkFilletHe saved_he = hes[0];
    hes[0].twin = hes[0].twin ^ 1u;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL, "watertight rejects mutated twin");
    hes[0] = saved_he;
    BrepVkFilletCounts bad_cnt = cnt;
    bad_cnt.euler = 0;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &bad_cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL, "watertight rejects euler != 2");
    bad_cnt = cnt; bad_cnt.n_surfs = UINT64_MAX;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &bad_cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL, "watertight rejects n_surfs = U64MAX");
    BrepVkFilletShellBufs cap_buf = bufs;
    cap_buf.verts_cap = 23u; /* cap - 1 */
    VKF_CHECK(leanqbe_brep_vkfillet_produce_rounded_box(&br, &cap_buf, &cnt)
              == BREP_VKFILLET_ERR_CAPACITY, "rounded_box verts cap-1 rejected");
    cap_buf = bufs; cap_buf.hes_cap = 95u;
    VKF_CHECK(leanqbe_brep_vkfillet_produce_rounded_box(&br, &cap_buf, &cnt)
              == BREP_VKFILLET_ERR_CAPACITY, "rounded_box hes cap-1 rejected");
    BrepVkFilletBox br_wrong_mode = br; br_wrong_mode.mode = BREP_VKFILLET_MODE_FILLET1;
    VKF_CHECK(leanqbe_brep_vkfillet_produce_rounded_box(&br_wrong_mode, &bufs, &cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL, "rounded_box rejects mode!=0");

    /* 2. Single-Edge 7-Face Filleted Box (mode = 1): Box([0,10] x [0,12] x [0,14]), r = 2 */
    BrepVkFilletBox bf1 = { 0, 10, 0, 12, 0, 14, 2, BREP_VKFILLET_MODE_FILLET1 };
    memset(&cnt, 0, sizeof(cnt));
    VKF_CHECK(leanqbe_brep_vkfillet_produce_filleted_box(&bf1, &bufs, &cnt) == BREP_VKFILLET_OK,
              "produce_filleted_box mode=1 ok");
    VKF_CHECK(cnt.n_verts == 10u && cnt.n_surfs == 7u && cnt.n_faces == 7u &&
              cnt.n_edges == 15u && cnt.n_hes == 30u && cnt.euler == 2LL &&
              cnt.n_cyls == 1u && cnt.n_spheres == 0u,
              "fillet1 exact counts 10V/7F/15E/30HE/chi=2/1cyl/0sph");
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &cnt) == BREP_VKFILLET_OK,
              "fillet1 watertight check ok");
    double vol_f1 = 10.0 * 12.0 * 14.0 - (1.0 - M_PI / 4.0) * 4.0 * 12.0;
    if (step_dir && step_dir[0] != '\0') {
        StepCase *sc = &cases[n_cases++];
        const char *cname = "v5b_fillet1_box_10_12_14_r2";
        snprintf(sc->name, sizeof(sc->name), "%s", cname);
        snprintf(sc->path, sizeof(sc->path), "%s/%s.step", step_dir, cname);
        sc->expected_vol = vol_f1;
        sc->expected_faces = 7;
        VKF_CHECK(export_vkfillet_shell_ap214(sc->path, sc->name, &bufs, &cnt),
                  "export fillet1 AP214 STEP");
        VKF_CHECK(verify_step_file_with_x64_verifier(sc->path),
                  "NativeBRepStepVerify fillet1 AP214 STEP");
    }

    /* 3. 4-Top-Edge + 4-Corner-Sphere 18-Face Filleted Box (mode = 2): Box([0,10]x[0,12]x[0,14]), r=2 */
    BrepVkFilletBox bf4 = { 0, 10, 0, 12, 0, 14, 2, BREP_VKFILLET_MODE_FILLET4TOP };
    memset(&cnt, 0, sizeof(cnt));
    VKF_CHECK(leanqbe_brep_vkfillet_produce_filleted_box(&bf4, &bufs, &cnt) == BREP_VKFILLET_OK,
              "produce_filleted_box mode=2 ok");
    VKF_CHECK(cnt.n_verts == 20u && cnt.n_surfs == 18u && cnt.n_faces == 18u &&
              cnt.n_edges == 36u && cnt.n_hes == 72u && cnt.euler == 2LL &&
              cnt.n_cyls == 8u && cnt.n_spheres == 4u,
              "fillet4top exact counts 20V/18F/36E/72HE/chi=2/8cyl/4sph");
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &cnt) == BREP_VKFILLET_OK,
              "fillet4top watertight check ok");
    double vol_f4 = (14.0 - 2.0) * (10.0 * 12.0 - (4.0 - M_PI) * 4.0)
        + 2.0 * (10.0 - 4.0) * (12.0 - 4.0)
        + (M_PI / 2.0) * 4.0 * (10.0 + 12.0 - 8.0)
        + (2.0 / 3.0) * M_PI * 8.0;
    if (step_dir && step_dir[0] != '\0') {
        StepCase *sc = &cases[n_cases++];
        const char *cname = "v5b_fillet4top_box_10_12_14_r2";
        snprintf(sc->name, sizeof(sc->name), "%s", cname);
        snprintf(sc->path, sizeof(sc->path), "%s/%s.step", step_dir, cname);
        sc->expected_vol = vol_f4;
        sc->expected_faces = 18;
        VKF_CHECK(export_vkfillet_shell_ap214(sc->path, sc->name, &bufs, &cnt),
                  "export fillet4top AP214 STEP");
        VKF_CHECK(verify_step_file_with_x64_verifier(sc->path),
                  "NativeBRepStepVerify fillet4top AP214 STEP");
    }

    /* Adversarial capacity & mode rejections on produce_filleted_box */
    cap_buf = bufs; cap_buf.hes_cap = 29u;
    VKF_CHECK(leanqbe_brep_vkfillet_produce_filleted_box(&bf1, &cap_buf, &cnt)
              == BREP_VKFILLET_ERR_CAPACITY, "fillet1 hes cap-1 rejected");
    cap_buf = bufs; cap_buf.hes_cap = 71u;
    VKF_CHECK(leanqbe_brep_vkfillet_produce_filleted_box(&bf4, &cap_buf, &cnt)
              == BREP_VKFILLET_ERR_CAPACITY, "fillet4top hes cap-1 rejected");
    VKF_CHECK(leanqbe_brep_vkfillet_produce_filleted_box(&br, &bufs, &cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL, "filleted_box rejects mode=0");
    BrepVkFilletBox bf_oversize = bf4; bf_oversize.r = 5; /* 2*5 == 10 == Lx */
    VKF_CHECK(leanqbe_brep_vkfillet_produce_filleted_box(&bf_oversize, &bufs, &cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL, "filleted_box rejects 2r>=min_dim");

    /* Write FreeCAD manifest.json if --step-dir was supplied */
    if (step_dir && step_dir[0] != '\0' && n_cases > 0) {
        char mpath[512];
        snprintf(mpath, sizeof(mpath), "%s/manifest.json", step_dir);
        FILE *mfp = fopen(mpath, "wb");
        VKF_CHECK(mfp != NULL, "open vkernel_fillet STEP manifest");
        if (mfp) {
            fprintf(mfp, "{\n  \"cases\": [\n");
            for (int i = 0; i < n_cases; i++) {
                fprintf(mfp,
                    "    {\"name\": \"%s\", \"path\": \"%s\", \"expected_volume\": %.12f, "
                    "\"expected_solids\": 1, \"expected_shells\": 1, \"expected_faces\": %d, "
                    "\"rel_tol\": 1e-6, \"bop_check\": true}%s\n",
                    cases[i].name, cases[i].path, cases[i].expected_vol,
                    cases[i].expected_faces, (i + 1 < n_cases) ? "," : "");
            }
            fprintf(mfp, "  ]\n}\n");
            fclose(mfp);
        }
    }
}

static void test_watertight_p0_regressions(void) {
    /* First build a valid rounded box shell (24V/26S/26F/48E/96HE) as baseline. */
    BrepVkFilletVert verts[64];
    BrepVkFilletSurf surfs[64];
    BrepVkFilletFace faces[64];
    BrepVkFilletHe   hes[128];
    BrepVkFilletShellBufs bufs = { verts, 64u, surfs, 64u, faces, 64u, hes, 128u };
    BrepVkFilletCounts cnt;
    BrepVkFilletBox br = { 0, 10, 0, 12, 0, 14, 2, BREP_VKFILLET_MODE_ROUNDED };
    memset(&cnt, 0, sizeof(cnt));
    VKF_CHECK(leanqbe_brep_vkfillet_produce_rounded_box(&br, &bufs, &cnt) == BREP_VKFILLET_OK,
              "p0 baseline rounded_box ok");

    /* [P0-1] Capacity guards: count-1 exact malloc buffers + NULL/0 must fail closed (ERR_CAPACITY)
     * without ANY OOB read (enforced under ASan + exact-sized allocations). */
    BrepVkFilletShellBufs sb = bufs;
    sb.verts_cap = cnt.n_verts - 1u;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&sb, &cnt) == BREP_VKFILLET_ERR_CAPACITY,
              "p0-1 watertight verts_cap=nv-1 -> ERR_CAPACITY");
    sb = bufs; sb.verts = NULL; sb.verts_cap = 0u;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&sb, &cnt) == BREP_VKFILLET_ERR_CAPACITY,
              "p0-1 watertight verts=NULL cap=0 -> ERR_CAPACITY");

    sb = bufs; sb.surfs_cap = cnt.n_surfs - 1u;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&sb, &cnt) == BREP_VKFILLET_ERR_CAPACITY,
              "p0-1 watertight surfs_cap=ns-1 -> ERR_CAPACITY");
    sb = bufs; sb.surfs = NULL; sb.surfs_cap = 0u;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&sb, &cnt) == BREP_VKFILLET_ERR_CAPACITY,
              "p0-1 watertight surfs=NULL cap=0 -> ERR_CAPACITY");

    BrepVkFilletFace *short_faces =
        (BrepVkFilletFace *)malloc((size_t)(cnt.n_faces - 1u) * sizeof(BrepVkFilletFace));
    VKF_CHECK(short_faces != NULL, "p0-1 malloc short_faces");
    if (short_faces) {
        memcpy(short_faces, faces, (size_t)(cnt.n_faces - 1u) * sizeof(BrepVkFilletFace));
        sb = bufs; sb.faces = short_faces; sb.faces_cap = cnt.n_faces - 1u;
        VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&sb, &cnt)
                  == BREP_VKFILLET_ERR_CAPACITY,
                  "p0-1 watertight faces_cap=nf-1 (exact malloc) -> ERR_CAPACITY");
        free(short_faces);
    }
    sb = bufs; sb.faces = NULL; sb.faces_cap = 0u;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&sb, &cnt) == BREP_VKFILLET_ERR_CAPACITY,
              "p0-1 watertight faces=NULL cap=0 -> ERR_CAPACITY");

    BrepVkFilletHe *short_hes =
        (BrepVkFilletHe *)malloc((size_t)(cnt.n_hes - 1u) * sizeof(BrepVkFilletHe));
    VKF_CHECK(short_hes != NULL, "p0-1 malloc short_hes");
    if (short_hes) {
        memcpy(short_hes, hes, (size_t)(cnt.n_hes - 1u) * sizeof(BrepVkFilletHe));
        sb = bufs; sb.hes = short_hes; sb.hes_cap = cnt.n_hes - 1u;
        VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&sb, &cnt)
                  == BREP_VKFILLET_ERR_CAPACITY,
                  "p0-1 watertight hes_cap=nh-1 (exact malloc) -> ERR_CAPACITY");
        free(short_hes);
    }
    sb = bufs; sb.hes = NULL; sb.hes_cap = 0u;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&sb, &cnt) == BREP_VKFILLET_ERR_CAPACITY,
              "p0-1 watertight hes=NULL cap=0 -> ERR_CAPACITY");

    /* Header failure must return ERR_CERT_FAIL before touching array buffers even when NULL/0. */
    BrepVkFilletShellBufs null_bufs = { NULL, 0u, NULL, 0u, NULL, 0u, NULL, 0u };
    BrepVkFilletCounts bad_hdr = cnt;
    bad_hdr.euler = 0;
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&null_bufs, &bad_hdr)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-1 bad header with NULL/0 bufs -> ERR_CERT_FAIL");

    /* [P0-2] Exploit C: corrupted face first_he / n_hes on an otherwise valid rounded_box */
    BrepVkFilletFace saved_f0 = faces[0], saved_f1 = faces[1];
    faces[0].n_hes = 3u; /* sum_fnh = 95 != 96 and non-closing walk */
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-2 exploit C: face n_hes=3 (sum!=nh) rejected");
    faces[0].n_hes = 5u; faces[1].n_hes = 3u; /* preserves sum=96, breaks cycle closure */
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-2 exploit C: face n_hes=5/3 (sum=nh, bad cycle) rejected");
    faces[0] = saved_f0; faces[1] = saved_f1;
    faces[0].first_he = faces[1].first_he; /* points to another face's cycle */
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-2 exploit C: face first_he owned by face 1 rejected");
    faces[0].first_he = cnt.n_hes; /* out-of-range first_he */
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-2 exploit C: face first_he >= nh rejected");
    faces[0] = saved_f0;

    /* [P0-2] Exploit A: all-digon 2-cycles on 4V/4S/4F/6E/12HE with n_hes=3 (sum=12).
     * Every HE passes v0!=v1, twin involution (distinct faces), and next/prev inverses! */
    BrepVkFilletFace dig_f[4] = {
        { 0u, 0u, 3u, 0u }, { 1u, 2u, 3u, 0u }, { 2u, 4u, 3u, 0u }, { 3u, 6u, 3u, 0u }
    };
    BrepVkFilletHe dig_h[12] = {
        { 0u, 1u,  2u,  1u,  1u, 0u, 0u, 0u }, { 1u, 0u,  3u,  0u,  0u, 0u, 0u, 1u },
        { 1u, 0u,  0u,  3u,  3u, 1u, 0u, 0u }, { 0u, 1u,  1u,  2u,  2u, 1u, 0u, 1u },
        { 2u, 3u,  6u,  5u,  5u, 2u, 0u, 2u }, { 3u, 2u,  7u,  4u,  4u, 2u, 0u, 3u },
        { 3u, 2u,  4u,  7u,  7u, 3u, 0u, 2u }, { 2u, 3u,  5u,  6u,  6u, 3u, 0u, 3u },
        { 0u, 2u, 10u,  9u,  9u, 0u, 0u, 4u }, { 2u, 0u, 11u,  8u,  8u, 0u, 0u, 5u },
        { 2u, 0u,  8u, 11u, 11u, 2u, 0u, 4u }, { 0u, 2u,  9u, 10u, 10u, 2u, 0u, 5u }
    };
    BrepVkFilletCounts dig_cnt = { 4u, 4u, 4u, 6u, 12u, 2LL, 0u, 0u };
    BrepVkFilletShellBufs dig_bufs = { verts, 64u, surfs, 64u, dig_f, 4u, dig_h, 12u };
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&dig_bufs, &dig_cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-2 exploit A: all-digon 2-cycles rejected");

    /* [P0-2] Exploit B: multi-cycle face (two disjoint 3-cycles on face 0), 6V/5S/5F/9E/18HE. */
    BrepVkFilletFace mc_f[5] = {
        { 0u,  0u, 6u, 0u }, { 1u,  6u, 3u, 0u }, { 2u,  9u, 3u, 0u },
        { 3u, 12u, 3u, 0u }, { 4u, 15u, 3u, 0u }
    };
    BrepVkFilletHe mc_h[18] = {
        /* Face 0 Cycle A: 0->1->2->0 */
        { 0u, 1u,  6u,  1u,  2u, 0u, 0u, 0u }, { 1u, 2u,  8u,  2u,  0u, 0u, 0u, 1u },
        { 2u, 0u,  7u,  0u,  1u, 0u, 0u, 2u },
        /* Face 0 Cycle B: 3->4->5->3 */
        { 3u, 4u,  9u,  4u,  5u, 0u, 0u, 3u }, { 4u, 5u, 11u,  5u,  3u, 0u, 0u, 4u },
        { 5u, 3u, 10u,  3u,  4u, 0u, 0u, 5u },
        /* Face 1 (twins of Cycle A): 1->0->2->1 */
        { 1u, 0u,  0u,  7u,  8u, 1u, 0u, 0u }, { 0u, 2u,  2u,  8u,  6u, 1u, 0u, 2u },
        { 2u, 1u,  1u,  6u,  7u, 1u, 0u, 1u },
        /* Face 2 (twins of Cycle B): 4->3->5->4 */
        { 4u, 3u,  3u, 10u, 11u, 2u, 0u, 3u }, { 3u, 5u,  5u, 11u,  9u, 2u, 0u, 5u },
        { 5u, 4u,  4u,  9u, 10u, 2u, 0u, 4u },
        /* Face 3: 0->3->4->0 */
        { 0u, 3u, 15u, 13u, 14u, 3u, 0u, 6u }, { 3u, 4u, 17u, 14u, 12u, 3u, 0u, 7u },
        { 4u, 0u, 16u, 12u, 13u, 3u, 0u, 8u },
        /* Face 4 (twins of Face 3): 3->0->4->3 */
        { 3u, 0u, 12u, 16u, 17u, 4u, 0u, 6u }, { 0u, 4u, 14u, 17u, 15u, 4u, 0u, 8u },
        { 4u, 3u, 13u, 15u, 16u, 4u, 0u, 7u }
    };
    BrepVkFilletCounts mc_cnt = { 6u, 5u, 5u, 9u, 18u, 2LL, 0u, 0u };
    BrepVkFilletShellBufs mc_bufs = { verts, 64u, surfs, 64u, mc_f, 5u, mc_h, 18u };
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&mc_bufs, &mc_cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-2 exploit B (n_hes=6, two 3-cycles on face 0) rejected");
    mc_f[0].n_hes = 3u; /* walks Cycle A cleanly, leaves Cycle B uncounted (sum=15 != 18) */
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&mc_bufs, &mc_cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-2 exploit B (n_hes=3, sum_fnh=15 != 18) rejected");

    /* [P0-2] Slit edge: single primitive 5-cycle on face 0 with twin pair (he 1 <-> he 2)
     * both on face 0 (5V/4S/4F/7E/14HE, V-E+F=2, sum_fnh=14). */
    BrepVkFilletFace slit_f[4] = {
        { 0u,  0u, 5u, 0u }, { 1u,  5u, 3u, 0u }, { 2u,  8u, 3u, 0u }, { 3u, 11u, 3u, 0u }
    };
    BrepVkFilletHe slit_h[14] = {
        /* Face 0: 0->1->2->1->3->0 with slit he1<->he2 both on face 0 */
        { 0u, 1u,  5u,  1u,  4u, 0u, 0u, 0u }, { 1u, 2u,  2u,  2u,  0u, 0u, 0u, 1u },
        { 2u, 1u,  1u,  3u,  1u, 0u, 0u, 1u }, { 1u, 3u,  7u,  4u,  2u, 0u, 0u, 2u },
        { 3u, 0u,  6u,  0u,  3u, 0u, 0u, 3u },
        /* Face 1: 1->0->3->1 */
        { 1u, 0u,  0u,  6u,  7u, 1u, 0u, 0u }, { 0u, 3u,  4u,  7u,  5u, 1u, 0u, 3u },
        { 3u, 1u,  3u,  5u,  6u, 1u, 0u, 2u },
        /* Face 2: 0->4->3->0 */
        { 0u, 4u, 11u,  9u, 10u, 2u, 0u, 4u }, { 4u, 3u, 13u, 10u,  8u, 2u, 0u, 5u },
        { 3u, 0u, 12u,  8u,  9u, 2u, 0u, 6u },
        /* Face 3: 4->0->3->4 */
        { 4u, 0u,  8u, 12u, 13u, 3u, 0u, 4u }, { 0u, 3u, 10u, 13u, 11u, 3u, 0u, 6u },
        { 3u, 4u,  9u, 11u, 12u, 3u, 0u, 5u }
    };
    BrepVkFilletCounts slit_cnt = { 5u, 4u, 4u, 7u, 14u, 2LL, 0u, 0u };
    BrepVkFilletShellBufs slit_bufs = { verts, 64u, surfs, 64u, slit_f, 4u, slit_h, 14u };
    VKF_CHECK(leanqbe_brep_vkfillet_check_shell_watertight(&slit_bufs, &slit_cnt)
              == BREP_VKFILLET_ERR_CERT_FAIL,
              "p0-2 slit edge (hes[tw].face == fc) rejected");
}

int main(int argc, char **argv) {
    const char *step_dir = NULL;
    for (int i = 1; i + 1 < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0) {
            step_dir = argv[i + 1];
        }
    }

    test_planes_and_boxes();
    test_plane_plane_cyl();
    test_plane_cyl_torus();
    test_3plane_sphere();
    test_rounded_box_sdf();
    test_shells_and_step(step_dir);
    test_watertight_p0_regressions();

    printf("verified_vkernel_fillet_e2e_test: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
