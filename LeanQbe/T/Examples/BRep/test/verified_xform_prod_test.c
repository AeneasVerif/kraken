/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 6 Wave P6-1 Verified x86-64 Silicon & Live C11 End-to-End Test Suite for
 * `NativeBRepXformProd` (`11` exported pure-GPR symbols / `17` verified functions):
 *   Part A: Direct x86-64 silicon tests for ALL 11 exported `leanqbe_brep_xform_*`
 *           symbols + exhaustive adversarial negative & boundary/overflow tests.
 *   Part B: End-to-end live C11 runtime tests through `brep_profiles_*` asserting
 *           `ctx.x64_stats.xform_prod_calls > 0`, exact volumes, watertightness,
 *           and AP214 STEP export + FreeCAD `BRepCheck=OK + BOPCheck=OK` manifest!
 */
#include "brep_profiles.h"

#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

static void check(const char *name, bool ok, const char *detail) {
    if (ok) {
        g_pass++;
        printf("  [PASS] %-58s %s\n", name, detail ? detail : "");
    } else {
        g_fail++;
        printf("  [FAIL] %-58s %s\n", name, detail ? detail : "");
    }
}

/* Build canonical watertight unit cube [0,2]^3 (8 verts, 6 faces, 24 half-edges, 12 edges). */
typedef struct {
    BrepXformVert  verts[8];
    BrepXformPlane planes[6];
    BrepXformHe    hes[24];
    BrepXformShellIn sh;
} CubeFixture;

static void build_cube_fixture(CubeFixture *cf, i64 x0, i64 y0, i64 z0, i64 x1, i64 y1, i64 z1) {
    memset(cf, 0, sizeof(*cf));
    /* 8 vertices */
    const i64 coords[8][3] = {
        {x0, y0, z0}, {x1, y0, z0}, {x1, y1, z0}, {x0, y1, z0},
        {x0, y0, z1}, {x1, y0, z1}, {x1, y1, z1}, {x0, y1, z1}
    };
    for (int i = 0; i < 8; i++) {
        cf->verts[i] = (BrepXformVert){ coords[i][0], coords[i][1], coords[i][2], 1LL };
    }
    /* 6 outward faces (CCW from outside) */
    const u64 fverts[6][4] = {
        {0, 3, 2, 1}, /* 0: -Z (z = z0) */
        {4, 5, 6, 7}, /* 1: +Z (z = z1) */
        {0, 1, 5, 4}, /* 2: -Y (y = y0) */
        {2, 3, 7, 6}, /* 3: +Y (y = y1) */
        {0, 4, 7, 3}, /* 4: -X (x = x0) */
        {1, 2, 6, 5}  /* 5: +X (x = x1) */
    };
    const i64 fplanes[6][4] = {
        { 0,  0, -1,  z0},
        { 0,  0,  1, -z1},
        { 0, -1,  0,  y0},
        { 0,  1,  0, -y1},
        {-1,  0,  0,  x0},
        { 1,  0,  0, -x1}
    };
    for (int f = 0; f < 6; f++) {
        cf->planes[f] = (BrepXformPlane){
            fplanes[f][0], fplanes[f][1], fplanes[f][2], fplanes[f][3],
            1LL, 0ULL, (u64)f, 0ULL
        };
        for (int k = 0; k < 4; k++) {
            u64 hi = (u64)(f * 4 + k);
            cf->hes[hi].v0 = fverts[f][k];
            cf->hes[hi].v1 = fverts[f][(k + 1) % 4];
            cf->hes[hi].next = (u64)(f * 4 + (k + 1) % 4);
            cf->hes[hi].prev = (u64)(f * 4 + (k + 3) % 4);
            cf->hes[hi].face = (u64)f;
            cf->hes[hi].twin = UINT64_MAX;
            cf->hes[hi].edge = UINT64_MAX;
            cf->hes[hi].flags = 0ULL;
        }
    }
    u64 next_edge = 0ULL;
    for (u64 i = 0; i < 24ULL; i++) {
        if (cf->hes[i].twin != UINT64_MAX) continue;
        for (u64 j = i + 1ULL; j < 24ULL; j++) {
            if (cf->hes[j].v0 == cf->hes[i].v1 && cf->hes[j].v1 == cf->hes[i].v0) {
                cf->hes[i].twin = j;
                cf->hes[j].twin = i;
                cf->hes[i].edge = next_edge;
                cf->hes[j].edge = next_edge;
                next_edge++;
                break;
            }
        }
    }
    cf->sh = (BrepXformShellIn){ cf->verts, 8ULL, cf->planes, 6ULL, cf->hes, 24ULL, next_edge, 0ULL };
}

static bool check_all_incidence(const BrepXformShellOut *out) {
    for (u64 i = 0; i < out->n_he; i++) {
        const BrepXformHe *h = &out->hes[i];
        const BrepXformPlane *pl = &out->planes[h->face];
        const BrepXformVert *v0 = &out->verts[h->v0];
        const BrepXformVert *v1 = &out->verts[h->v1];
        __int128 e0 = (__int128)pl->a * v0->x + (__int128)pl->b * v0->y +
                      (__int128)pl->c * v0->z + (__int128)pl->d;
        __int128 e1 = (__int128)pl->a * v1->x + (__int128)pl->b * v1->y +
                      (__int128)pl->c * v1->z + (__int128)pl->d;
        if (e0 != 0 || e1 != 0 || v0->w != pl->scale || v1->w != pl->scale) return false;
    }
    return true;
}

/* ============================================================================
 * Part A: Direct Verified x86-64 Silicon Tests (All 11 Exported Symbols!)
 * ============================================================================ */

static void run_direct_silicon_tests(void) {
    printf("=== Part A: Direct Verified x86-64 Silicon Tests (11/11 Symbols) ===\n");

    /* 1. brep_xform_check_ortho_mat (positive + adversarial negatives) */
    {
        BrepXformMat3 id = { { 1, 0, 0, 0, 1, 0, 0, 0, 1 }, 1, 10, -20, 30, 0, 0, 0 };
        BrepXformMat3 pyth = { { 3, -4, 0, 4, 3, 0, 0, 0, 5 }, 5, 0, 0, 0, 0, 0, 0 };
        BrepXformMat3 mir = { { -1, 0, 0, 0, 1, 0, 0, 0, 1 }, 1, 0, 0, 0, 0, 0, 0 };
        BrepXformMat3 bad_scale = { { 2, 0, 0, 0, 2, 0, 0, 0, 2 }, 1, 0, 0, 0, 0, 0, 0 };
        BrepXformMat3 bad_sing = { { 1, 0, 0, 0, 1, 0, 0, 0, 0 }, 1, 0, 0, 0, 0, 0, 0 };
        BrepXformMat3 bad_s0 = { { 0, 0, 0, 0, 0, 0, 0, 0, 0 }, 0, 0, 0, 0, 0, 0, 0 };
        BrepXformMat3 bad_sneg = { { 1, 0, 0, 0, 1, 0, 0, 0, 1 }, -1, 0, 0, 0, 0, 0, 0 };
        BrepXformMat3 bad_ovf = { { 262145, 0, 0, 0, 262145, 0, 0, 0, 262145 }, 262145, 0, 0, 0, 0, 0, 0 };
        BrepXformMat3 bad_tx = { { 1, 0, 0, 0, 1, 0, 0, 0, 1 }, 1, 262145, 0, 0, 0, 0, 0 };
        BrepXformMat3 bad_min = { { INT64_MIN, 0, 0, 0, 1, 0, 0, 0, 1 }, 1, 0, 0, 0, 0, 0, 0 };
        i64 ds = 99;
        bool ok = true;
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&id, &ds) == BREP_OK && ds == 1);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&pyth, &ds) == BREP_OK && ds == 1);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&mir, &ds) == BREP_OK && ds == -1);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&bad_scale, &ds) == BREP_ERR_CERT_FAIL && ds == 0);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&bad_sing, &ds) == BREP_ERR_CERT_FAIL && ds == 0);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&bad_s0, &ds) == BREP_ERR_CERT_FAIL && ds == 0);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&bad_sneg, &ds) == BREP_ERR_CERT_FAIL && ds == 0);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&bad_ovf, &ds) == BREP_ERR_CERT_FAIL && ds == 0);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&bad_tx, &ds) == BREP_ERR_CERT_FAIL && ds == 0);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&bad_min, &ds) == BREP_ERR_CERT_FAIL && ds == 0);
        check("A1. check_ortho_mat (rigid/mirror + 7 adversarial)", ok, "10/10 cases");
    }

    /* 2. brep_xform_make_cayley_rot_z + fixed center + bounds */
    {
        BrepXformMat3 m;
        i64 ds = 0;
        bool ok = true;
        ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(1, 2, 10, -20, 5, &m) == BREP_OK);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&m, &ds) == BREP_OK && ds == 1 && m.s == 5);
        /* Center (10, -20, 5) must be fixed: M * c + t == s * c */
        BrepXformVert ctr = { 10, -20, 5, 1 }, ctr_out;
        ok = ok && (leanqbe_brep_xform_apply_points(&m, &ctr, 1ULL, &ctr_out, 1ULL) == BREP_OK);
        ok = ok && (ctr_out.x == 50 && ctr_out.y == -100 && ctr_out.z == 25 && ctr_out.w == 5);
        /* Adversarial bounds */
        ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(1, 0, 0, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(257, 1, 0, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(1, 257, 0, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(1, 1, 262145, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(100, 100, 200000, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        check("A2. make_cayley_rot_z (fixed center + 5 adversarial)", ok, "p/q=1/2, s=5");
    }

    /* 3. brep_xform_make_cayley_quat (120-deg diagonal + general 3D axis) */
    {
        BrepXformMat3 m, m2, m3;
        i64 ds = 0;
        bool ok = true;
        ok = ok && (leanqbe_brep_xform_make_cayley_quat(1, 1, 1, 1, &m) == BREP_OK);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&m, &ds) == BREP_OK && ds == 1 && m.s == 4);
        /* Cube of 120-deg rotation must equal scaled identity (s = 64)! */
        ok = ok && (leanqbe_brep_xform_compose_mat(&m, &m, &m2) == BREP_OK);
        ok = ok && (leanqbe_brep_xform_compose_mat(&m2, &m, &m3) == BREP_OK);
        ok = ok && (m3.s == 64 && m3.m[0] == 64 && m3.m[4] == 64 && m3.m[8] == 64 &&
                    m3.m[1] == 0 && m3.m[2] == 0 && m3.m[3] == 0 && m3.m[5] == 0 &&
                    m3.m[6] == 0 && m3.m[7] == 0);
        ok = ok && (leanqbe_brep_xform_make_cayley_quat(3, 1, -2, 4, &m) == BREP_OK);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&m, &ds) == BREP_OK && ds == 1 && m.s == 30);
        /* Adversarial */
        ok = ok && (leanqbe_brep_xform_make_cayley_quat(0, 0, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_cayley_quat(129, 0, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_cayley_quat(0, 0, 0, INT64_MIN, &m) == BREP_ERR_CERT_FAIL);
        check("A3. make_cayley_quat (120-deg^3 = I + general + adv)", ok, "s=4 & s=30");
    }

    /* 4. brep_xform_make_mirror_plane + compose involution M(M) == s^2 * I */
    {
        BrepXformMat3 m, mm;
        i64 ds = 0;
        bool ok = true;
        /* Diagonal plane x + y + z = 3 -> n = (1,1,1), n^2 = 3, t = (6,6,6) */
        ok = ok && (leanqbe_brep_xform_make_mirror_plane(1, 1, 1, 3, &m) == BREP_OK);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&m, &ds) == BREP_OK && ds == -1 && m.s == 3);
        ok = ok && (leanqbe_brep_xform_compose_mat(&m, &m, &mm) == BREP_OK);
        ok = ok && (leanqbe_brep_xform_check_ortho_mat(&mm, &ds) == BREP_OK && ds == 1);
        ok = ok && (mm.s == 9 && mm.m[0] == 9 && mm.m[4] == 9 && mm.m[8] == 9 &&
                    mm.m[1] == 0 && mm.m[2] == 0 && mm.m[3] == 0 && mm.m[5] == 0 &&
                    mm.m[6] == 0 && mm.m[7] == 0 && mm.tx == 0 && mm.ty == 0 && mm.tz == 0);
        /* Adversarial */
        ok = ok && (leanqbe_brep_xform_make_mirror_plane(0, 0, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_mirror_plane(257, 0, 0, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_mirror_plane(200, 200, 200, 0, &m) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_make_mirror_plane(1, 0, 0, 200000, &m) == BREP_ERR_CERT_FAIL);
        check("A4. make_mirror_plane (x+y+z=3, M^2=I + 4 adv)", ok, "det=-1, M^2=9*I");
    }

    /* 5. brep_xform_compose_mat overflow & sign table */
    {
        BrepXformMat3 r1, r2, m1, out;
        bool ok = true;
        ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(1, 2, 0, 0, 0, &r1) == BREP_OK); /* s=5 */
        ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(25, 25, 0, 0, 0, &r2) == BREP_OK); /* s=1250 */
        ok = ok && (leanqbe_brep_xform_make_mirror_plane(1, 2, 3, 0, &m1) == BREP_OK); /* s=14 */
        ok = ok && (leanqbe_brep_xform_compose_mat(&r1, &m1, &out) == BREP_OK && out.det_sign == -1 && out.s == 70);
        /* Scale overflow: 1250 * 1250 = 1,562,500 > 2^18 -> fail closed! */
        ok = ok && (leanqbe_brep_xform_compose_mat(&r2, &r2, &out) == BREP_ERR_CERT_FAIL);
        check("A5. compose_mat (rigid*mirror=-1 + scale overflow)", ok, "s=70 ok, 1250^2 rejected");
    }

    /* 6. brep_xform_apply_points & brep_xform_apply_planes + adversarial bounds */
    {
        BrepXformMat3 m, id = { { 1, 0, 0, 0, 1, 0, 0, 0, 1 }, 1, 5, -3, 2, 1, 0, 0 };
        leanqbe_brep_xform_make_mirror_plane(1, 1, 1, 0, &m);
        BrepXformVert v[2] = { { 1, 2, 3, 1 }, { -4, 5, 6, 1 } }, vo[2];
        BrepXformVert bad_w = { 1, 2, 3, 2 }, bad_x = { 262145, 0, 0, 1 };
        BrepXformPlane pl = { 1, 0, 0, -1, 1, 0, 7, 0 }, plo;
        BrepXformPlane bad_d26 = { 1, 0, 0, 67108865LL, 1, 0, 0, 0 };
        BrepXformPlane ok_d38  = { 1, 0, 0, 274877906944LL, 1, 0, 0, 0 };
        BrepXformPlane bad_d38 = { 1, 0, 0, 274877906945LL, 1, 0, 0, 0 };
        BrepXformPlane bad_n0  = { 0, 0, 0, 0, 1, 0, 0, 0 };
        bool ok = true;
        ok = ok && (leanqbe_brep_xform_apply_points(&m, v, 2ULL, vo, 2ULL) == BREP_OK);
        ok = ok && (vo[0].x == -9 && vo[0].y == -6 && vo[0].z == -3 && vo[0].w == 3);
        ok = ok && (leanqbe_brep_xform_apply_points(&m, v, 2ULL, vo, 1ULL) == BREP_ERR_CAPACITY);
        ok = ok && (leanqbe_brep_xform_apply_points(&m, &bad_w, 1ULL, vo, 1ULL) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_apply_points(&m, &bad_x, 1ULL, vo, 1ULL) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_apply_points(&m, v, UINT64_MAX, vo, 2ULL) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_apply_planes(&m, &pl, 1ULL, &plo, 1ULL, 42ULL) == BREP_OK);
        ok = ok && (plo.instance_id == 42ULL && plo.src_face_id == 7ULL && plo.mirror_flip == 1ULL);
        ok = ok && (leanqbe_brep_xform_apply_planes(&m, &bad_d26, 1ULL, &plo, 1ULL, 0ULL) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_apply_planes(&id, &ok_d38, 1ULL, &plo, 1ULL, 0ULL) == BREP_OK);
        ok = ok && (leanqbe_brep_xform_apply_planes(&id, &bad_d38, 1ULL, &plo, 1ULL, 0ULL) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_apply_planes(&id, &bad_n0, 1ULL, &plo, 1ULL, 0ULL) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_apply_planes(&id, &pl, 1ULL, &plo, 0ULL, 0ULL) == BREP_ERR_CAPACITY);
        check("A6. apply_points & apply_planes (s=1 D38, s>1 D26, adv)", ok, "13/13 checks");
    }

    /* 7. brep_xform_check_shell_watertight + broken-topology mutations */
    {
        CubeFixture cf;
        build_cube_fixture(&cf, 0, 0, 0, 2, 2, 2);
        bool ok = (leanqbe_brep_xform_check_shell_watertight(cf.hes, 24, 8, 6, 12) == BREP_OK);
        /* Break twin involution */
        BrepXformHe bad[24];
        memcpy(bad, cf.hes, sizeof(bad)); bad[0].twin = 0;
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(bad, 24, 8, 6, 12) == BREP_ERR_CERT_FAIL);
        /* Break next/prev bijection */
        memcpy(bad, cf.hes, sizeof(bad)); bad[0].next = bad[1].next;
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(bad, 24, 8, 6, 12) == BREP_ERR_CERT_FAIL);
        /* Break twin endpoint match */
        memcpy(bad, cf.hes, sizeof(bad)); bad[0].v0 = bad[0].v1;
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(bad, 24, 8, 6, 12) == BREP_ERR_CERT_FAIL);
        /* Zero / UINT64_MAX counts */
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(cf.hes, 0, 8, 6, 12) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(cf.hes, UINT64_MAX, 8, 6, 12) == BREP_ERR_CERT_FAIL);
        check("A7. check_shell_watertight (cube + 5 broken mutations)", ok, "24 HEs, 12 edges");
    }

    /* 8. brep_xform_produce_shell: diagonal det = -1 mirror + winding reversal + M(M(S)) = S */
    {
        CubeFixture cf;
        build_cube_fixture(&cf, 1, 2, 3, 4, 6, 8);
        BrepXformMat3 mir;
        leanqbe_brep_xform_make_mirror_plane(1, 1, 1, 0, &mir); /* x + y + z = 0, s = 3 */
        BrepXformVert ov[8], ov2[8];
        BrepXformPlane op[6], op2[6];
        BrepXformHe oh[24], oh2[24];
        BrepXformShellOut out1 = { ov, 8, 0, op, 6, 0, oh, 24, 0, 0, 0, 0 };
        BrepXformShellOut out2 = { ov2, 8, 0, op2, 6, 0, oh2, 24, 0, 0, 0, 0 };
        bool ok = (leanqbe_brep_xform_produce_shell(&cf.sh, &mir, 0ULL, &out1) == BREP_OK);
        ok = ok && (out1.det_sign == -1LL && out1.n_verts == 8 && out1.n_faces == 6 && out1.n_he == 24);
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(out1.hes, 24, 8, 6, 12) == BREP_OK);
        ok = ok && check_all_incidence(&out1);
        /* Verify exact cycle reversal on every half-edge! */
        for (u64 i = 0; i < 24 && ok; i++) {
            if (out1.hes[i].v0 != cf.hes[i].v1 || out1.hes[i].v1 != cf.hes[i].v0 ||
                out1.hes[i].next != cf.hes[i].prev || out1.hes[i].prev != cf.hes[i].next ||
                out1.hes[i].twin != cf.hes[i].twin || out1.hes[i].flags != 1ULL) ok = false;
        }
        /* Apply second reflection (after dividing out w=3 -> wait: normalize w=1 on a 3x-scaled grid!) */
        BrepXformVert ov_norm[8];
        BrepXformPlane op_norm[6];
        for (int i = 0; i < 8; i++) { ov_norm[i] = ov[i]; ov_norm[i].w = 1LL; }
        for (int i = 0; i < 6; i++) { op_norm[i] = op[i]; op_norm[i].scale = 1LL; }
        BrepXformShellIn sh1 = { ov_norm, 8, op_norm, 6, oh, 24, 12, 0 };
        ok = ok && (leanqbe_brep_xform_produce_shell(&sh1, &mir, 0ULL, &out2) == BREP_OK);
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(out2.hes, 24, 8, 6, 12) == BREP_OK);
        for (int i = 0; i < 8 && ok; i++) {
            /* Second mirror multiplies by s^2 = 9, restoring exact 9 * original vertex! */
            if (ov2[i].x != 9 * cf.verts[i].x || ov2[i].y != 9 * cf.verts[i].y ||
                ov2[i].z != 9 * cf.verts[i].z) ok = false;
        }
        for (u64 i = 0; i < 24 && ok; i++) {
            if (oh2[i].v0 != cf.hes[i].v0 || oh2[i].v1 != cf.hes[i].v1 ||
                oh2[i].next != cf.hes[i].next || oh2[i].prev != cf.hes[i].prev) ok = false;
        }
        /* Zero capacity fail-closed */
        BrepXformShellOut out_small = { ov, 7, 0, op, 6, 0, oh, 24, 0, 0, 0, 0 };
        ok = ok && (leanqbe_brep_xform_produce_shell(&cf.sh, &mir, 0ULL, &out_small) == BREP_ERR_CAPACITY);
        check("A8. produce_shell (det=-1 mirror + reversal + M(M(S))=S)", ok, "exact 9*V & HE restored");
    }

    /* 9. brep_xform_produce_linear_array (4 copies + adversarial) */
    {
        CubeFixture cf;
        build_cube_fixture(&cf, 0, 0, 0, 2, 2, 2);
        BrepXformVert ov[32]; BrepXformPlane op[24]; BrepXformHe oh[96];
        BrepXformShellOut out = { ov, 32, 0, op, 24, 0, oh, 96, 0, 0, 0, 0 };
        bool ok = (leanqbe_brep_xform_produce_linear_array(&cf.sh, 5, 0, 0, 4ULL, &out) == BREP_OK);
        ok = ok && (out.n_verts == 32 && out.n_faces == 24 && out.n_he == 96 && out.n_edges == 48);
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(out.hes, 96, 32, 24, 48) == BREP_OK);
        ok = ok && check_all_incidence(&out);
        for (u64 k = 0; k < 4 && ok; k++) {
            if (op[k * 6].instance_id != k || ov[k * 8].x != (i64)(k * 5)) ok = false;
        }
        /* Adversarial */
        ok = ok && (leanqbe_brep_xform_produce_linear_array(&cf.sh, 0, 0, 0, 2ULL, &out) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_produce_linear_array(&cf.sh, 5, 0, 0, 0ULL, &out) == BREP_ERR_CERT_FAIL);
        ok = ok && (leanqbe_brep_xform_produce_linear_array(&cf.sh, 200000, 0, 0, 3ULL, &out) == BREP_ERR_CERT_FAIL);
        BrepXformShellOut small = { ov, 31, 0, op, 24, 0, oh, 96, 0, 0, 0, 0 };
        ok = ok && (leanqbe_brep_xform_produce_linear_array(&cf.sh, 5, 0, 0, 4ULL, &small) == BREP_ERR_CAPACITY);
        check("A9. produce_linear_array (4-copy watertight + 4 adv)", ok, "32V/24F/96HE");
    }

    /* 10. brep_xform_produce_polar_array (6-copy Cayley polar array + mirror-rejection adv) */
    {
        CubeFixture cf;
        build_cube_fixture(&cf, 10, -1, 0, 12, 1, 2);
        const i64 ps[6] = { 0, 1, 1, 2, -1, -2 };
        const i64 qs[6] = { 1, 4, 2, 1,  2,  3 };
        BrepXformMat3 mats[6];
        bool ok = true;
        for (int k = 0; k < 6; k++) {
            ok = ok && (leanqbe_brep_xform_make_cayley_rot_z(ps[k], qs[k], 0, 0, 0, &mats[k]) == BREP_OK);
        }
        BrepXformVert ov[48]; BrepXformPlane op[36]; BrepXformHe oh[144];
        BrepXformShellOut out = { ov, 48, 0, op, 36, 0, oh, 144, 0, 0, 0, 0 };
        ok = ok && (leanqbe_brep_xform_produce_polar_array(&cf.sh, mats, 6ULL, &out) == BREP_OK);
        ok = ok && (out.n_verts == 48 && out.n_faces == 36 && out.n_he == 144 && out.n_edges == 72);
        ok = ok && (leanqbe_brep_xform_check_shell_watertight(out.hes, 144, 48, 36, 72) == BREP_OK);
        ok = ok && check_all_incidence(&out);
        for (u64 k = 0; k < 6 && ok; k++) {
            if (op[k * 6].instance_id != k || op[k * 6].mirror_flip != 0ULL) ok = false;
        }
        /* Reject improper det = -1 mirror inside polar array! */
        BrepXformMat3 bad_mats[2];
        bad_mats[0] = mats[0];
        leanqbe_brep_xform_make_mirror_plane(1, 0, 0, 0, &bad_mats[1]);
        ok = ok && (leanqbe_brep_xform_produce_polar_array(&cf.sh, bad_mats, 2ULL, &out) == BREP_ERR_CERT_FAIL);
        BrepXformShellOut small = { ov, 47, 0, op, 36, 0, oh, 144, 0, 0, 0, 0 };
        ok = ok && (leanqbe_brep_xform_produce_polar_array(&cf.sh, mats, 6ULL, &small) == BREP_ERR_CAPACITY);
        check("A10. produce_polar_array (6-copy Cayley + det=-1 rej)", ok, "48V/36F/144HE");
    }
}

/* ============================================================================
 * Part B: Live End-to-End C11 Runtime Tests + AP214 STEP Export for FreeCAD
 * ============================================================================ */

static void run_live_runtime_tests(const char *step_dir) {
    printf("=== Part B: Live C11 Runtime & FreeCAD STEP Verification ===\n");
    BrepCtx ctx;
    brep_ctx_init(&ctx, 0ULL);

    FILE *mf = NULL;
    int mf_cnt = 0;
    if (step_dir) {
        char mpath[512];
        snprintf(mpath, sizeof(mpath), "%s/manifest.json", step_dir);
        mf = fopen(mpath, "w");
        if (mf) fprintf(mf, "[\n");
    }

    /* Helper: build asymmetric L-prism solid (volume = 3 * 14 = 42.0) */
    BrepShell lprism;
    {
        BrepBigRat o[3], uv[3], vv[3], nm[3], tb[3], tt[3];
        for (int c = 0; c < 3; c++) {
            br_init(&o[c]); br_init(&uv[c]); br_init(&vv[c]);
            br_init(&nm[c]); br_init(&tb[c]); br_init(&tt[c]);
        }
        br_set_i64(&uv[0], 1, 1); br_set_i64(&vv[1], 1, 1); br_set_i64(&nm[2], 1, 1);
        br_set_i64(&tt[2], 3, 1);
        BrepProfSeg2D segs[6];
        for (int i = 0; i < 6; i++) brep_prof_seg_init(&segs[i]);
        brep_prof_seg_set_line_i64(&segs[0], 1, 0, 5, 0, 1ULL);
        brep_prof_seg_set_line_i64(&segs[1], 5, 0, 5, 2, 2ULL);
        brep_prof_seg_set_line_i64(&segs[2], 5, 2, 3, 2, 3ULL);
        brep_prof_seg_set_line_i64(&segs[3], 3, 2, 3, 5, 4ULL);
        brep_prof_seg_set_line_i64(&segs[4], 3, 5, 1, 5, 5ULL);
        brep_prof_seg_set_line_i64(&segs[5], 1, 5, 1, 0, 6ULL);
        BrepProfLoop2D lp; brep_prof_loop_init(&lp, BREP_PROF_LOOP_SEGMENTS, false);
        lp.n_segs = 6u; lp.segs = segs;
        u64 rc = brep_make_extrude_profile_rat(&lprism, o, uv, vv, nm, tb, tt, &lp, 1u, 10, 11, 0, 0);
        brep_prof_loop_clear(&lp);
        for (int i = 0; i < 6; i++) brep_prof_seg_clear(&segs[i]);
        for (int c = 0; c < 3; c++) {
            br_clear(&o[c]); br_clear(&uv[c]); br_clear(&vv[c]);
            br_clear(&nm[c]); br_clear(&tb[c]); br_clear(&tt[c]);
        }
        check("B0. Build asymmetric L-prism (V=42.0)", rc == BREP_OK &&
              fabs(brep_shell_exact_volume(&lprism) - 42.0) < 1e-9, "V=42.0");
    }

    /* B1. Live det = -1 diagonal mirror across x + y + z = 5 (+ mirror of mirror) */
    {
        u64 before = ctx.x64_stats.xform_prod_calls;
        BrepBigRat pt[3], n[3];
        for (int c = 0; c < 3; c++) { br_init(&pt[c]); br_init(&n[c]); br_set_i64(&n[c], 1, 1); }
        br_set_i64(&pt[0], 5, 1);
        BrepShell mir, mir2;
        u64 r1 = brep_make_mirror_plane_rat(&ctx, &mir, &lprism, pt, n, false, BREP_ARRAY_AUTO_UNION);
        u64 r2 = (r1 == BREP_OK) ? brep_make_mirror_plane_rat(&ctx, &mir2, &mir, pt, n, false, BREP_ARRAY_AUTO_UNION) : r1;
        u64 delta = ctx.x64_stats.xform_prod_calls - before;
        double v1 = (r1 == BREP_OK) ? brep_shell_exact_volume(&mir) : 0.0;
        double v2 = (r2 == BREP_OK) ? brep_shell_exact_volume(&mir2) : 0.0;
        bool ok = (r1 == BREP_OK && r2 == BREP_OK && delta > 0ULL &&
                   mir.n_sheets == 1u && mir2.n_sheets == 1u &&
                   fabs(v1 - 42.0) < 1e-9 && fabs(v2 - 42.0) < 1e-9);
        char det[128];
        snprintf(det, sizeof(det), "V1=%.1f V2=%.1f xform_calls=%llu", v1, v2, (unsigned long long)delta);
        check("B1. Live diagonal mirror x+y+z=5 + involution", ok, det);
        if (ok && mf && step_dir) {
            char sp[512]; snprintf(sp, sizeof(sp), "%s/p6_1_mirror_diag.step", step_dir);
            if (brep_export_step_ap214(&mir, sp, "P6_1_MirrorDiag") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_mirror_diag\",\"path\":\"%s\",\"expected_vol\":42.0,\"tol\":1e-6,\"expected_solids\":1}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
        }
        if (r1 == BREP_OK) brep_shell_free(&mir);
        if (r2 == BREP_OK) brep_shell_free(&mir2);
        for (int c = 0; c < 3; c++) { br_clear(&pt[c]); br_clear(&n[c]); }
    }

    /* B2. Live 4-copy linear array (disjoint) + 3-copy overlapping certified union */
    {
        u64 before = ctx.x64_stats.xform_prod_calls;
        BrepShell box, arr4, arr3;
        brep_make_box_i64(&box, 0, 0, 0, 2, 2, 2); /* V = 8 */
        BrepBigRat st4[3], st3[3];
        for (int c = 0; c < 3; c++) { br_init(&st4[c]); br_init(&st3[c]); }
        br_set_i64(&st4[0], 4, 1);
        br_set_i64(&st3[0], 1, 1);
        u64 r4 = brep_make_linear_array_rat(&ctx, &arr4, &box, 4u, st4, BREP_ARRAY_AUTO_UNION);
        u64 r3 = brep_make_linear_array_rat(&ctx, &arr3, &box, 3u, st3, BREP_ARRAY_AUTO_UNION);
        u64 delta = ctx.x64_stats.xform_prod_calls - before;
        double v4 = (r4 == BREP_OK) ? brep_shell_exact_volume(&arr4) : 0.0;
        double v3 = (r3 == BREP_OK) ? brep_shell_exact_volume(&arr3) : 0.0;
        bool ok = (r4 == BREP_OK && r3 == BREP_OK && delta > 0ULL &&
                   arr4.n_sheets == 4u && arr3.n_sheets == 1u &&
                   fabs(v4 - 32.0) < 1e-9 && fabs(v3 - 16.0) < 1e-9);
        char det[128];
        snprintf(det, sizeof(det), "4x=%.1f 3xU=%.1f xform_calls=%llu", v4, v3, (unsigned long long)delta);
        check("B2. Live linear array (4-copy + 3-copy union)", ok, det);
        if (ok && mf && step_dir) {
            char sp[512]; snprintf(sp, sizeof(sp), "%s/p6_1_lin_arr4.step", step_dir);
            if (brep_export_step_ap214(&arr4, sp, "P6_1_LinArr4") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_lin_arr4\",\"path\":\"%s\",\"expected_vol\":32.0,\"tol\":1e-6,\"expected_solids\":4}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
            snprintf(sp, sizeof(sp), "%s/p6_1_lin_arr3_union.step", step_dir);
            if (brep_export_step_ap214(&arr3, sp, "P6_1_LinArr3U") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_lin_arr3_union\",\"path\":\"%s\",\"expected_vol\":16.0,\"tol\":1e-6,\"expected_solids\":1}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
        }
        if (r4 == BREP_OK) brep_shell_free(&arr4);
        if (r3 == BREP_OK) brep_shell_free(&arr3);
        brep_shell_free(&box);
        for (int c = 0; c < 3; c++) { br_clear(&st4[c]); br_clear(&st3[c]); }
    }

    /* B3. Live 4-fold rational polar array + 6-copy Cayley polar array + 3D Quat rotation */
    {
        u64 before = ctx.x64_stats.xform_prod_calls;
        BrepShell lug, pa4, cay6, qrot;
        brep_make_box_i64(&lug, 8, -1, 0, 10, 1, 3); /* V = 12 */
        BrepBigRat ao[3], az[3];
        for (int c = 0; c < 3; c++) { br_init(&ao[c]); br_init(&az[c]); }
        br_set_i64(&az[2], 1, 1);
        u64 r4 = brep_make_polar_array_n_rat(&ctx, &pa4, &lug, ao, az, 4u, BREP_ARRAY_AUTO_UNION);
        /* 6-copy Cayley polar array with step t = 1/3 (~36.87 deg, s = 10 -> wait: 10^5=100,000 <= 2^18!) */
        u64 rc6 = brep_make_cayley_polar_array_z_rat(&ctx, &cay6, &lug, ao, 1, 3, 6u, BREP_ARRAY_AUTO_UNION);
        /* 120-deg diagonal quaternion rotation (1, 1, 1, 1) */
        u64 rq = brep_shell_rotate_cayley_quat(&ctx, &qrot, &lprism, 1, 1, 1, 1);
        u64 delta = ctx.x64_stats.xform_prod_calls - before;
        double v4 = (r4 == BREP_OK) ? brep_shell_exact_volume(&pa4) : 0.0;
        double v6 = (rc6 == BREP_OK) ? brep_shell_exact_volume(&cay6) : 0.0;
        double vq = (rq == BREP_OK) ? brep_shell_exact_volume(&qrot) : 0.0;
        bool ok = (r4 == BREP_OK && rc6 == BREP_OK && rq == BREP_OK && delta > 0ULL &&
                   pa4.n_sheets == 4u && cay6.n_sheets == 6u && qrot.n_sheets == 1u &&
                   fabs(v4 - 48.0) < 1e-9 && fabs(v6 - 72.0) < 1e-9 && fabs(vq - 42.0) < 1e-9);
        char det[128];
        snprintf(det, sizeof(det), "pa4=%.1f cay6=%.1f qrot=%.1f calls=%llu",
                 v4, v6, vq, (unsigned long long)delta);
        check("B3. Live polar4 + 6-copy Cayley polar + 3D quat rot", ok, det);
        if (ok && mf && step_dir) {
            char sp[512]; snprintf(sp, sizeof(sp), "%s/p6_1_polar4.step", step_dir);
            if (brep_export_step_ap214(&pa4, sp, "P6_1_Polar4") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_polar4\",\"path\":\"%s\",\"expected_vol\":48.0,\"tol\":1e-6,\"expected_solids\":4}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
            snprintf(sp, sizeof(sp), "%s/p6_1_cayley6.step", step_dir);
            if (brep_export_step_ap214(&cay6, sp, "P6_1_Cayley6") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_cayley6\",\"path\":\"%s\",\"expected_vol\":72.0,\"tol\":1e-6,\"expected_solids\":6}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
            snprintf(sp, sizeof(sp), "%s/p6_1_quat120.step", step_dir);
            if (brep_export_step_ap214(&qrot, sp, "P6_1_Quat120") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_quat120\",\"path\":\"%s\",\"expected_vol\":42.0,\"tol\":1e-6,\"expected_solids\":1}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
        }
        if (r4 == BREP_OK) brep_shell_free(&pa4);
        if (rc6 == BREP_OK) brep_shell_free(&cay6);
        if (rq == BREP_OK) brep_shell_free(&qrot);
        brep_shell_free(&lug);
        for (int c = 0; c < 3; c++) { br_clear(&ao[c]); br_clear(&az[c]); }
    }

    /* B4. Live telemetry check */
    {
        char sbuf[256];
        brep_x64_stats_snprint(&ctx.x64_stats, sbuf, sizeof(sbuf));
        bool ok = (ctx.x64_stats.xform_prod_calls > 0ULL && brep_xform_prod_live_calls() > 0ULL);
        check("B4. Live x64_stats.xform_prod_calls telemetry > 0", ok, sbuf);
    }

    /* B5. [P0-1] CSG DIFFERENCE pocket ([0,10]^3 \ [3,7]x[3,7]x[5,12], V=920, orient < 0 faces) */
    {
        BrepShell outer, cut, pocket;
        brep_make_box_i64(&outer, 0, 0, 0, 10, 10, 10);
        brep_make_box_i64(&cut, 3, 3, 5, 7, 7, 12);
        BrepBoolWitness wit; brep_witness_init(&wit);
        u64 brc = brep_boolean_exec(&ctx, &pocket, &wit, &outer, &cut, BREP_OP_DIFFERENCE);
        brep_witness_free(&wit);
        brep_shell_free(&outer); brep_shell_free(&cut);

        u32 n_neg = 0u;
        if (brc == BREP_OK) {
            for (u32 fi = 0; fi < pocket.n_faces; fi++) {
                if (pocket.faces[fi].orient < 0) n_neg++;
            }
        }
        double vp = (brc == BREP_OK) ? brep_shell_exact_volume(&pocket) : 0.0;

        u64 before = ctx.x64_stats.xform_prod_calls;
        BrepShell qrot, m_xform, cay4, live_m;
        memset(&qrot, 0, sizeof(qrot)); memset(&m_xform, 0, sizeof(m_xform));
        memset(&cay4, 0, sizeof(cay4)); memset(&live_m, 0, sizeof(live_m));
        u64 rq = (brc == BREP_OK)
            ? brep_shell_rotate_cayley_quat(&ctx, &qrot, &pocket, 1, 1, 1, 1) : BREP_ERR_CERT_FAIL;
        BrepXformMat3 mir_mat;
        u64 rmm = leanqbe_brep_xform_make_mirror_plane(1, 1, 1, 15, &mir_mat);
        u64 rmx = (brc == BREP_OK && rmm == BREP_OK)
            ? brep_shell_transform_verified_xform(&ctx, &m_xform, &pocket, &mir_mat)
            : BREP_ERR_CERT_FAIL;
        BrepBigRat c_off[3], mp[3], mn[3];
        for (int c = 0; c < 3; c++) { br_init(&c_off[c]); br_init(&mp[c]); br_init(&mn[c]); }
        br_set_i64(&c_off[0], -20, 1);
        br_set_i64(&mp[0], 15, 1);
        br_set_i64(&mn[0], 1, 1); br_set_i64(&mn[1], 1, 1); br_set_i64(&mn[2], 1, 1);
        u64 rc4 = (brc == BREP_OK)
            ? brep_make_cayley_polar_array_z_rat(&ctx, &cay4, &pocket, c_off, 1, 2, 4u,
                                                 BREP_ARRAY_ASSEMBLE_ONLY)
            : BREP_ERR_CERT_FAIL;
        u64 rlm = (brc == BREP_OK)
            ? brep_make_mirror_plane_rat(&ctx, &live_m, &pocket, mp, mn, false,
                                         BREP_ARRAY_ASSEMBLE_ONLY)
            : BREP_ERR_CERT_FAIL;
        u64 delta = ctx.x64_stats.xform_prod_calls - before;

        double vq = (rq == BREP_OK) ? brep_shell_exact_volume(&qrot) : 0.0;
        double vx = (rmx == BREP_OK) ? brep_shell_exact_volume(&m_xform) : 0.0;
        double v4 = (rc4 == BREP_OK) ? brep_shell_exact_volume(&cay4) : 0.0;
        double vl = (rlm == BREP_OK) ? brep_shell_exact_volume(&live_m) : 0.0;
        bool ok = (brc == BREP_OK && n_neg > 0u && fabs(vp - 920.0) < 1e-9 &&
                   rq == BREP_OK && rmx == BREP_OK && rc4 == BREP_OK && rlm == BREP_OK &&
                   delta >= 8ULL && cay4.n_sheets == 4u &&
                   fabs(vq - 920.0) < 1e-9 && fabs(vx - 920.0) < 1e-9 &&
                   fabs(v4 - 3680.0) < 1e-9 && fabs(vl - 920.0) < 1e-9);
        char det[160];
        snprintf(det, sizeof(det), "negF=%u q=%.1f mx=%.1f c4=%.1f lm=%.1f calls=%llu",
                 n_neg, vq, vx, v4, vl, (unsigned long long)delta);
        check("B5. [P0-1] CSG DIFF pocket (orient<0) quat/mir/cay4/live", ok, det);
        if (ok && mf && step_dir) {
            char sp[512];
            snprintf(sp, sizeof(sp), "%s/p6_1_csg_pocket_quat.step", step_dir);
            if (brep_export_step_ap214(&qrot, sp, "P6_1_CsgPocketQuat") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_csg_pocket_quat\",\"path\":\"%s\",\"expected_vol\":920.0,\"tol\":1e-6,\"expected_solids\":1}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
            snprintf(sp, sizeof(sp), "%s/p6_1_csg_pocket_mirror.step", step_dir);
            if (brep_export_step_ap214(&live_m, sp, "P6_1_CsgPocketMirror") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_csg_pocket_mirror\",\"path\":\"%s\",\"expected_vol\":920.0,\"tol\":1e-6,\"expected_solids\":1}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
            snprintf(sp, sizeof(sp), "%s/p6_1_csg_pocket_cayley4.step", step_dir);
            if (brep_export_step_ap214(&cay4, sp, "P6_1_CsgPocketCay4") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_csg_pocket_cayley4\",\"path\":\"%s\",\"expected_vol\":3680.0,\"tol\":1e-6,\"expected_solids\":4}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
        }
        if (rq == BREP_OK) brep_shell_free(&qrot);
        if (rmx == BREP_OK) brep_shell_free(&m_xform);
        if (rc4 == BREP_OK) brep_shell_free(&cay4);
        if (rlm == BREP_OK) brep_shell_free(&live_m);

        /* B6. [P0-1] CSG pocket + through-hole (orient < 0 cavity face WITH hole loop, V=900, chi=0) */
        BrepShell hcut, phole;
        memset(&phole, 0, sizeof(phole));
        brep_make_box_i64(&hcut, 4, 4, -2, 6, 6, 12);
        BrepBoolWitness hwit; brep_witness_init(&hwit);
        u64 hrc = (brc == BREP_OK)
            ? brep_boolean_exec(&ctx, &phole, &hwit, &pocket, &hcut, BREP_OP_DIFFERENCE)
            : BREP_ERR_CERT_FAIL;
        brep_witness_free(&hwit);
        brep_shell_free(&hcut);
        if (brc == BREP_OK) brep_shell_free(&pocket);

        u32 n_neg_hole = 0u;
        if (hrc == BREP_OK) {
            for (u32 fi = 0; fi < phole.n_faces; fi++) {
                if (phole.faces[fi].orient < 0 && phole.faces[fi].n_loops >= 2u) n_neg_hole++;
            }
        }
        double vph = (hrc == BREP_OK) ? brep_shell_exact_volume(&phole) : 0.0;

        u64 before2 = ctx.x64_stats.xform_prod_calls;
        BrepShell h_qrot, h_mx, h_cay3, h_lm;
        memset(&h_qrot, 0, sizeof(h_qrot)); memset(&h_mx, 0, sizeof(h_mx));
        memset(&h_cay3, 0, sizeof(h_cay3)); memset(&h_lm, 0, sizeof(h_lm));
        u64 hrq = (hrc == BREP_OK)
            ? brep_shell_rotate_cayley_quat(&ctx, &h_qrot, &phole, 1, 1, 1, 1) : BREP_ERR_CERT_FAIL;
        u64 hrmx = (hrc == BREP_OK && rmm == BREP_OK)
            ? brep_shell_transform_verified_xform(&ctx, &h_mx, &phole, &mir_mat)
            : BREP_ERR_CERT_FAIL;
        u64 hrc3 = (hrc == BREP_OK)
            ? brep_make_cayley_polar_array_z_rat(&ctx, &h_cay3, &phole, c_off, 1, 1, 3u,
                                                 BREP_ARRAY_ASSEMBLE_ONLY)
            : BREP_ERR_CERT_FAIL;
        u64 hrlm = (hrc == BREP_OK)
            ? brep_make_mirror_plane_rat(&ctx, &h_lm, &phole, mp, mn, false,
                                         BREP_ARRAY_ASSEMBLE_ONLY)
            : BREP_ERR_CERT_FAIL;
        u64 delta2 = ctx.x64_stats.xform_prod_calls - before2;

        double hvq = (hrq == BREP_OK) ? brep_shell_exact_volume(&h_qrot) : 0.0;
        double hvx = (hrmx == BREP_OK) ? brep_shell_exact_volume(&h_mx) : 0.0;
        double hv3 = (hrc3 == BREP_OK) ? brep_shell_exact_volume(&h_cay3) : 0.0;
        double hvl = (hrlm == BREP_OK) ? brep_shell_exact_volume(&h_lm) : 0.0;
        bool hok = (hrc == BREP_OK && n_neg_hole > 0u && fabs(vph - 900.0) < 1e-9 &&
                    hrq == BREP_OK && hrmx == BREP_OK && hrc3 == BREP_OK && hrlm == BREP_OK &&
                    delta2 >= 8ULL && h_cay3.n_sheets == 3u &&
                    h_qrot.n_sheets == 1u && h_qrot.sheets[0].euler_chi == 0 &&
                    h_lm.n_sheets == 1u && h_lm.sheets[0].euler_chi == 0 &&
                    fabs(hvq - 900.0) < 1e-9 && fabs(hvx - 900.0) < 1e-9 &&
                    fabs(hv3 - 2700.0) < 1e-9 && fabs(hvl - 900.0) < 1e-9);
        char det2[160];
        snprintf(det2, sizeof(det2), "negHoleF=%u q=%.1f mx=%.1f c3=%.1f lm=%.1f calls=%llu",
                 n_neg_hole, hvq, hvx, hv3, hvl, (unsigned long long)delta2);
        check("B6. [P0-1] CSG pocket+hole (orient<0 hole) quat/mir/cay3/lm", hok, det2);
        if (hok && mf && step_dir) {
            char sp[512];
            snprintf(sp, sizeof(sp), "%s/p6_1_csg_phole_quat.step", step_dir);
            if (brep_export_step_ap214(&h_qrot, sp, "P6_1_CsgPHoleQuat") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_csg_phole_quat\",\"path\":\"%s\",\"expected_vol\":900.0,\"tol\":1e-6,\"expected_solids\":1}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
            snprintf(sp, sizeof(sp), "%s/p6_1_csg_phole_mirror.step", step_dir);
            if (brep_export_step_ap214(&h_lm, sp, "P6_1_CsgPHoleMirror") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_csg_phole_mirror\",\"path\":\"%s\",\"expected_vol\":900.0,\"tol\":1e-6,\"expected_solids\":1}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
            snprintf(sp, sizeof(sp), "%s/p6_1_csg_phole_cayley3.step", step_dir);
            if (brep_export_step_ap214(&h_cay3, sp, "P6_1_CsgPHoleCay3") == BREP_OK) {
                fprintf(mf, "%s  {\"name\":\"p6_1_csg_phole_cayley3\",\"path\":\"%s\",\"expected_vol\":2700.0,\"tol\":1e-6,\"expected_solids\":3}\n",
                        mf_cnt++ ? ",\n" : "", sp);
            }
        }
        if (hrq == BREP_OK) brep_shell_free(&h_qrot);
        if (hrmx == BREP_OK) brep_shell_free(&h_mx);
        if (hrc3 == BREP_OK) brep_shell_free(&h_cay3);
        if (hrlm == BREP_OK) brep_shell_free(&h_lm);
        if (hrc == BREP_OK) brep_shell_free(&phole);
        for (int c = 0; c < 3; c++) { br_clear(&c_off[c]); br_clear(&mp[c]); br_clear(&mn[c]); }
    }

    if (mf) {
        fprintf(mf, "]\n");
        fclose(mf);
    }
    brep_shell_free(&lprism);
}

int main(int argc, char **argv) {
    const char *step_dir = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--step-dir") == 0 && i + 1 < argc) {
            step_dir = argv[++i];
        }
    }
    run_direct_silicon_tests();
    run_live_runtime_tests(step_dir);
    printf("\n=== verified_xform_prod_test: %d/%d PASSED ===\n", g_pass, g_pass + g_fail);
    return (g_fail == 0) ? 0 : 1;
}
