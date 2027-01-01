/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track B V2 Live Silicon E2E + mprotect(PROT_NONE) Guard-Page + Sanitizer Suite
 * (`verified_vkernel_fillet_v2_e2e_test.c`) for `NativeBRepVKernelFillet` v2.
 *
 * Linked EXCLUSIVELY against `verified_brep_vkernel_fillet_x64.o` (`0` relocations).
 * Exercises ALL 5 new Track B V2 pure-GPR exports with guard pages before and after
 * every input and output buffer:
 *   13. leanqbe_brep_vkfillet_chamfer_dihedral_plane
 *   14. leanqbe_brep_vkfillet_chamfer_cyl_countersink
 *   15. leanqbe_brep_vkfillet_blend_dihedral_cyl
 *   16. leanqbe_brep_vkfillet_blend_plane_cyl_torus
 *   17. leanqbe_brep_vkfillet_blend_corner_sphere_general
 */

#define _POSIX_C_SOURCE 200809L
#define BREP_LINK_VERIFIED_X64_VKERNEL_FILLET 1
#include "brep_vkernel_fillet_proto.h"

#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int g_pass = 0;
static int g_fail = 0;

#define V2_CHECK(cond, msg) do {                                             \
    if (cond) {                                                              \
        g_pass++;                                                            \
    } else {                                                                 \
        g_fail++;                                                            \
        fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));    \
    }                                                                        \
} while (0)

/* ============================================================================
 * 1. Guard-Page Allocator (PROT_NONE before and after exact object footprint)
 * ============================================================================ */

typedef struct {
    void  *base;
    size_t total_len;
    void  *ptr;
} GuardBuf;

static GuardBuf guard_alloc_hi(size_t nbytes) {
    long ps = sysconf(_SC_PAGESIZE);
    size_t page = (ps > 0) ? (size_t)ps : 4096u;
    size_t mid_pages = (nbytes + page - 1u) / page;
    if (mid_pages == 0u) mid_pages = 1u;
    size_t total = (mid_pages + 2u) * page;
    void *base = mmap(NULL, total, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        perror("mmap");
        exit(2);
    }
    if (mprotect(base, page, PROT_NONE) != 0 ||
        mprotect((unsigned char *)base + (mid_pages + 1u) * page, page, PROT_NONE) != 0) {
        perror("mprotect");
        exit(2);
    }
    /* Align right up against the upper PROT_NONE guard page (8-byte aligned). */
    size_t aligned = (nbytes + 7u) & ~(size_t)7u;
    void *ptr = (unsigned char *)base + (mid_pages + 1u) * page - aligned;
    GuardBuf g = { base, total, ptr };
    return g;
}

static GuardBuf guard_alloc_lo(size_t nbytes) {
    long ps = sysconf(_SC_PAGESIZE);
    size_t page = (ps > 0) ? (size_t)ps : 4096u;
    size_t mid_pages = (nbytes + page - 1u) / page;
    if (mid_pages == 0u) mid_pages = 1u;
    size_t total = (mid_pages + 2u) * page;
    void *base = mmap(NULL, total, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        perror("mmap");
        exit(2);
    }
    if (mprotect(base, page, PROT_NONE) != 0 ||
        mprotect((unsigned char *)base + (mid_pages + 1u) * page, page, PROT_NONE) != 0) {
        perror("mprotect");
        exit(2);
    }
    /* Align flush against the lower PROT_NONE guard page. */
    void *ptr = (unsigned char *)base + page;
    GuardBuf g = { base, total, ptr };
    return g;
}

static void guard_free(GuardBuf g) {
    if (g.base && g.base != MAP_FAILED) {
        (void)munmap(g.base, g.total_len);
    }
}

typedef __int128 i128;

static bool near_zero(double v, double eps) {
    return fabs(v) <= eps;
}

/* ============================================================================
 * 2. Export 13: brep_vkfillet_chamfer_dihedral_plane
 * ============================================================================ */

static void verify_chamfer_case(const char *label, const BrepVkFilletDihedralChamferIn *in_val) {
    GuardBuf gin = guard_alloc_hi(sizeof(*in_val));
    GuardBuf gout = guard_alloc_hi(sizeof(BrepVkFilletDihedralChamferOut));
    memcpy(gin.ptr, in_val, sizeof(*in_val));
    memset(gout.ptr, 0xA5, sizeof(BrepVkFilletDihedralChamferOut));

    uint64_t rc = leanqbe_brep_vkfillet_chamfer_dihedral_plane(
        (const BrepVkFilletDihedralChamferIn *)gin.ptr,
        (BrepVkFilletDihedralChamferOut *)gout.ptr);
    V2_CHECK(rc == BREP_VKFILLET_OK, label);
    if (rc == BREP_VKFILLET_OK) {
        const BrepVkFilletDihedralChamferOut *o =
            (const BrepVkFilletDihedralChamferOut *)gout.ptr;
        V2_CHECK(o->surf_kind == BREP_VKFILLET_SURF_PLANE, "chamfer surf_kind == PLANE");
        V2_CHECK(o->cert_ok == 1ULL, "chamfer cert_ok == 1");
        V2_CHECK(o->cross_sq > 0LL, "chamfer cross_sq > 0");
        V2_CHECK(o->clearance_num > 0LL, "chamfer clearance_num > 0");
        V2_CHECK(o->q_den > 0LL && o->cp_den == 2LL * o->q_den, "chamfer positive dens");

        /* Exact __int128 verification of host-plane & bevel-plane incidence! */
        i128 qd = (i128)o->q_den;
        i128 den = (i128)o->d_bevel_den;
        i128 dq1x = (i128)o->q1x - qd * (i128)in_val->p0x;
        i128 dq1y = (i128)o->q1y - qd * (i128)in_val->p0y;
        i128 dq1z = (i128)o->q1z - qd * (i128)in_val->p0z;
        i128 dq2x = (i128)o->q2x - qd * (i128)in_val->p0x;
        i128 dq2y = (i128)o->q2y - qd * (i128)in_val->p0y;
        i128 dq2z = (i128)o->q2z - qd * (i128)in_val->p0z;

        /* Trim line 1 on plane 1 & perpendicular to edge axis a */
        i128 n1_q1 = (i128)in_val->n1x * dq1x + (i128)in_val->n1y * dq1y +
                     (i128)in_val->n1z * dq1z;
        i128 a_q1  = (i128)o->ax * dq1x + (i128)o->ay * dq1y + (i128)o->az * dq1z;
        V2_CHECK(n1_q1 == 0, "chamfer Q1 on plane 1 exact");
        V2_CHECK(a_q1 == 0, "chamfer (Q1 - p0) perp a exact");

        /* Trim line 2 on plane 2 & perpendicular to edge axis a */
        i128 n2_q2 = (i128)in_val->n2x * dq2x + (i128)in_val->n2y * dq2y +
                     (i128)in_val->n2z * dq2z;
        i128 a_q2  = (i128)o->ax * dq2x + (i128)o->ay * dq2y + (i128)o->az * dq2z;
        V2_CHECK(n2_q2 == 0, "chamfer Q2 on plane 2 exact");
        V2_CHECK(a_q2 == 0, "chamfer (Q2 - p0) perp a exact");

        /* Exact signed distances d1, d2 to opposite planes */
        i128 n2_q1 = (i128)in_val->n2x * dq1x + (i128)in_val->n2y * dq1y +
                     (i128)in_val->n2z * dq1z;
        i128 exp_n2_q1 = -(i128)in_val->convex * (i128)in_val->d1_num *
                         (i128)in_val->norm_q * (i128)in_val->s2 * (i128)o->cross_sq;
        V2_CHECK(n2_q1 == exp_n2_q1, "chamfer Q1 exact distance d1 to plane 2");

        i128 n1_q2 = (i128)in_val->n1x * dq2x + (i128)in_val->n1y * dq2y +
                     (i128)in_val->n1z * dq2z;
        i128 exp_n1_q2 = -(i128)in_val->convex * (i128)in_val->d2_num *
                         (i128)in_val->norm_q * (i128)in_val->s1 * (i128)o->cross_sq;
        V2_CHECK(n1_q2 == exp_n1_q2, "chamfer Q2 exact distance d2 to plane 1");

        /* Both trim lines + midpoint lie on bevel plane, and nb perp a */
        i128 nb_q1 = (i128)o->nbx * (i128)o->q1x + (i128)o->nby * (i128)o->q1y +
                     (i128)o->nbz * (i128)o->q1z;
        i128 nb_q2 = (i128)o->nbx * (i128)o->q2x + (i128)o->nby * (i128)o->q2y +
                     (i128)o->nbz * (i128)o->q2z;
        i128 nb_cp = (i128)o->nbx * (i128)o->cpx + (i128)o->nby * (i128)o->cpy +
                     (i128)o->nbz * (i128)o->cpz;
        i128 nb_a  = (i128)o->nbx * (i128)o->ax + (i128)o->nby * (i128)o->ay +
                     (i128)o->nbz * (i128)o->az;
        V2_CHECK(den * nb_q1 == qd * (i128)o->d_bevel_num, "chamfer Q1 on bevel plane exact");
        V2_CHECK(den * nb_q2 == qd * (i128)o->d_bevel_num, "chamfer Q2 on bevel plane exact");
        V2_CHECK(den * nb_cp == (i128)o->cp_den * (i128)o->d_bevel_num, "chamfer Cp on bevel");
        V2_CHECK(nb_a == 0, "chamfer bevel normal perp edge axis");
    }
    guard_free(gin);
    guard_free(gout);
}

static void test_chamfer_dihedral_plane(void) {
    /* 1. Symmetric 90-degree chamfer */
    BrepVkFilletDihedralChamferIn c1 = {
        0, 0, 0,  1, 0, 0, 1,  0, 0, 1, 1,  1,  2, 2, 1,  1
    };
    verify_chamfer_case("chamfer_dihedral sym 90 deg", &c1);

    /* 2. Asymmetric oblique Pythagorean chamfer (3-4-5 vs 0-3-4) */
    BrepVkFilletDihedralChamferIn c2 = {
        10, -20, 30,  3, 4, 0, 5,  0, 3, 4, 5,  1,  3, 5, 2,  1
    };
    verify_chamfer_case("chamfer_dihedral asym oblique 3-4-5", &c2);

    /* 3. Exact 60-degree convex chamfer (norm_q = 2) */
    BrepVkFilletDihedralChamferIn c3 = {
        -5, 7, 11,  1, 1, 0, 1,  1, 0, 1, 1,  2,  4, 4, 3,  1
    };
    verify_chamfer_case("chamfer_dihedral exact 60 deg convex", &c3);

    /* 4. Exact 120-degree concave asymmetric chamfer (norm_q = 2) */
    BrepVkFilletDihedralChamferIn c4 = {
        100, -50, 25,  1, 1, 0, 1,  -1, 0, 1, 1,  2,  7, 3, 4,  -1
    };
    verify_chamfer_case("chamfer_dihedral exact 120 deg concave", &c4);

    /* 5. Fail-closed rejections (verify output buffer untouched!) */
    GuardBuf gout = guard_alloc_lo(sizeof(BrepVkFilletDihedralChamferOut));
    memset(gout.ptr, 0x5A, sizeof(BrepVkFilletDihedralChamferOut));
    BrepVkFilletDihedralChamferOut sentinel;
    memset(&sentinel, 0x5A, sizeof(sentinel));

    BrepVkFilletDihedralChamferIn bad_par = {
        0, 0, 0,  3, 4, 0, 5,  -3, -4, 0, 5,  1,  2, 2, 1,  1
    };
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_dihedral_plane(
                 &bad_par, (BrepVkFilletDihedralChamferOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "chamfer reject parallel planes");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "chamfer fail-closed leaves out untouched");

    BrepVkFilletDihedralChamferIn bad_d = c1;
    bad_d.d1_num = 0;
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_dihedral_plane(
                 &bad_d, (BrepVkFilletDihedralChamferOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "chamfer reject d1 == 0");

    BrepVkFilletDihedralChamferIn bad_oob = c1;
    bad_oob.p0x = 16385;
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_dihedral_plane(
                 &bad_oob, (BrepVkFilletDihedralChamferOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "chamfer reject p0 overflow");

    BrepVkFilletDihedralChamferIn bad_q0 = c1;
    bad_q0.norm_q = 0;
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_dihedral_plane(
                 &bad_q0, (BrepVkFilletDihedralChamferOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "chamfer reject norm_q == 0");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "chamfer fail-closed leaves out untouched after norm_q == 0");
    guard_free(gout);
}

/* ============================================================================
 * 3. Export 14: brep_vkfillet_chamfer_cyl_countersink (case.d3ddoc!)
 * ============================================================================ */

static void verify_countersink_case(const char *label, const BrepVkFilletFrame *fr_val,
                                    const BrepVkFilletCountersinkIn *in_val) {
    GuardBuf gfr = guard_alloc_lo(sizeof(*fr_val));
    GuardBuf gin = guard_alloc_hi(sizeof(*in_val));
    GuardBuf gout = guard_alloc_hi(sizeof(BrepVkFilletCountersinkOut));
    memcpy(gfr.ptr, fr_val, sizeof(*fr_val));
    memcpy(gin.ptr, in_val, sizeof(*in_val));
    memset(gout.ptr, 0xCC, sizeof(BrepVkFilletCountersinkOut));

    uint64_t rc = leanqbe_brep_vkfillet_chamfer_cyl_countersink(
        (const BrepVkFilletFrame *)gfr.ptr,
        (const BrepVkFilletCountersinkIn *)gin.ptr,
        (BrepVkFilletCountersinkOut *)gout.ptr);
    V2_CHECK(rc == BREP_VKFILLET_OK, label);
    if (rc == BREP_VKFILLET_OK) {
        const BrepVkFilletCountersinkOut *o = (const BrepVkFilletCountersinkOut *)gout.ptr;
        V2_CHECK(o->surf_kind == BREP_VKFILLET_SURF_CONE, "countersink surf_kind == CONE");
        V2_CHECK(o->cert_ok == 1ULL, "countersink cert_ok == 1");
        V2_CHECK(o->r1 == in_val->d_rad && o->r2 == in_val->d_ax, "countersink r1/r2");
        V2_CHECK(o->z_lo_num > 0LL && o->z_lo_num < o->z_hi_num, "countersink 0 < z_lo < z_hi");
        V2_CHECK(o->z_hi_num - o->z_lo_num == in_val->d_ax * in_val->d_rad,
                 "countersink z_hi - z_lo == d_ax");

        double sc = (double)o->frame_scale;
        double U[3] = { (double)o->ux / sc, (double)o->uy / sc, (double)o->uz / sc };
        double V[3] = { (double)o->vx / sc, (double)o->vy / sc, (double)o->vz / sc };
        double W[3] = { (double)o->wx / sc, (double)o->wy / sc, (double)o->wz / sc };
        double O0[3] = {
            (double)o->o0_x_num / (double)o->o0_den,
            (double)o->o0_y_num / (double)o->o0_den,
            (double)o->o0_z_num / (double)o->o0_den
        };
        double Ap[3] = {
            (double)o->apex_x_num / (double)o->apex_den,
            (double)o->apex_y_num / (double)o->apex_den,
            (double)o->apex_z_num / (double)o->apex_den
        };

        /* Exact __int128 input-anchor cross-checks: (O0 - C_p).W_p == 0 and (O0 - C_c) x W == 0 */
        i128 od = (i128)o->o0_den;
        i128 dpx = (i128)o->o0_x_num - od * (i128)in_val->cpx;
        i128 dpy = (i128)o->o0_y_num - od * (i128)in_val->cpy;
        i128 dpz = (i128)o->o0_z_num - od * (i128)in_val->cpz;
        V2_CHECK(dpx * (i128)in_val->wpx + dpy * (i128)in_val->wpy + dpz * (i128)in_val->wpz == 0,
                 "countersink (O0 - C_p) . W_p == 0 exact");
        i128 dcx = (i128)o->o0_x_num - od * (i128)in_val->ccx;
        i128 dcy = (i128)o->o0_y_num - od * (i128)in_val->ccy;
        i128 dcz = (i128)o->o0_z_num - od * (i128)in_val->ccz;
        V2_CHECK(dcy * (i128)fr_val->wz - dcz * (i128)fr_val->wy == 0 &&
                 dcz * (i128)fr_val->wx - dcx * (i128)fr_val->wz == 0 &&
                 dcx * (i128)fr_val->wy - dcy * (i128)fr_val->wx == 0,
                 "countersink (O0 - C_c) x W == 0 exact");

        bool all_ok = true;
        for (int k = 0; k < 32; k++) {
            double th = 2.0 * M_PI * (double)k / 32.0;
            double ct = cos(th), st = sin(th);
            /* Plane-trim circle point (radius R_plane, z = 0) */
            double r_pl = (double)o->r_plane;
            double p1[3], p2[3];
            for (int j = 0; j < 3; j++) {
                p1[j] = O0[j] + r_pl * (ct * U[j] + st * V[j]);
                p2[j] = O0[j] + (double)o->r_cyl * (ct * U[j] + st * V[j]) -
                        (double)o->plane_sgn * (double)o->r2 * W[j];
            }
            /* Check F_cone(p1) == 0 & F_cone(p2) == 0 */
            double pts[2][3] = { { p1[0], p1[1], p1[2] }, { p2[0], p2[1], p2[2] } };
            for (int m = 0; m < 2; m++) {
                double d[3] = { pts[m][0] - Ap[0], pts[m][1] - Ap[1], pts[m][2] - Ap[2] };
                double lx = d[0] * U[0] + d[1] * U[1] + d[2] * U[2];
                double ly = d[0] * V[0] + d[1] * V[1] + d[2] * V[2];
                double lz = d[0] * W[0] + d[1] * W[1] + d[2] * W[2];
                double fcone = ((double)o->r2 * (double)o->r2) * (lx * lx + ly * ly) -
                               ((double)o->r1 * (double)o->r1) * (lz * lz);
                if (!near_zero(fcone, 1e-6)) all_ok = false;
            }
        }
        V2_CHECK(all_ok, "countersink F_cone == 0 on 32+32 trim-circle samples");
    }
    guard_free(gfr);
    guard_free(gin);
    guard_free(gout);
}

static void test_chamfer_cyl_countersink(void) {
    BrepVkFilletFrame id_fr = { 1,  1, 0, 0,  0, 1, 0,  0, 0, 1 };
    /* 1. case.d3ddoc M3 circular-hole 45-degree countersink (cyl_out = -1) */
    BrepVkFilletCountersinkIn hole45 = {
        12, -8, 0,  16, -1,  0, 0, 20,  0, 0, 1,  8, 8,  42ULL
    };
    verify_countersink_case("countersink inner hole 45 deg (case.d3ddoc)", &id_fr, &hole45);

    /* 2. Inner circular-hole asymmetric 60-degree countersink */
    BrepVkFilletCountersinkIn hole_asym = {
        -5, 10, 3,  20, -1,  100, -100, -15,  0, 0, -1,  5, 3,  7ULL
    };
    verify_countersink_case("countersink inner hole asymmetric W_p=-W", &id_fr, &hole_asym);

    /* 3. Outer circular boss bevel (cyl_out = +1) */
    BrepVkFilletCountersinkIn boss = {
        0, 0, 0,  25, 1,  0, 0, 40,  0, 0, 1,  4, 6,  9ULL
    };
    verify_countersink_case("countersink outer boss", &id_fr, &boss);

    /* 4. Tilted 3D orthonormal frame (s = 3: U=(2,1,2), V=(1,2,-2), W=(-2,2,1)) */
    BrepVkFilletFrame tilt_fr = { 3,  2, 1, 2,  1, 2, -2,  -2, 2, 1 };
    BrepVkFilletCountersinkIn tilt_hole = {
        3, 6, -9,  15, -1,  -3, 12, 6,  2, -2, -1,  7, 4,  100ULL
    };
    verify_countersink_case("countersink tilted 3D orthonormal frame", &tilt_fr, &tilt_hole);

    /* 5. Fail-closed rejections */
    GuardBuf gout = guard_alloc_lo(sizeof(BrepVkFilletCountersinkOut));
    memset(gout.ptr, 0x3C, sizeof(BrepVkFilletCountersinkOut));
    BrepVkFilletCountersinkOut sentinel;
    memset(&sentinel, 0x3C, sizeof(sentinel));

    /* Outer boss with d_rad >= r_cyl */
    BrepVkFilletCountersinkIn bad_boss = boss;
    bad_boss.d_rad = 25;
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_cyl_countersink(
                 &id_fr, &bad_boss, (BrepVkFilletCountersinkOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "countersink reject outer boss d_rad >= r_cyl");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "countersink fail-closed leaves out untouched");

    /* Inner hole with r_cyl + d_rad > 16384 */
    BrepVkFilletCountersinkIn bad_hole_oob = hole45;
    bad_hole_oob.r_cyl = 16000;
    bad_hole_oob.d_rad = 500;
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_cyl_countersink(
                 &id_fr, &bad_hole_oob, (BrepVkFilletCountersinkOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "countersink reject inner hole r_cyl + d_rad > bound");

    /* Non-perpendicular & zero plane normal */
    BrepVkFilletCountersinkIn bad_perp = hole45;
    bad_perp.wpx = 1;
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_cyl_countersink(
                 &id_fr, &bad_perp, (BrepVkFilletCountersinkOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "countersink reject non-perpendicular W_p");

    BrepVkFilletCountersinkIn bad_wp0 = hole45;
    bad_wp0.wpx = 0; bad_wp0.wpy = 0; bad_wp0.wpz = 0;
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_cyl_countersink(
                 &id_fr, &bad_wp0, (BrepVkFilletCountersinkOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "countersink reject zero W_p == (0,0,0)");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "countersink fail-closed leaves out untouched after W_p == 0");

    /* Left-handed invalid frame (det = -s^3) */
    BrepVkFilletFrame bad_fr = { 1,  1, 0, 0,  0, 1, 0,  0, 0, -1 };
    V2_CHECK(leanqbe_brep_vkfillet_chamfer_cyl_countersink(
                 &bad_fr, &hole45, (BrepVkFilletCountersinkOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "countersink reject left-handed frame");
    guard_free(gout);
}

/* ============================================================================
 * 4. Export 15: brep_vkfillet_blend_dihedral_cyl (60/120 deg + general)
 * ============================================================================ */

static void verify_dihedral_cyl_case(const char *label, const BrepVkFilletDihedralCylIn *in_val) {
    GuardBuf gin = guard_alloc_hi(sizeof(*in_val));
    GuardBuf gout = guard_alloc_hi(sizeof(BrepVkFilletDihedralCylOut));
    memcpy(gin.ptr, in_val, sizeof(*in_val));
    memset(gout.ptr, 0xEE, sizeof(BrepVkFilletDihedralCylOut));

    uint64_t rc = leanqbe_brep_vkfillet_blend_dihedral_cyl(
        (const BrepVkFilletDihedralCylIn *)gin.ptr,
        (BrepVkFilletDihedralCylOut *)gout.ptr);
    V2_CHECK(rc == BREP_VKFILLET_OK, label);
    if (rc == BREP_VKFILLET_OK) {
        const BrepVkFilletDihedralCylOut *o = (const BrepVkFilletDihedralCylOut *)gout.ptr;
        V2_CHECK(o->surf_kind == BREP_VKFILLET_SURF_CYLINDER, "dcyl surf_kind == CYL");
        V2_CHECK(o->cert_ok == 1ULL && o->denom > 0LL, "dcyl cert_ok & denom > 0");
        V2_CHECK(o->r_sq == in_val->norm_q * in_val->radius * in_val->radius, "dcyl r_sq");

        /* Exact __int128 G1 tangency + incidence verification */
        i128 D = (i128)o->denom;
        i128 d1 = (i128)o->l1_denom;
        i128 d2 = (i128)o->l2_denom;
        i128 s1 = (i128)in_val->s1;
        i128 s2 = (i128)in_val->s2;

        /* L1 on plane 1, L2 on plane 2 */
        i128 p1_l1 = (i128)in_val->n1x * ((i128)o->l1x - d1 * (i128)in_val->p0x) +
                     (i128)in_val->n1y * ((i128)o->l1y - d1 * (i128)in_val->p0y) +
                     (i128)in_val->n1z * ((i128)o->l1z - d1 * (i128)in_val->p0z);
        i128 p2_l2 = (i128)in_val->n2x * ((i128)o->l2x - d2 * (i128)in_val->p0x) +
                     (i128)in_val->n2y * ((i128)o->l2y - d2 * (i128)in_val->p0y) +
                     (i128)in_val->n2z * ((i128)o->l2z - d2 * (i128)in_val->p0z);
        V2_CHECK(p1_l1 == 0, "dcyl L1 on plane 1 exact");
        V2_CHECK(p2_l2 == 0, "dcyl L2 on plane 2 exact");

        /* ||L1 - C0||^2 == r_sq and ||L2 - C0||^2 == r_sq */
        i128 rx1 = (i128)o->l1x - s1 * (i128)o->c0x;
        i128 ry1 = (i128)o->l1y - s1 * (i128)o->c0y;
        i128 rz1 = (i128)o->l1z - s1 * (i128)o->c0z;
        V2_CHECK(rx1 * rx1 + ry1 * ry1 + rz1 * rz1 == (i128)o->r_sq * d1 * d1,
                 "dcyl ||L1 - C0||^2 == r_sq exact");
        V2_CHECK(rx1 * (i128)o->ax + ry1 * (i128)o->ay + rz1 * (i128)o->az == 0,
                 "dcyl (L1 - C0) perp axis exact");
        /* (C0 - L1) . n1 == g1_dot1 */
        i128 gdot1 = -(rx1 * (i128)in_val->n1x + ry1 * (i128)in_val->n1y +
                       rz1 * (i128)in_val->n1z);
        V2_CHECK(gdot1 == (i128)o->g1_dot1 * d1, "dcyl (C0 - L1).n1 == g1_dot1 exact");

        i128 rx2 = (i128)o->l2x - s2 * (i128)o->c0x;
        i128 ry2 = (i128)o->l2y - s2 * (i128)o->c0y;
        i128 rz2 = (i128)o->l2z - s2 * (i128)o->c0z;
        V2_CHECK(rx2 * rx2 + ry2 * ry2 + rz2 * rz2 == (i128)o->r_sq * d2 * d2,
                 "dcyl ||L2 - C0||^2 == r_sq exact");
        V2_CHECK(rx2 * (i128)o->ax + ry2 * (i128)o->ay + rz2 * (i128)o->az == 0,
                 "dcyl (L2 - C0) perp axis exact");
        i128 gdot2 = -(rx2 * (i128)in_val->n2x + ry2 * (i128)in_val->n2y +
                       rz2 * (i128)in_val->n2z);
        V2_CHECK(gdot2 == (i128)o->g1_dot2 * d2, "dcyl (C0 - L2).n2 == g1_dot2 exact");
        (void)D;
    }
    guard_free(gin);
    guard_free(gout);
}

static void test_blend_dihedral_cyl(void) {
    /* 1. Exact 60-degree dihedral rolling-ball fillet (norm_q = 2, convex) */
    BrepVkFilletDihedralCylIn d60 = {
        4, -6, 8,  1, 1, 0, 1,  1, 0, 1, 1,  2,  5,  1
    };
    verify_dihedral_cyl_case("blend_dihedral_cyl exact 60 deg convex", &d60);

    /* 2. Exact 120-degree dihedral rolling-ball fillet (norm_q = 2, concave) */
    BrepVkFilletDihedralCylIn d120 = {
        -12, 3, 7,  1, 1, 0, 1,  -1, 0, 1, 1,  2,  9,  -1
    };
    verify_dihedral_cyl_case("blend_dihedral_cyl exact 120 deg concave", &d120);

    /* 3. Oblique Pythagorean dihedral (3-4-5 vs 5-12-13, norm_q = 1) */
    BrepVkFilletDihedralCylIn dob = {
        20, -15, 5,  3, 4, 0, 5,  0, 5, 12, 13,  1,  7,  1
    };
    verify_dihedral_cyl_case("blend_dihedral_cyl oblique 3-4-5 / 5-12-13", &dob);

    /* 4. Fail-closed rejections */
    GuardBuf gout = guard_alloc_lo(sizeof(BrepVkFilletDihedralCylOut));
    memset(gout.ptr, 0x77, sizeof(BrepVkFilletDihedralCylOut));
    BrepVkFilletDihedralCylOut sentinel;
    memset(&sentinel, 0x77, sizeof(sentinel));

    BrepVkFilletDihedralCylIn bad_par = d60;
    bad_par.n2x = 1; bad_par.n2y = 1; bad_par.n2z = 0;
    V2_CHECK(leanqbe_brep_vkfillet_blend_dihedral_cyl(
                 &bad_par, (BrepVkFilletDihedralCylOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "dcyl reject parallel planes");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "dcyl fail-closed leaves out untouched");

    BrepVkFilletDihedralCylIn bad_q = d60;
    bad_q.norm_q = 3;
    V2_CHECK(leanqbe_brep_vkfillet_blend_dihedral_cyl(
                 &bad_q, (BrepVkFilletDihedralCylOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "dcyl reject mismatched norm_q");

    BrepVkFilletDihedralCylIn bad_q0 = d60;
    bad_q0.norm_q = 0;
    V2_CHECK(leanqbe_brep_vkfillet_blend_dihedral_cyl(
                 &bad_q0, (BrepVkFilletDihedralCylOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "dcyl reject norm_q == 0");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "dcyl fail-closed leaves out untouched after norm_q == 0");
    guard_free(gout);
}

/* ============================================================================
 * 5. Export 16: brep_vkfillet_blend_plane_cyl_torus
 * ============================================================================ */

static void verify_torus_case(const char *label, const BrepVkFilletFrame *fr_val,
                              const BrepVkFilletPlaneCylTorusIn *in_val) {
    GuardBuf gfr = guard_alloc_hi(sizeof(*fr_val));
    GuardBuf gin = guard_alloc_lo(sizeof(*in_val));
    GuardBuf gout = guard_alloc_hi(sizeof(BrepVkFilletPlaneCylTorusOut));
    memcpy(gfr.ptr, fr_val, sizeof(*fr_val));
    memcpy(gin.ptr, in_val, sizeof(*in_val));
    memset(gout.ptr, 0xBB, sizeof(BrepVkFilletPlaneCylTorusOut));

    uint64_t rc = leanqbe_brep_vkfillet_blend_plane_cyl_torus(
        (const BrepVkFilletFrame *)gfr.ptr,
        (const BrepVkFilletPlaneCylTorusIn *)gin.ptr,
        (BrepVkFilletPlaneCylTorusOut *)gout.ptr);
    V2_CHECK(rc == BREP_VKFILLET_OK, label);
    if (rc == BREP_VKFILLET_OK) {
        const BrepVkFilletPlaneCylTorusOut *o =
            (const BrepVkFilletPlaneCylTorusOut *)gout.ptr;
        V2_CHECK(o->surf_kind == BREP_VKFILLET_SURF_TORUS, "torus surf_kind == TORUS");
        V2_CHECK(o->non_spindle == 1ULL && o->cert_ok == 1ULL, "torus non_spindle & cert_ok");
        V2_CHECK(o->r_min > 0LL && o->r_maj > o->r_min, "torus 0 < r_min < r_maj");

        double sc = (double)o->frame_scale;
        double U[3] = { (double)o->ux / sc, (double)o->uy / sc, (double)o->uz / sc };
        double V[3] = { (double)o->vx / sc, (double)o->vy / sc, (double)o->vz / sc };
        double W[3] = { (double)o->wx / sc, (double)o->wy / sc, (double)o->wz / sc };
        double O0[3] = {
            (double)o->o0_x_num / (double)o->ctor_den,
            (double)o->o0_y_num / (double)o->ctor_den,
            (double)o->o0_z_num / (double)o->ctor_den
        };
        double Ct[3] = {
            (double)o->ctor_x_num / (double)o->ctor_den,
            (double)o->ctor_y_num / (double)o->ctor_den,
            (double)o->ctor_z_num / (double)o->ctor_den
        };

        /* Exact __int128 input-anchor cross-checks: (O0 - C_p).W_p == 0 and (O0 - C_c) x W == 0 */
        i128 cd = (i128)o->ctor_den;
        i128 dpx = (i128)o->o0_x_num - cd * (i128)in_val->cpx;
        i128 dpy = (i128)o->o0_y_num - cd * (i128)in_val->cpy;
        i128 dpz = (i128)o->o0_z_num - cd * (i128)in_val->cpz;
        V2_CHECK(dpx * (i128)in_val->wpx + dpy * (i128)in_val->wpy + dpz * (i128)in_val->wpz == 0,
                 "torus (O0 - C_p) . W_p == 0 exact");
        i128 dcx = (i128)o->o0_x_num - cd * (i128)in_val->ccx;
        i128 dcy = (i128)o->o0_y_num - cd * (i128)in_val->ccy;
        i128 dcz = (i128)o->o0_z_num - cd * (i128)in_val->ccz;
        V2_CHECK(dcy * (i128)fr_val->wz - dcz * (i128)fr_val->wy == 0 &&
                 dcz * (i128)fr_val->wx - dcx * (i128)fr_val->wz == 0 &&
                 dcx * (i128)fr_val->wy - dcy * (i128)fr_val->wx == 0,
                 "torus (O0 - C_c) x W == 0 exact");
        double R = (double)o->r_maj;
        double r = (double)o->r_min;
        double cvx = (double)o->orient;

        bool rings_ok = true;
        for (int k = 0; k < 32; k++) {
            double th = 2.0 * M_PI * (double)k / 32.0;
            double ct = cos(th), st = sin(th);
            /* Ring 1 (plane ring) & Ring 2 (cyl ring) */
            double p1[3], p2[3];
            for (int j = 0; j < 3; j++) {
                p1[j] = O0[j] + R * (ct * U[j] + st * V[j]);
                p2[j] = Ct[j] + (double)o->r_cyl * (ct * U[j] + st * V[j]);
            }
            /* Evaluate F_torus & grad F_torus at p1 */
            {
                double d[3] = { p1[0] - Ct[0], p1[1] - Ct[1], p1[2] - Ct[2] };
                double lx = d[0] * U[0] + d[1] * U[1] + d[2] * U[2];
                double ly = d[0] * V[0] + d[1] * V[1] + d[2] * V[2];
                double lz = d[0] * W[0] + d[1] * W[1] + d[2] * W[2];
                double rho2 = lx * lx + ly * ly;
                double S = rho2 + lz * lz + R * R - r * r;
                double F = S * S - 4.0 * R * R * rho2;
                if (!near_zero(F, 1e-4)) rings_ok = false;
                double cRad = 4.0 * (S - 2.0 * R * R);
                double cAx = 4.0 * lz * S;
                double exp_k = 8.0 * r * R * R * (double)o->plane_sgn;
                for (int j = 0; j < 3; j++) {
                    double gj = cvx * (cRad * (lx * U[j] + ly * V[j]) + cAx * W[j]);
                    if (!near_zero(gj - exp_k * W[j], 1e-4)) rings_ok = false;
                }
            }
            /* Evaluate F_torus & grad F_torus at p2 */
            {
                double d[3] = { p2[0] - Ct[0], p2[1] - Ct[1], p2[2] - Ct[2] };
                double lx = d[0] * U[0] + d[1] * U[1] + d[2] * U[2];
                double ly = d[0] * V[0] + d[1] * V[1] + d[2] * V[2];
                double lz = d[0] * W[0] + d[1] * W[1] + d[2] * W[2];
                double rho2 = lx * lx + ly * ly;
                double S = rho2 + lz * lz + R * R - r * r;
                double F = S * S - 4.0 * R * R * rho2;
                if (!near_zero(F, 1e-4)) rings_ok = false;
                double cRad = 4.0 * (S - 2.0 * R * R);
                double cAx = 4.0 * lz * S;
                double exp_k = 8.0 * r * R * (double)o->cyl_out;
                for (int j = 0; j < 3; j++) {
                    double radj = lx * U[j] + ly * V[j];
                    double gj = cvx * (cRad * radj + cAx * W[j]);
                    if (!near_zero(gj - exp_k * radj, 1e-4)) rings_ok = false;
                }
            }
        }
        V2_CHECK(rings_ok, "torus F_tor==0 & G1 grad match on 32+32 ring samples");
    }
    guard_free(gfr);
    guard_free(gin);
    guard_free(gout);
}

static void test_blend_plane_cyl_torus(void) {
    BrepVkFilletFrame id_fr = { 1,  1, 0, 0,  0, 1, 0,  0, 0, 1 };
    /* 1. Outer boss convex round (r_cyl=30, r=6 -> R_maj=24) */
    BrepVkFilletPlaneCylTorusIn t_boss = {
        5, -7, 0,  30, 1,  0, 0, 20,  0, 0, 1,  6, 1, 0
    };
    verify_torus_case("torus outer boss convex round", &id_fr, &t_boss);

    /* 2. Inner hole convex round (r_cyl=20, r=5 -> R_maj=25) */
    BrepVkFilletPlaneCylTorusIn t_hole = {
        -4, 9, 2,  20, -1,  0, 0, 15,  0, 0, 1,  5, 1, 0
    };
    verify_torus_case("torus inner hole convex round", &id_fr, &t_hole);

    /* 3. Outer boss concave base fillet (r_cyl=20, r=5 -> R_maj=25) */
    BrepVkFilletPlaneCylTorusIn t_conc = {
        0, 0, 0,  20, 1,  0, 0, 0,  0, 0, 1,  5, -1, 0
    };
    verify_torus_case("torus outer boss concave base fillet", &id_fr, &t_conc);

    /* 4. Inner hole concave fillet (4th sign combo: cyl_out=-1, convex=-1 -> R_maj=15 > r=5) */
    BrepVkFilletPlaneCylTorusIn t_hole_conc = {
        2, -3, 1,  20, -1,  0, 0, 10,  0, 0, 1,  5, -1, 0
    };
    verify_torus_case("torus inner hole concave fillet (cyl_out=-1, convex=-1)",
                      &id_fr, &t_hole_conc);

    /* 5. Tilted 3D orthonormal frame (s = 3) with W_p = -W */
    BrepVkFilletFrame tilt_fr = { 3,  2, 1, 2,  1, 2, -2,  -2, 2, 1 };
    BrepVkFilletPlaneCylTorusIn t_tilt = {
        6, -3, 9,  24, 1,  -6, 9, 3,  2, -2, -1,  4, 1, 0
    };
    verify_torus_case("torus tilted 3D orthonormal frame", &tilt_fr, &t_tilt);

    /* 6. Fail-closed rejections (spindle torus, non-perp, zero W_p, bad frame) */
    GuardBuf gout = guard_alloc_lo(sizeof(BrepVkFilletPlaneCylTorusOut));
    memset(gout.ptr, 0x99, sizeof(BrepVkFilletPlaneCylTorusOut));
    BrepVkFilletPlaneCylTorusOut sentinel;
    memset(&sentinel, 0x99, sizeof(sentinel));

    BrepVkFilletPlaneCylTorusIn bad_spindle = t_boss;
    bad_spindle.radius = 15; /* r_maj = 30 - 15 = 15 <= r = 15 (spindle!) */
    V2_CHECK(leanqbe_brep_vkfillet_blend_plane_cyl_torus(
                 &id_fr, &bad_spindle, (BrepVkFilletPlaneCylTorusOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "torus reject spindle r_maj <= r");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "torus fail-closed leaves out untouched");

    BrepVkFilletPlaneCylTorusIn bad_perp = t_boss;
    bad_perp.wpy = 1;
    V2_CHECK(leanqbe_brep_vkfillet_blend_plane_cyl_torus(
                 &id_fr, &bad_perp, (BrepVkFilletPlaneCylTorusOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "torus reject non-perpendicular W_p");

    BrepVkFilletPlaneCylTorusIn bad_wp0 = t_boss;
    bad_wp0.wpx = 0; bad_wp0.wpy = 0; bad_wp0.wpz = 0;
    V2_CHECK(leanqbe_brep_vkfillet_blend_plane_cyl_torus(
                 &id_fr, &bad_wp0, (BrepVkFilletPlaneCylTorusOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "torus reject zero W_p == (0,0,0)");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "torus fail-closed leaves out untouched after W_p == 0");
    guard_free(gout);
}

/* ============================================================================
 * 6. Export 17: brep_vkfillet_blend_corner_sphere_general
 * ============================================================================ */

static void verify_corner_sphere_case(const char *label,
                                      const BrepVkFilletCornerSphereIn *in_val) {
    GuardBuf gin = guard_alloc_hi(sizeof(*in_val));
    GuardBuf gout = guard_alloc_hi(sizeof(BrepVkFilletCornerSphereOut));
    memcpy(gin.ptr, in_val, sizeof(*in_val));
    memset(gout.ptr, 0xDD, sizeof(BrepVkFilletCornerSphereOut));

    uint64_t rc = leanqbe_brep_vkfillet_blend_corner_sphere_general(
        (const BrepVkFilletCornerSphereIn *)gin.ptr,
        (BrepVkFilletCornerSphereOut *)gout.ptr);
    V2_CHECK(rc == BREP_VKFILLET_OK, label);
    if (rc == BREP_VKFILLET_OK) {
        const BrepVkFilletCornerSphereOut *o = (const BrepVkFilletCornerSphereOut *)gout.ptr;
        V2_CHECK(o->surf_kind == BREP_VKFILLET_SURF_SPHERE, "csph surf_kind == SPHERE");
        V2_CHECK(o->cert_ok == 1ULL && o->denom > 0LL, "csph cert_ok & denom > 0");
        V2_CHECK(o->det_raw != 0LL, "csph det_raw != 0");
        V2_CHECK(o->r_sq == in_val->norm_q * in_val->radius * in_val->radius, "csph r_sq");

        /* Check all 3 contacts via exact __int128 arithmetic */
        int64_t ns[3][4] = {
            { in_val->n1x, in_val->n1y, in_val->n1z, in_val->s1 },
            { in_val->n2x, in_val->n2y, in_val->n2z, in_val->s2 },
            { in_val->n3x, in_val->n3y, in_val->n3z, in_val->s3 }
        };
        int64_t ps[3][4] = {
            { o->p1x, o->p1y, o->p1z, o->p1_denom },
            { o->p2x, o->p2y, o->p2z, o->p2_denom },
            { o->p3x, o->p3y, o->p3z, o->p3_denom }
        };
        for (int i = 0; i < 3; i++) {
            i128 pi_d = (i128)ps[i][3];
            i128 si = (i128)ns[i][3];
            /* Contact point on plane i */
            i128 on_pl = (i128)ns[i][0] * ((i128)ps[i][0] - pi_d * (i128)in_val->p0x) +
                         (i128)ns[i][1] * ((i128)ps[i][1] - pi_d * (i128)in_val->p0y) +
                         (i128)ns[i][2] * ((i128)ps[i][2] - pi_d * (i128)in_val->p0z);
            V2_CHECK(on_pl == 0, "csph contact P_i on plane i exact");
            /* ||P_i - C||^2 == r_sq */
            i128 rx = (i128)ps[i][0] - si * (i128)o->cx;
            i128 ry = (i128)ps[i][1] - si * (i128)o->cy;
            i128 rz = (i128)ps[i][2] - si * (i128)o->cz;
            V2_CHECK(rx * rx + ry * ry + rz * rz == (i128)o->r_sq * pi_d * pi_d,
                     "csph ||P_i - C||^2 == r_sq exact");
        }

        /* Cross-check seam with adjacent dihedral cylinder (1, 2): C lies on cylinder spine! */
        BrepVkFilletDihedralCylIn pair12 = {
            in_val->p0x, in_val->p0y, in_val->p0z,
            in_val->n1x, in_val->n1y, in_val->n1z, in_val->s1,
            in_val->n2x, in_val->n2y, in_val->n2z, in_val->s2,
            in_val->norm_q, in_val->radius, in_val->convex
        };
        BrepVkFilletDihedralCylOut cyl12;
        uint64_t rc12 = leanqbe_brep_vkfillet_blend_dihedral_cyl(&pair12, &cyl12);
        V2_CHECK(rc12 == BREP_VKFILLET_OK, "csph adjacent cyl12 valid");
        if (rc12 == BREP_VKFILLET_OK) {
            /* (C_sph - C0_cyl) x a_cyl == 0! */
            i128 dcx = (i128)cyl12.denom * (i128)o->cx - (i128)o->denom * (i128)cyl12.c0x;
            i128 dcy = (i128)cyl12.denom * (i128)o->cy - (i128)o->denom * (i128)cyl12.c0y;
            i128 dcz = (i128)cyl12.denom * (i128)o->cz - (i128)o->denom * (i128)cyl12.c0z;
            i128 crx = dcy * (i128)cyl12.az - dcz * (i128)cyl12.ay;
            i128 cry = dcz * (i128)cyl12.ax - dcx * (i128)cyl12.az;
            i128 crz = dcx * (i128)cyl12.ay - dcy * (i128)cyl12.ax;
            V2_CHECK(crx == 0 && cry == 0 && crz == 0,
                     "csph center lies exactly on adjacent cyl12 spine");
        }
    }
    guard_free(gin);
    guard_free(gout);
}

static void test_blend_corner_sphere_general(void) {
    /* 1. Orthogonal corner */
    BrepVkFilletCornerSphereIn s_orth = {
        10, 20, 30,  1, 0, 0, 1,  0, 1, 0, 1,  0, 0, 1, 1,  1,  4,  1
    };
    verify_corner_sphere_case("corner_sphere orthogonal", &s_orth);

    /* 2. Oblique Pythagorean trihedral corner */
    BrepVkFilletCornerSphereIn s_ob = {
        -5, 12, 7,  1, 0, 0, 1,  3, 4, 0, 5,  0, 3, 4, 5,  1,  6,  1
    };
    verify_corner_sphere_case("corner_sphere oblique Pythagorean", &s_ob);

    /* 3. Exact 60-degree norm_q=2 trihedral corner with det = -2 < 0 (tests det < 0 branch!) */
    BrepVkFilletCornerSphereIn s_60neg = {
        3, -4, 5,  1, 1, 0, 1,  1, 0, 1, 1,  0, 1, 1, 1,  2,  5,  -1
    };
    verify_corner_sphere_case("corner_sphere 60-deg norm_q=2 det<0 concave", &s_60neg);
    {
        BrepVkFilletCornerSphereOut neg_out;
        V2_CHECK(leanqbe_brep_vkfillet_blend_corner_sphere_general(&s_60neg, &neg_out) ==
                     BREP_VKFILLET_OK,
                 "csph det<0 direct call OK");
        V2_CHECK(neg_out.det_raw == -2LL && neg_out.denom == 2LL,
                 "csph exercises det_raw == -2 < 0 and denom == 2");
    }

    /* 4. Fail-closed rejections (coplanar det == 0, radius == 0, norm_q == 0) */
    GuardBuf gout = guard_alloc_lo(sizeof(BrepVkFilletCornerSphereOut));
    memset(gout.ptr, 0x24, sizeof(BrepVkFilletCornerSphereOut));
    BrepVkFilletCornerSphereOut sentinel;
    memset(&sentinel, 0x24, sizeof(sentinel));

    BrepVkFilletCornerSphereIn bad_copl = {
        0, 0, 0,  1, 0, 0, 1,  0, 1, 0, 1,  3, 4, 0, 5,  1,  4,  1
    };
    V2_CHECK(leanqbe_brep_vkfillet_blend_corner_sphere_general(
                 &bad_copl, (BrepVkFilletCornerSphereOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "csph reject coplanar det == 0");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "csph fail-closed leaves out untouched");

    BrepVkFilletCornerSphereIn bad_r = s_orth;
    bad_r.radius = 0;
    V2_CHECK(leanqbe_brep_vkfillet_blend_corner_sphere_general(
                 &bad_r, (BrepVkFilletCornerSphereOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "csph reject radius == 0");

    BrepVkFilletCornerSphereIn bad_q0 = s_orth;
    bad_q0.norm_q = 0;
    V2_CHECK(leanqbe_brep_vkfillet_blend_corner_sphere_general(
                 &bad_q0, (BrepVkFilletCornerSphereOut *)gout.ptr) ==
                 BREP_VKFILLET_ERR_DEGENERATE,
             "csph reject norm_q == 0");
    V2_CHECK(memcmp(gout.ptr, &sentinel, sizeof(sentinel)) == 0,
             "csph fail-closed leaves out untouched after norm_q == 0");
    guard_free(gout);
}

int main(void) {
    printf("=== Track B V2 Verified Curved Fillet/Chamfer/Countersink Live Silicon E2E ===\n");
    test_chamfer_dihedral_plane();
    test_chamfer_cyl_countersink();
    test_blend_dihedral_cyl();
    test_blend_plane_cyl_torus();
    test_blend_corner_sphere_general();
    printf("Summary: %d passed, %d failed\n", g_pass, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
