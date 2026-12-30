/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Track D live-silicon x86-64 E2E test suite for `NativeBRepVKernelHlr` v2
 * curved analytic silhouettes & exact 128-bit ray-quadric/surface occlusion
 * (0 externs, 0 relocations, 0 floats, with mprotect(PROT_NONE) guard pages).
 *
 * Build modes:
 *   1. Strong-link -O3:
 *        cc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64_VKERNEL_HLR \
 *           -I runtime test/verified_vkernel_hlr_v2_e2e_test.c verified_brep_vkernel_hlr_x64.o
 *   2. ASan + UBSan + LSan + guard pages:
 *        cc -std=c11 -O1 -g -fsanitize=address,undefined,leak -Wall -Wextra -Werror \
 *           -DBREP_LINK_VERIFIED_X64_VKERNEL_HLR -I runtime \
 *           test/verified_vkernel_hlr_v2_e2e_test.c verified_brep_vkernel_hlr_x64.o
 */
#define _POSIX_C_SOURCE 200809L
#include "brep_vkernel_hlr_proto.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static int g_checks = 0;
static int g_failures = 0;

#define CHECK(cond, msg)                                                                  \
    do {                                                                                  \
        g_checks++;                                                                       \
        if (!(cond)) {                                                                    \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));             \
            g_failures++;                                                                 \
        }                                                                                 \
    } while (0)

typedef struct {
    void  *base;
    size_t total_len;
    void  *ptr;
} GuardBuf;

static GuardBuf guard_alloc_right(size_t nbytes) {
    long ps = sysconf(_SC_PAGESIZE);
    size_t page = (ps > 0) ? (size_t)ps : 4096U;
    size_t data_pages = (nbytes + page - 1U) / page;
    if (data_pages == 0U) data_pages = 1U;
    size_t total = (data_pages + 2U) * page;
    void *mem = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) {
        fprintf(stderr, "mmap failed\n");
        exit(2);
    }
    if (mprotect(mem, page, PROT_NONE) != 0 ||
        mprotect((char *)mem + (data_pages + 1U) * page, page, PROT_NONE) != 0) {
        fprintf(stderr, "mprotect failed\n");
        exit(2);
    }
    size_t align_bytes = (nbytes + 7U) & ~(size_t)7U;
    char *end = (char *)mem + (data_pages + 1U) * page;
    GuardBuf g;
    g.base = mem;
    g.total_len = total;
    g.ptr = end - align_bytes;
    memset(g.ptr, 0, nbytes);
    return g;
}

static void guard_free(GuardBuf g) {
    if (g.base != NULL) munmap(g.base, g.total_len);
}

static BrepVkHlrSurf make_unit_surf(uint32_t kind, int64_t cx, int64_t cy, int64_t cz,
                                    int64_t r1, int64_t r2) {
    BrepVkHlrSurf s;
    memset(&s, 0, sizeof(s));
    s.surf_id = 1;
    s.kind = kind;
    s.frame_scale = 1;
    s.cx = cx; s.cy = cy; s.cz = cz;
    s.ux = 1; s.uy = 0; s.uz = 0;
    s.vx = 0; s.vy = 1; s.vz = 0;
    s.wx = 0; s.wy = 0; s.wz = 1;
    s.r1 = r1; s.r2 = r2;
    return s;
}

static void test_curved_silhouettes(void) {
    GuardBuf g_d = guard_alloc_right(sizeof(BrepVkHlrPt3));
    GuardBuf g_s = guard_alloc_right(sizeof(BrepVkHlrSurf));
    GuardBuf g_o = guard_alloc_right(sizeof(BrepVkHlrCurvedSilhOut));
    BrepVkHlrPt3 *d = (BrepVkHlrPt3 *)g_d.ptr;
    BrepVkHlrSurf *s = (BrepVkHlrSurf *)g_s.ptr;
    BrepVkHlrCurvedSilhOut *out = (BrepVkHlrCurvedSilhOut *)g_o.ptr;

    /* 1. Cylinder side-on -> 2 generators, g = W x d orthogonal to both d and W */
    *s = make_unit_surf(BREP_VKHLR_SURF_CYLINDER, 0, 0, 0, 10, 0);
    *d = (BrepVkHlrPt3){3, 4, 0, 0};
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_OK,
          "cylinder side-on silh ok");
    CHECK(out->silh_kind == BREP_VKHLR_SILH_CYL_LINES && out->n_gen == 2,
          "cylinder side-on has 2 generators");
    CHECK(out->gx * d->x + out->gy * d->y + out->gz * d->z == 0 &&
          out->gx * s->wx + out->gy * s->wy + out->gz * s->wz == 0,
          "cylinder silhouette cross vector orthogonal to d and W");

    /* 2. Cylinder end-on (d || W) -> 0 generators */
    *d = (BrepVkHlrPt3){0, 0, 5, 0};
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_OK,
          "cylinder end-on silh ok");
    CHECK(out->silh_kind == BREP_VKHLR_SILH_END_ON && out->n_gen == 0,
          "cylinder end-on has 0 generators");

    /* 3. Cone (half-angle tan(alpha)=3/4): side view -> 2 gens, grazing -> 1, inside -> 0 */
    *s = make_unit_surf(BREP_VKHLR_SURF_CONE, 0, 0, 0, 3, 4);
    *d = (BrepVkHlrPt3){10, 0, 1, 0};
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_OK, "cone 2-gen ok");
    CHECK(out->silh_kind == BREP_VKHLR_SILH_CONE_LINES && out->n_gen == 2, "cone 2 generators");

    *d = (BrepVkHlrPt3){3, 0, 4, 0}; /* r1^2*dw^2 = 9*16 == r2^2*rho_sq = 16*9 */
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_OK, "cone grazing ok");
    CHECK(out->n_gen == 1, "cone grazing view has 1 generator");

    *d = (BrepVkHlrPt3){1, 0, 10, 0};
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_OK, "cone inside ok");
    CHECK(out->n_gen == 0, "cone interior view has 0 generators");

    /* 4. Sphere -> great circle in plane dot(p - C, d_view) = 0 with radius R */
    *s = make_unit_surf(BREP_VKHLR_SURF_SPHERE, 5, -2, 7, 12, 0);
    *d = (BrepVkHlrPt3){1, 2, 3, 0};
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_OK, "sphere silh ok");
    CHECK(out->silh_kind == BREP_VKHLR_SILH_SPHERE_CIRCLE && out->n_gen == 1 &&
          out->r_outer == 12 && out->plane_nx == 1 && out->plane_ny == 2 && out->plane_nz == 3,
          "sphere great circle plane & radius exact");

    /* 5. Torus (R=20, r=5): axial & general views */
    *s = make_unit_surf(BREP_VKHLR_SURF_TORUS, 0, 0, 0, 20, 5);
    *d = (BrepVkHlrPt3){0, 0, 1, 0};
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_OK, "torus axial ok");
    CHECK(out->silh_kind == BREP_VKHLR_SILH_TORUS_AXIAL &&
          out->r_outer == 25 && out->r_inner == 15 && out->n_gen == 2,
          "torus axial outer=R+r=25, inner=R-r=15");

    *d = (BrepVkHlrPt3){1, 0, 0, 0};
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_OK, "torus general ok");
    CHECK(out->silh_kind == BREP_VKHLR_SILH_TORUS_GENERAL &&
          out->r_outer == 25 && out->r_inner == 15,
          "torus general outer/inner bounds exact");

    /* 6. Negative: plane has no curved silhouette -> BREP_VKHLR_ERR_CERT_FAIL (6) */
    *s = make_unit_surf(BREP_VKHLR_SURF_PLANE, 0, 0, 0, 0, 0);
    CHECK(leanqbe_brep_vkhlr_curved_silhouette(d, s, out) == BREP_VKHLR_ERR_CERT_FAIL,
          "plane must be rejected by curved_silhouette");

    guard_free(g_d);
    guard_free(g_s);
    guard_free(g_o);
}

static void test_ray_quadric_occlude(void) {
    GuardBuf g_r = guard_alloc_right(sizeof(BrepVkHlrRayOccIn));
    GuardBuf g_s = guard_alloc_right(sizeof(BrepVkHlrSurf));
    GuardBuf g_o = guard_alloc_right(sizeof(BrepVkHlrRayOccOut));
    BrepVkHlrRayOccIn *r = (BrepVkHlrRayOccIn *)g_r.ptr;
    BrepVkHlrSurf *s = (BrepVkHlrSurf *)g_s.ptr;
    BrepVkHlrRayOccOut *out = (BrepVkHlrRayOccOut *)g_o.ptr;

    /* 1. Plane z = 0: ray from (0,0,10) dir (0,0,-1) hits at t=10 */
    *s = make_unit_surf(BREP_VKHLR_SURF_PLANE, 0, 0, 0, 0, 0);
    *r = (BrepVkHlrRayOccIn){0, 0, 10, 0, 0, -1, 15, 1, 0, 0, 0, 0};
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "plane hit ok");
    CHECK(out->occluded == 1 && out->n_roots == 1, "plane hit strictly in front of t=15");
    r->t_num = 10; /* strictly < t_target required => t=10 is NOT strictly in front */
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "plane eq ok");
    CHECK(out->occluded == 0, "plane hit at t == t_target is NOT occluding");

    /* 2. Cylinder R=5 around Z: hit (t=5,15), miss (y=6), axial slab clip */
    *s = make_unit_surf(BREP_VKHLR_SURF_CYLINDER, 0, 0, 0, 5, 0);
    *r = (BrepVkHlrRayOccIn){-10, 0, 0, 1, 0, 0, 20, 1, 1, -5, 5, 0};
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "cyl hit ok");
    CHECK(out->occluded == 1 && out->n_roots == 2 && out->disc_neg == 0,
          "cylinder pierced twice inside slab");

    r->oy = 6; /* misses cylinder: discriminant < 0 */
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "cyl miss ok");
    CHECK(out->occluded == 0 && out->disc_neg == 1 && out->n_roots == 0,
          "cylinder miss has disc_neg=1");

    r->oy = 0; r->oz = 8; /* outside axial slab [-5, 5] */
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "cyl slab out ok");
    CHECK(out->occluded == 0, "cylinder ray above axial slab does not occlude");

    /* 3. Cone (r1=1, r2=1 => x^2+y^2 = z^2), slab [1, 10] */
    *s = make_unit_surf(BREP_VKHLR_SURF_CONE, 0, 0, 0, 1, 1);
    *r = (BrepVkHlrRayOccIn){-10, 0, 5, 1, 0, 0, 20, 1, 1, 1, 10, 0};
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "cone hit ok");
    CHECK(out->occluded == 1 && out->n_roots == 2, "cone hit at t=5 and t=15");

    /* 4. Sphere R=10: hit, tangent (double root), behind origin, beyond target */
    *s = make_unit_surf(BREP_VKHLR_SURF_SPHERE, 0, 0, 0, 10, 0);
    *r = (BrepVkHlrRayOccIn){-20, 0, 0, 1, 0, 0, 15, 1, 0, 0, 0, 0};
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "sph 1-root ok");
    CHECK(out->occluded == 1 && out->n_roots == 1, "sphere front hit at t=10 < 15");

    r->oy = 10; r->t_num = 30; /* tangent at t=20 */
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "sph tangent ok");
    CHECK(out->occluded == 1 && out->n_roots == 1 && out->disc_neg == 0,
          "sphere tangent double root detected exactly");

    r->oy = 0; r->dx = -1; /* pointing away from sphere */
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "sph behind ok");
    CHECK(out->occluded == 0 && out->n_roots == 0, "sphere behind ray origin does not occlude");

    /* 5. Torus (R=20, r=5): bounding-cylinder miss vs equatorial hit vs hole pass-through */
    *s = make_unit_surf(BREP_VKHLR_SURF_TORUS, 0, 0, 0, 20, 5);
    *r = (BrepVkHlrRayOccIn){0, 0, 10, 0, 0, -1, 20, 1, 0, 0, 0, 0}; /* through center hole */
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "torus hole ok");
    CHECK(out->occluded == 0, "ray through torus center hole must not occlude");

    *r = (BrepVkHlrRayOccIn){20, 0, 10, 0, 0, -1, 20, 1, 0, 0, 0, 0}; /* hits tube at (20,0,0) */
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "torus hit ok");
    CHECK(out->occluded == 1 && out->n_roots == 1, "ray hitting torus tube at z=0 must occlude");

    *r = (BrepVkHlrRayOccIn){30, 0, 10, 0, 0, -1, 20, 1, 0, 0, 0, 0}; /* outside R+r=25 */
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_OK, "torus miss ok");
    CHECK(out->occluded == 0 && out->disc_neg == 1, "ray outside torus bounding cyl misses");

    /* 6. Negative: zero ray direction -> BREP_VKHLR_ERR_CERT_FAIL (6) */
    r->dx = 0; r->dy = 0; r->dz = 0;
    CHECK(leanqbe_brep_vkhlr_ray_quadric_occlude(r, s, out) == BREP_VKHLR_ERR_CERT_FAIL,
          "zero ray direction rejected");

    guard_free(g_r);
    guard_free(g_s);
    guard_free(g_o);
}

int main(void) {
    test_curved_silhouettes();
    test_ray_quadric_occlude();
    if (g_failures == 0) {
        printf("PASS: verified_vkernel_hlr_v2_e2e_test (%d checks, 0 failures)\n", g_checks);
        return 0;
    }
    fprintf(stderr, "FAIL: verified_vkernel_hlr_v2_e2e_test (%d/%d failed)\n",
            g_failures, g_checks);
    return 1;
}
