/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * Wave-3 (Track 7) C11 ctypes bridge exposing:
 *  - Full `brep_profiles` exact algebraic operations:
 *      * `pyb_make_extrude_profile_rat` (mixed line + circular arc + circle holes on arbitrary 3D workplane)
 *      * `pyb_make_revolve_profile_rat` (360-deg lathe & partial angle revolve around arbitrary 3D axis)
 *      * `pyb_make_mirror_plane_rat` / `pyb_make_mirror_plane_alg` (det = -1 Householder mirror)
 *      * `pyb_make_linear_array_rat` / `pyb_make_linear_array_alg`
 *      * `pyb_make_polar_array_rat` / `pyb_make_polar_array_alg` (arbitrary-n cyclotomic via BREP_NF_PRIMITIVE)
 *  - Arbitrary 3D Datum Workplanes & Face/Axis Extraction:
 *      * `pyb_shell_list_faces`, `pyb_select_planar_face_dir`
 *      * `pyb_face_exact_workplane` (exact algebraic orthonormal right-handed frame in BqAlgPool)
 *      * `pyb_face_exact_axis` (exact algebraic cylinder/cone/torus/plane axis in BqAlgPool)
 *      * `pyb_alg_exact_repr` (exports exact Q(theta) representation to Python mate solver)
 *  - Exact Rigid `SO(3) x R^3` Transform, General Primitive-Field Lifting (`flint_nf_join_primitive`),
 *    Multi-Part `assemble`, Certified Boolean v03, AP214 STEP export, & Verified x86-64 Telemetry.
 */

#include "brep_exact_core.h"
#include "brep_profiles.h"
#include "constraints_solve.h"
#include "query_runtime_helpers.h"

#ifdef PYBREP_HAVE_FLINT_SOLVE
#include "flint_solve.h"
#endif

#include <inttypes.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#define PYB_API __attribute__((visibility("default")))
#else
#define PYB_API
#endif


#ifndef PYBREP_BRIDGE_V03_INTERNAL_H
#define PYBREP_BRIDGE_V03_INTERNAL_H

/* ============================================================================
 * 1. Flat POD ABI Structs
 * ============================================================================ */

typedef struct {
    uint64_t field_id;
    uint64_t elem_id;
    int32_t  valid;
    int32_t  pad;
} PybV03AlgHandle;

typedef struct {
    int32_t     kind;        /* 1 = LINE, 2 = ARC */
    int32_t     ccw;         /* 1 = CCW, 0 = CW */
    const char *u0_num;
    const char *u0_den;
    const char *v0_num;
    const char *v0_den;
    const char *u1_num;
    const char *u1_den;
    const char *v1_num;
    const char *v1_den;
    const char *cu_num;
    const char *cu_den;
    const char *cv_num;
    const char *cv_den;
    uint64_t    face_entity;
} PybProfSeg2D;

typedef struct {
    int32_t     kind;        /* 1 = SEGMENTS, 2 = CIRCLE */
    int32_t     is_hole;     /* 0 = outer, 1 = hole */
    uint32_t    seg_offset;
    uint32_t    n_segs;
    const char *cu_num;
    const char *cu_den;
    const char *cv_num;
    const char *cv_den;
    const char *r_num;
    const char *r_den;
    uint64_t    circle_face_entity;
} PybProfLoop2D;

typedef struct {
    uint32_t face_id;
    uint32_t surf_id;
    int32_t  surf_kind;
    int32_t  orient;
    uint64_t user_face_entity;
    uint32_t user_tag;
    uint32_t sheet_id;
    double   origin[3];
    double   normal[3];
    double   e1[3];
    double   e2[3];
    double   wit_pt3[3];
    double   r_major;
    double   r_minor;
    double   z0;
    double   z1;
} PybFaceSummary;

typedef struct {
    int32_t  ok;
    int32_t  cond1_uv_partition_ok;
    int32_t  cond2_cross_disjoint_ok;
    int32_t  cond3_selection_bijection_ok;
    int32_t  cond4_manifold_embedded_ok;
    int32_t  cond5_infinity_orient_ok;
    int32_t  used_zero_bignum_fast_path;
    int32_t  verified_x64_active;
    uint64_t verified_x64_calls;
    uint32_t x64_distinct_fns;
    uint32_t pad;
    uint64_t x64_fn_mask;
    char     fail_reason[256];
} PybCertReportV03;

typedef struct {
    int32_t  ok;
    int32_t  pad;
    uint32_t n_cartesian_points;
    uint32_t n_vertex_points;
    uint32_t n_edge_curves;
    uint32_t n_oriented_edges;
    uint32_t n_edge_loops;
    uint32_t n_advanced_faces;
    uint32_t n_closed_shells;
    uint32_t n_degenerate_edges;
    uint32_t n_naked_edges;
    uint32_t n_broken_loops;
    uint32_t n_collapsed_verts;
    char     fail_reason[256];
    uint32_t x64_verified;
    uint32_t used_export_v2;
    uint32_t pad2;
    uint64_t x64_err_code;
} PybV03StepOut;
_Static_assert(sizeof(PybV03StepOut) == 328, "PybV03StepOut ABI");

/* ============================================================================
 * 2. Internal Helpers
 * ============================================================================ */

static inline void v03_set_err_(char *buf, size_t sz, const char *msg) {
    if (!buf || sz == 0u) return;
    if (!msg) {
        buf[0] = '\0';
        return;
    }
    size_t len = strlen(msg);
    if (len >= sz) len = sz - 1u;
    memcpy(buf, msg, len);
    buf[len] = '\0';
}

static inline const char *v03_brep_err_name_(u64 rc) {
    switch (rc) {
    case BREP_OK: return "BREP_OK";
    case BREP_ERR_OOM: return "BREP_ERR_OOM";
    case BREP_ERR_BUDGET: return "BREP_ERR_BUDGET";
    case BREP_ERR_DEGENERATE: return "BREP_ERR_DEGENERATE";
    case BREP_ERR_UNSUPPORTED: return "BREP_ERR_UNSUPPORTED";
    case BREP_ERR_CAPACITY: return "BREP_ERR_CAPACITY";
    case BREP_ERR_CERT_FAIL: return "BREP_ERR_CERT_FAIL";
    default: return "BREP_ERR_UNKNOWN";
    }
}

static inline BqAlg v03_to_bq_alg_(PybV03AlgHandle h) {
    if (!h.valid) return bq_alg_invalid();
    BqAlg a;
    a.field_id = (size_t)h.field_id;
    a.elem_id = (size_t)h.elem_id;
    return a;
}

static inline void v03_from_bq_alg_(PybV03AlgHandle *out, BqAlg a) {
    if (!out) return;
    if (bq_alg_is_valid(a)) {
        out->field_id = (uint64_t)a.field_id;
        out->elem_id = (uint64_t)a.elem_id;
        out->valid = 1;
        out->pad = 0;
    } else {
        memset(out, 0, sizeof(*out));
    }
}

static inline int v03_parse_rat_(BrepBigRat *out, const char *num_s, const char *den_s) {
    if (!out || !num_s || num_s[0] == '\0') return 0;
    const char *ds = (den_s && den_s[0] != '\0') ? den_s : "1";
    if (!bq_br_from_dec_rat_(out, num_s, ds)) {
        br_clear(out);
        return 0;
    }
    return 1;
}

static inline int v03_parse_vec3_rat_(BrepBigRat out[3],
                               const char *const num_s[3],
                               const char *const den_s[3]) {
    if (!num_s) return 0;
    for (int i = 0; i < 3; i++) {
        br_init(&out[i]);
    }
    for (int i = 0; i < 3; i++) {
        const char *ds = (den_s && den_s[i]) ? den_s[i] : "1";
        BrepBigRat tmp;
        if (!v03_parse_rat_(&tmp, num_s[i], ds)) {
            for (int k = 0; k < 3; k++) br_clear(&out[k]);
            return 0;
        }
        br_copy(&out[i], &tmp);
        br_clear(&tmp);
    }
    return 1;
}

static inline void v03_clear_vec3_rat_(BrepBigRat v[3]) {
    for (int i = 0; i < 3; i++) br_clear(&v[i]);
}

static inline int v03_sb_put_(char *buf, size_t sz, size_t *pos, const char *s) {
    if (!buf || sz == 0u || !pos || !s) return 0;
    while (*s) {
        if (*pos + 1u >= sz) {
            buf[*pos] = '\0';
            return 0;
        }
        buf[(*pos)++] = *s++;
    }
    buf[*pos] = '\0';
    return 1;
}

/* Format a BrepBigRat as "num/den" (or "num" if den == 1) into string builder. */
static inline int v03_sb_put_br_(char *buf, size_t sz, size_t *pos, const BrepBigRat *r) {
    char *ns = bq_bigint_to_dec_(&r->num);
    char *ds = bq_bigint_to_dec_(&r->den);
    if (!ns || !ds) {
        free(ns);
        free(ds);
        return 0;
    }
    int ok = v03_sb_put_(buf, sz, pos, ns);
    if (ok && strcmp(ds, "1") != 0) {
        ok = v03_sb_put_(buf, sz, pos, "/") && v03_sb_put_(buf, sz, pos, ds);
    }
    free(ns);
    free(ds);
    return ok;
}


/* Cross-TU helpers implemented in pybrep_bridge_wp3d.c */
int v03_nfe_lift_(BrepNfElem *dst, const BrepNumField *dst_nf,
                  const BrepNfElem *src, const BrepNumField *src_nf,
                  const BrepNfElem *alpha_in_dst);
u64 v03_shell_lift_to_field_(BrepShell *out,
                             const BrepShell *in,
                             const BrepNumField *dst_nf,
                             const BrepNfElem *alpha_in_dst);
int v03_join_fields_general_(BrepNumField *joined_out,
                             int *used_flint_out,
                             BrepNfElem *a_in_j_out,
                             BrepNfElem *b_in_j_out,
                             const BrepNumField *fa,
                             const BrepNumField *fb);

#endif /* PYBREP_BRIDGE_V03_INTERNAL_H */
