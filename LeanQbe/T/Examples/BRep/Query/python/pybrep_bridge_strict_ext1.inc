/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Extension 1 Strict Verified-Only Python ctypes Bridge (`pybrep_bridge_strict_ext1.inc`):
 * Exposes live kernel-verified x86-64 entrypoints in `libpybrep_strict.so` for:
 *   - `NativeBRepShellOffset` (ALL 6 exports):
 *       `pybs_shoff_offset_surf`, `pybs_shoff_offset_csg`, `pybs_shoff_offset_wire`,
 *       `pybs_shoff_shell_box`, `pybs_shoff_draft_plane`, `pybs_shoff_draft_cyl_to_cone`
 *   - `NativeBRepHelixSweep` (ALL 5 exports):
 *       `pybs_hxs_gen_rail`, `pybs_hxs_sweep_thread`, `pybs_hxs_coil_spring`,
 *       `pybs_hxs_twist_gear`
 *
 * Pure C11, ZERO OpenCASCADE, ZERO unverified C11 fallbacks, full fail-closed
 * pointer/capacity/bounds validation.
 */
#ifndef PYBREP_BRIDGE_STRICT_EXT1_INC
#define PYBREP_BRIDGE_STRICT_EXT1_INC

#include "brep_shell_offset_proto.h"
#include "brep_helix_sweep_proto.h"

#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef PYBS_API
#if defined(__GNUC__) || defined(__clang__)
#define PYBS_API __attribute__((visibility("default")))
#else
#define PYBS_API
#endif
#endif

static _Atomic uint64_t g_pybs_ext1_shoff_calls = 0ULL;
static _Atomic uint64_t g_pybs_ext1_hxs_calls   = 0ULL;

static inline void s_ext1_bump_shoff(void) {
    atomic_fetch_add_explicit(&g_pybs_ext1_shoff_calls, 1ULL, memory_order_relaxed);
#ifdef PYBS_FAM_SHELL_OFFSET
    s_bump(PYBS_FAM_SHELL_OFFSET);
#endif
}

static inline void s_ext1_bump_hxs(void) {
    atomic_fetch_add_explicit(&g_pybs_ext1_hxs_calls, 1ULL, memory_order_relaxed);
#ifdef PYBS_FAM_HELIX_SWEEP
    s_bump(PYBS_FAM_HELIX_SWEEP);
#endif
}

static inline void s_ext1_set_err(char *buf, size_t sz, const char *msg) {
    if (!buf || sz == 0u) return;
    if (!msg) { buf[0] = '\0'; return; }
    size_t len = strlen(msg);
    if (len >= sz) len = sz - 1u;
    memcpy(buf, msg, len);
    buf[len] = '\0';
}

static inline uint64_t s_ext1_uabs64(int64_t x) {
    return (x < 0LL) ? (0ULL - (uint64_t)x) : (uint64_t)x;
}

/* Query Extension 1 live verified x86-64 call counts: [0] = shoff, [1] = hxs. */
PYBS_API void pybs_ext1_stats(uint64_t out_counts[2]) {
    if (!out_counts) return;
    out_counts[0] = atomic_load_explicit(&g_pybs_ext1_shoff_calls, memory_order_relaxed);
    out_counts[1] = atomic_load_explicit(&g_pybs_ext1_hxs_calls, memory_order_relaxed);
}

/* ============================================================================
 * 1. `NativeBRepShellOffset` ctypes Exports (All 6 Verified x86-64 Symbols)
 * ============================================================================ */

/* 1a. Verified constant-distance offset across all 5 analytic surface kinds. */
PYBS_API int32_t pybs_shoff_offset_surf(const BrepVkabSurf *in_s,
                                        int64_t t_num, uint64_t t_den,
                                        BrepVkabSurf *out_s,
                                        char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (!in_s || !out_s || in_s == out_s) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_surf: null or aliased buffer");
        return 0;
    }
    if (s_ext1_uabs64(t_num) > 16384ULL || t_den < 1ULL || t_den > 1024ULL) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_surf: offset fraction out of bounds");
        return 0;
    }
    memset(out_s, 0, sizeof(*out_s));
    s_ext1_bump_shoff();
    uint64_t rc = leanqbe_brep_shoff_offset_analytic_surf(in_s, t_num, t_den, out_s);
    if (rc != BREP_SHOFF_OK) {
        s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_shoff_offset_analytic_surf rejected surface/offset");
        return 0;
    }
    return 1;
}

/* 1b. Verified CSG DAG & finite axial slab offsetting. */
PYBS_API int32_t pybs_shoff_offset_csg(const BrepVkabSurf *in_surfs, uint64_t n_surfs,
                                       const BrepVkabCsgNode *in_nodes, uint64_t n_nodes,
                                       int64_t t_num, uint64_t t_den,
                                       BrepVkabSurf *out_surfs, uint64_t out_surfs_cap,
                                       BrepVkabCsgNode *out_nodes, uint64_t out_nodes_cap,
                                       char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (!in_surfs || !in_nodes || !out_surfs || !out_nodes) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_csg: null buffer");
        return 0;
    }
    if (in_surfs == out_surfs || in_nodes == out_nodes) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_csg: aliased input/output buffers");
        return 0;
    }
    if (n_surfs < 1ULL || n_surfs > 16384ULL || n_nodes < 1ULL || n_nodes > 256ULL) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_csg: surface/node count out of bounds");
        return 0;
    }
    if (out_surfs_cap < n_surfs || out_nodes_cap < n_nodes) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_csg: insufficient output capacity");
        return 0;
    }
    if (s_ext1_uabs64(t_num) > 16384ULL || t_den < 1ULL || t_den > 1024ULL) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_csg: offset fraction out of bounds");
        return 0;
    }
    BrepVkabSolidDesc in_desc;
    in_desc.surfs   = (BrepVkabSurf *)in_surfs;
    in_desc.n_surfs = n_surfs;
    in_desc.nodes   = (BrepVkabCsgNode *)in_nodes;
    in_desc.n_nodes = n_nodes;

    BrepVkabSolidDesc out_desc;
    memset(&out_desc, 0, sizeof(out_desc));
    BrepShoffCsgOut bundle = {
        out_surfs, out_surfs_cap,
        out_nodes, out_nodes_cap,
        &out_desc, 0ULL
    };
    s_ext1_bump_shoff();
    uint64_t rc = leanqbe_brep_shoff_offset_csg_solid(&in_desc, t_num, t_den, &bundle);
    if (rc != BREP_SHOFF_OK || out_desc.n_surfs != n_surfs || out_desc.n_nodes != n_nodes) {
        s_ext1_set_err(err_buf, err_sz,
                       (rc == BREP_SHOFF_ERR_CAPACITY)
                           ? "leanqbe_brep_shoff_offset_csg_solid: capacity error"
                           : "leanqbe_brep_shoff_offset_csg_solid: degenerate/collapsing CSG offset");
        return 0;
    }
    return 1;
}

/* 1c. Verified constant-thickness thin-wall box shell generator (+ optional stepped lip).
 * Output arrays (optional NULL allowed individually, except at least one meaningful output):
 *   out_cavity6[6] = {in_xmin, in_xmax, in_ymin, in_ymax, in_zmin, in_zmax}
 *   out_lip6[6]    = {lip_xmin, lip_xmax, lip_ymin, lip_ymax, lip_zmin, lip_zmax}
 *   out_vols4[4]   = {vol_outer, vol_inner, vol_shell, min_wall_clr} */
PYBS_API int32_t pybs_shoff_shell_box(int64_t xmin, int64_t xmax,
                                      int64_t ymin, int64_t ymax,
                                      int64_t zmin, int64_t zmax,
                                      int64_t wall_t, uint64_t open_mask,
                                      int64_t lip_h, int64_t lip_w,
                                      int64_t out_cavity6[6],
                                      int64_t out_lip6[6],
                                      uint64_t out_vols4[4],
                                      char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    BrepShoffBoxShellIn inp;
    memset(&inp, 0, sizeof(inp));
    inp.xmin = xmin; inp.xmax = xmax;
    inp.ymin = ymin; inp.ymax = ymax;
    inp.zmin = zmin; inp.zmax = zmax;
    inp.wall_t = wall_t;
    inp.open_mask = open_mask;
    inp.lip_h = lip_h;
    inp.lip_w = lip_w;

    BrepShoffBoxShellOut out;
    memset(&out, 0, sizeof(out));
    s_ext1_bump_shoff();
    uint64_t rc = leanqbe_brep_shoff_shell_box_wall_cavities(&inp, &out);
    if (rc != BREP_SHOFF_OK || out.vol_shell == 0ULL || out.min_wall_clr == 0ULL) {
        s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_shoff_shell_box_wall_cavities rejected box shell");
        return 0;
    }
    if (out_cavity6) {
        out_cavity6[0] = out.in_xmin; out_cavity6[1] = out.in_xmax;
        out_cavity6[2] = out.in_ymin; out_cavity6[3] = out.in_ymax;
        out_cavity6[4] = out.in_zmin; out_cavity6[5] = out.in_zmax;
    }
    if (out_lip6) {
        out_lip6[0] = out.lip_xmin; out_lip6[1] = out.lip_xmax;
        out_lip6[2] = out.lip_ymin; out_lip6[3] = out.lip_ymax;
        out_lip6[4] = out.lip_zmin; out_lip6[5] = out.lip_zmax;
    }
    if (out_vols4) {
        out_vols4[0] = out.vol_outer;
        out_vols4[1] = out.vol_inner;
        out_vols4[2] = out.vol_shell;
        out_vols4[3] = out.min_wall_clr;
    }
    return 1;
}

/* 1d. Verified 2D CCW wire miter offset with non-inversion & 128-bit positive area cert.
 * Input `segs_flat6` has `6 * n_segs` int64 entries: [vx, vy, nx, ny, n_scale, arc_r] per seg.
 * Output `out_pts_flat4` has `4 * pts_cap` int64 entries: [x_num, y_num, den, arc_r] per pt. */
PYBS_API int32_t pybs_shoff_offset_wire(const int64_t *segs_flat6, uint64_t n_segs,
                                        int64_t t_num, uint64_t t_den,
                                        int64_t *out_pts_flat4, uint64_t pts_cap,
                                        uint64_t *out_n_pts, uint64_t *out_common_den,
                                        uint64_t out_area2_lohi[2],
                                        char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (!segs_flat6 || !out_pts_flat4) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_wire: null input or output buffer");
        return 0;
    }
    if (n_segs < 3ULL || n_segs > BREP_SHOFF_MAX_WIRE_SEGS) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_wire: n_segs must be in [3, 256]");
        return 0;
    }
    if (pts_cap < n_segs) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_wire: pts_cap < n_segs");
        return 0;
    }
    if (s_ext1_uabs64(t_num) > 16384ULL || t_den < 1ULL || t_den > 1024ULL) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_wire: offset fraction out of bounds");
        return 0;
    }

    BrepShoffWireSeg2D segs[BREP_SHOFF_MAX_WIRE_SEGS];
    BrepShoffWireOutPt pts[BREP_SHOFF_MAX_WIRE_SEGS];
    memset(pts, 0, (size_t)n_segs * sizeof(BrepShoffWireOutPt));
    for (uint64_t i = 0ULL; i < n_segs; i++) {
        int64_t n_sc = segs_flat6[6ULL * i + 4ULL];
        if (n_sc < 1LL || n_sc > 1024LL) {
            s_ext1_set_err(err_buf, err_sz, "pybs_shoff_offset_wire: invalid n_scale");
            return 0;
        }
        segs[i].vx      = segs_flat6[6ULL * i + 0ULL];
        segs[i].vy      = segs_flat6[6ULL * i + 1ULL];
        segs[i].nx      = segs_flat6[6ULL * i + 2ULL];
        segs[i].ny      = segs_flat6[6ULL * i + 3ULL];
        segs[i].n_scale = (uint64_t)n_sc;
        segs[i].arc_r   = segs_flat6[6ULL * i + 5ULL];
    }

    BrepShoffWireOut wout;
    memset(&wout, 0, sizeof(wout));
    wout.pts = pts;
    wout.pts_cap = n_segs;
    s_ext1_bump_shoff();
    uint64_t rc = leanqbe_brep_shoff_offset_2d_wire_miter(segs, n_segs, t_num, t_den, &wout);
    if (rc != BREP_SHOFF_OK || wout.n_pts != n_segs || wout.common_den == 0ULL) {
        s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_shoff_offset_2d_wire_miter rejected contour");
        return 0;
    }
    for (uint64_t i = 0ULL; i < n_segs; i++) {
        out_pts_flat4[4ULL * i + 0ULL] = pts[i].x_num;
        out_pts_flat4[4ULL * i + 1ULL] = pts[i].y_num;
        out_pts_flat4[4ULL * i + 2ULL] = (int64_t)pts[i].den;
        out_pts_flat4[4ULL * i + 3ULL] = pts[i].arc_r;
    }
    if (out_n_pts)      *out_n_pts = wout.n_pts;
    if (out_common_den) *out_common_den = wout.common_den;
    if (out_area2_lohi) {
        out_area2_lohi[0] = wout.area2_lo;
        out_area2_lohi[1] = (uint64_t)wout.area2_hi;
    }
    return 1;
}

/* 1e. Verified parting-plane planar face drafting (`Plane -> oblique Plane`). */
PYBS_API int32_t pybs_shoff_draft_plane(const BrepVkabSurf *in_plane,
                                        const BrepShoffDraftSpec *dr,
                                        BrepVkabSurf *out_plane,
                                        char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (!in_plane || !dr || !out_plane || in_plane == out_plane) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_draft_plane: null or aliased buffer");
        return 0;
    }
    memset(out_plane, 0, sizeof(*out_plane));
    s_ext1_bump_shoff();
    uint64_t rc = leanqbe_brep_shoff_draft_plane_face(in_plane, dr, out_plane);
    if (rc != BREP_SHOFF_OK) {
        s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_shoff_draft_plane_face rejected draft");
        return 0;
    }
    return 1;
}

/* 1f. Verified cylindrical boss/hole drafting (`Cylinder -> Conical Surface`). */
PYBS_API int32_t pybs_shoff_draft_cyl_to_cone(const BrepVkabSurf *in_cyl,
                                              const BrepShoffDraftSpec *dr,
                                              int64_t h_bot, int64_t h_top,
                                              BrepShoffDraftConeOut *out_cone,
                                              char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (!in_cyl || !dr || !out_cone) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_draft_cyl_to_cone: null buffer");
        return 0;
    }
    if (s_ext1_uabs64(h_bot) > 16384ULL || s_ext1_uabs64(h_top) > 16384ULL || h_bot >= h_top) {
        s_ext1_set_err(err_buf, err_sz, "pybs_shoff_draft_cyl_to_cone: invalid frustum height range");
        return 0;
    }
    memset(out_cone, 0, sizeof(*out_cone));
    s_ext1_bump_shoff();
    uint64_t rc = leanqbe_brep_shoff_draft_cyl_to_cone(in_cyl, dr, h_bot, h_top, out_cone);
    if (rc != BREP_SHOFF_OK || out_cone->r_bot_num <= 0LL || out_cone->r_top_num <= 0LL
        || out_cone->r_den == 0ULL) {
        s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_shoff_draft_cyl_to_cone rejected cylinder draft");
        return 0;
    }
    return 1;
}

/* ============================================================================
 * 2. `NativeBRepHelixSweep` ctypes Exports (All 5 Verified x86-64 Symbols)
 * ============================================================================ */

/* 2a. Validate helix spec & emit all `n_quarters` exact degree-3 helical rail quarter-arcs. */
PYBS_API int32_t pybs_hxs_gen_rail(const BrepHxsSpec *spec,
                                   BrepHxsCert *out_cert,
                                   BrepHxsQuarterArc *out_arcs, uint64_t arcs_cap,
                                   char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (!spec || !out_cert || !out_arcs) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_gen_rail: null buffer");
        return 0;
    }
    memset(out_cert, 0, sizeof(*out_cert));
    s_ext1_bump_hxs();
    if (leanqbe_brep_hxs_check_helix_params(spec, out_cert) != BREP_HXS_OK) {
        s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_hxs_check_helix_params rejected spec");
        return 0;
    }
    if (spec->n_quarters < 1LL || (uint64_t)spec->n_quarters > arcs_cap) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_gen_rail: arcs_cap < n_quarters");
        return 0;
    }
    for (uint64_t q = 0ULL; q < (uint64_t)spec->n_quarters; q++) {
        s_ext1_bump_hxs();
        if (leanqbe_brep_hxs_gen_helix_quarter_arc(spec, q, &out_arcs[q]) != BREP_HXS_OK) {
            s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_hxs_gen_helix_quarter_arc failed");
            return 0;
        }
    }
    return 1;
}

/* 2b. Sweep axial-radial thread profile across all `n_quarters`, verifying helix params,
 *     quarter-arc rail, and multi-turn assembly seams/turn-gaps/AABB fail-closed! */
PYBS_API int32_t pybs_hxs_sweep_thread(const BrepHxsSpec *spec,
                                       const BrepHxsProfile *prof,
                                       BrepHxsThreadPatch *out_patches, uint64_t patches_cap,
                                       BrepHxsAssemblyCert *out_cert,
                                       char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (!spec || !prof || !out_patches || !out_cert) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_sweep_thread: null buffer");
        return 0;
    }
    BrepHxsCert hcert;
    memset(&hcert, 0, sizeof(hcert));
    s_ext1_bump_hxs();
    if (leanqbe_brep_hxs_check_helix_params(spec, &hcert) != BREP_HXS_OK) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_sweep_thread: invalid helix spec");
        return 0;
    }
    if (spec->n_quarters < 1LL || (uint64_t)spec->n_quarters > patches_cap) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_sweep_thread: patches_cap < n_quarters");
        return 0;
    }
    /* Verify quarter-0 rail arc live via Export 2 as well. */
    BrepHxsQuarterArc q0_arc;
    memset(&q0_arc, 0, sizeof(q0_arc));
    s_ext1_bump_hxs();
    if (leanqbe_brep_hxs_gen_helix_quarter_arc(spec, 0ULL, &q0_arc) != BREP_HXS_OK) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_sweep_thread: quarter-arc rail check failed");
        return 0;
    }
    for (uint64_t q = 0ULL; q < (uint64_t)spec->n_quarters; q++) {
        s_ext1_bump_hxs();
        if (leanqbe_brep_hxs_sweep_thread_patch(spec, q, prof, &out_patches[q]) != BREP_HXS_OK) {
            s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_hxs_sweep_thread_patch failed");
            return 0;
        }
    }
    memset(out_cert, 0, sizeof(*out_cert));
    s_ext1_bump_hxs();
    uint64_t arc = leanqbe_brep_hxs_eval_helix_aabb_and_seams(
        out_patches, (uint64_t)spec->n_quarters, out_cert);
    if (arc != BREP_HXS_OK || out_cert->n_patches != (uint64_t)spec->n_quarters) {
        s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_hxs_eval_helix_aabb_and_seams failed");
        return 0;
    }
    return 1;
}

/* 2c. Verified 4-ribbon circular-section helical coil compression spring generator
 *     using 4 G1-smooth rational quadratic arcs (`BREP_HXS_PROF_QUAD_ARC`, weights 4,3,4).
 *     Writes `4 * n_quarters` patches into `out_patches` and certifies every ribbon! */
PYBS_API int32_t pybs_hxs_coil_spring(int64_t coil_radius, int64_t wire_radius,
                                      int64_t pitch, int64_t n_quarters, int64_t handedness,
                                      BrepHxsThreadPatch *out_patches, uint64_t patches_cap,
                                      uint64_t *out_n_patches,
                                      BrepHxsAssemblyCert *out_cert_last,
                                      char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (out_n_patches) *out_n_patches = 0ULL;
    if (!out_patches || !out_cert_last) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_coil_spring: null output buffer");
        return 0;
    }
    if (wire_radius <= 0LL || wire_radius > (int64_t)BREP_HXS_COORD_BOUND
        || coil_radius <= wire_radius || coil_radius > (int64_t)BREP_HXS_COORD_BOUND
        || 2LL * wire_radius >= pitch
        || n_quarters < 1LL || (uint64_t)n_quarters > BREP_HXS_MAX_QUARTERS) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_coil_spring: invalid coil/wire/pitch/quarters");
        return 0;
    }
    uint64_t total_need = 4ULL * (uint64_t)n_quarters;
    if (patches_cap < total_need) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_coil_spring: patches_cap < 4 * n_quarters");
        return 0;
    }

    BrepHxsSpec spec;
    memset(&spec, 0, sizeof(spec));
    spec.frame.ux = 1; spec.frame.vy = 1; spec.frame.wz = 1; spec.frame.frame_scale = 1;
    spec.radius = coil_radius;
    spec.pitch = pitch;
    spec.n_quarters = n_quarters;
    spec.handedness = handedness;
    spec.profile_r_min = wire_radius;
    spec.profile_r_max = wire_radius;
    spec.profile_z_height = 2LL * wire_radius;

    BrepHxsCert hcert;
    memset(&hcert, 0, sizeof(hcert));
    s_ext1_bump_hxs();
    if (leanqbe_brep_hxs_check_helix_params(&spec, &hcert) != BREP_HXS_OK) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_coil_spring: helix params rejected");
        return 0;
    }

    const int64_t R = coil_radius, a = wire_radius;
    const BrepHxsProfile profs[4] = {
        {BREP_HXS_PROF_QUAD_ARC, 4*(R+a), 4*a,     4, 3*(R+a), 3*(2*a), 3, 4*R,     4*(2*a), 4},
        {BREP_HXS_PROF_QUAD_ARC, 4*R,     4*(2*a), 4, 3*(R-a), 3*(2*a), 3, 4*(R-a), 4*a,     4},
        {BREP_HXS_PROF_QUAD_ARC, 4*(R-a), 4*a,     4, 3*(R-a), 0,       3, 4*R,     0,       4},
        {BREP_HXS_PROF_QUAD_ARC, 4*R,     0,       4, 3*(R+a), 0,       3, 4*(R+a), 4*a,     4}
    };

    for (uint64_t r = 0ULL; r < 4ULL; r++) {
        BrepHxsThreadPatch *rib = &out_patches[r * (uint64_t)n_quarters];
        for (uint64_t q = 0ULL; q < (uint64_t)n_quarters; q++) {
            s_ext1_bump_hxs();
            if (leanqbe_brep_hxs_sweep_thread_patch(&spec, q, &profs[r], &rib[q]) != BREP_HXS_OK) {
                s_ext1_set_err(err_buf, err_sz, "pybs_hxs_coil_spring: sweep_thread_patch failed");
                return 0;
            }
        }
        BrepHxsAssemblyCert ac;
        memset(&ac, 0, sizeof(ac));
        s_ext1_bump_hxs();
        if (leanqbe_brep_hxs_eval_helix_aabb_and_seams(rib, (uint64_t)n_quarters, &ac) != BREP_HXS_OK) {
            s_ext1_set_err(err_buf, err_sz, "pybs_hxs_coil_spring: assembly seam/AABB cert failed");
            return 0;
        }
        *out_cert_last = ac;
    }
    if (out_n_patches) *out_n_patches = total_need;
    return 1;
}

/* 2d. Verified rational SO(2) helical gear flank twist extrusion across `n_segs` 2D segments. */
PYBS_API int32_t pybs_hxs_twist_gear(const BrepHxsTwistSpec *spec,
                                     const BrepHxsSeg2 *segs, uint64_t n_segs,
                                     BrepHxsTwistPatch *out_patches, uint64_t patches_cap,
                                     char *err_buf, size_t err_sz) {
    s_ext1_set_err(err_buf, err_sz, "");
    if (!spec || !segs || !out_patches) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_twist_gear: null buffer");
        return 0;
    }
    if (n_segs < 1ULL || n_segs > 4096ULL || patches_cap < n_segs) {
        s_ext1_set_err(err_buf, err_sz, "pybs_hxs_twist_gear: invalid n_segs or insufficient capacity");
        return 0;
    }
    for (uint64_t i = 0ULL; i < n_segs; i++) {
        s_ext1_bump_hxs();
        if (leanqbe_brep_hxs_twist_extrude_patch(spec, &segs[i], &out_patches[i]) != BREP_HXS_OK) {
            s_ext1_set_err(err_buf, err_sz, "leanqbe_brep_hxs_twist_extrude_patch failed");
            return 0;
        }
    }
    return 1;
}

#endif /* PYBREP_BRIDGE_STRICT_EXT1_INC */
