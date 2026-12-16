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
 */

#include "pybrep_bridge_v03_internal.h"

/* ============================================================================
 * 4. Capabilities, Verified x86-64 Telemetry, & Shell Cert Verification
 * ============================================================================ */

PYB_API uint32_t pyb_v03_capabilities(void) {
    uint32_t caps = 1u; /* brep_profiles */
#ifdef BREP_LINK_VERIFIED_X64
    caps |= 2u; /* verified_x64 */
#endif
#ifdef PYBREP_HAVE_FLINT_SOLVE
    caps |= 4u; /* flint_solve */
    caps |= 8u; /* primitive_shell_lift */
#endif
    return caps;
}

PYB_API int32_t pyb_ctx_x64_stats(const void *ctx_in,
                                  uint64_t *total_calls_out,
                                  uint32_t *distinct_fns_out,
                                  uint64_t *fn_mask_out,
                                  char *summary_buf,
                                  size_t summary_sz) {
    if (!ctx_in) return 0;
    const BrepCtx *ctx = (const BrepCtx *)ctx_in;
    if (total_calls_out) *total_calls_out = brep_x64_stats_total(&ctx->x64_stats);
    if (distinct_fns_out) *distinct_fns_out = brep_x64_stats_distinct(&ctx->x64_stats);
    if (fn_mask_out) *fn_mask_out = ctx->x64_stats.fn_mask;
    if (summary_buf && summary_sz > 0u) {
        brep_x64_stats_snprint(&ctx->x64_stats, summary_buf, summary_sz);
    }
    return 1;
}

PYB_API int32_t pyb_verify_shell_cert(void *ctx_in,
                                      const void *sh_in,
                                      char *err_buf,
                                      size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!ctx_in || !sh_in) {
        v03_set_err_(err_buf, err_sz, "null context or shell");
        return 0;
    }
    BrepCtx *ctx = (BrepCtx *)ctx_in;
    const BrepShell *sh = (const BrepShell *)sh_in;

    if (sh->n_faces == 0u || sh->n_surfs == 0u || sh->n_sheets == 0u) {
        v03_set_err_(err_buf, err_sz, "empty shell");
        return 0;
    }
    for (u32 i = 0u; i < sh->n_surfs; i++) {
        if (!sh->surfs[i].certified) {
            char msg[128];
            snprintf(msg, sizeof(msg), "surface %u (kind=%d) not certified", i, (int)sh->surfs[i].kind);
            v03_set_err_(err_buf, err_sz, msg);
            return 0;
        }
    }
    for (u32 h = 0u; h < sh->n_hes; h++) {
        u32 tw = sh->hes[h].twin_he;
        if (tw == UINT32_MAX || tw >= sh->n_hes || sh->hes[tw].twin_he != h) {
            v03_set_err_(err_buf, err_sz, "broken half-edge twin involution");
            return 0;
        }
        if (sh->hes[h].src_geom_vert != sh->hes[tw].dst_geom_vert ||
            sh->hes[h].dst_geom_vert != sh->hes[tw].src_geom_vert) {
            v03_set_err_(err_buf, err_sz, "half-edge twin geometric vertex mismatch");
            return 0;
        }
    }
    for (u32 s = 0u; s < sh->n_sheets; s++) {
        i32 chi = sh->sheets[s].euler_chi;
        if (chi > 2 || (chi & 1) != 0) {
            char msg[128];
            snprintf(msg, sizeof(msg), "sheet %u invalid Euler chi=%d", s, chi);
            v03_set_err_(err_buf, err_sz, msg);
            return 0;
        }
#ifdef BREP_LINK_VERIFIED_X64
        u32 n_he_s = 0u;
        for (u32 h = 0u; h < sh->n_hes; h++) {
            u32 fi = sh->hes[h].face_id;
            if (fi < sh->n_faces && sh->faces[fi].sheet_id == s) n_he_s++;
        }
        if (n_he_s > 0u) {
            u32 *he_loc = (u32 *)malloc(sh->n_hes * sizeof(u32));
            u32 *tv_loc = (u32 *)malloc((sh->n_tverts ? sh->n_tverts : 1u) * sizeof(u32));
            u32 *te_loc = (u32 *)malloc((sh->n_tedges ? sh->n_tedges : 1u) * sizeof(u32));
            u32 *fa_loc = (u32 *)malloc((sh->n_faces ? sh->n_faces : 1u) * sizeof(u32));
            BrepX64HalfEdge *shes = (BrepX64HalfEdge *)calloc(n_he_s, sizeof(BrepX64HalfEdge));
            if (!he_loc || !tv_loc || !te_loc || !fa_loc || !shes) {
                free(he_loc); free(tv_loc); free(te_loc); free(fa_loc); free(shes);
                v03_set_err_(err_buf, err_sz, "out of memory verifying sheet topology");
                return 0;
            }
            for (u32 i = 0u; i < sh->n_hes; i++) he_loc[i] = UINT32_MAX;
            for (u32 i = 0u; i < sh->n_tverts; i++) tv_loc[i] = UINT32_MAX;
            for (u32 i = 0u; i < sh->n_tedges; i++) te_loc[i] = UINT32_MAX;
            for (u32 i = 0u; i < sh->n_faces; i++) fa_loc[i] = UINT32_MAX;
            u32 l_he = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;
            for (u32 fi = 0u; fi < sh->n_faces; fi++) if (sh->faces[fi].sheet_id == s) fa_loc[fi] = l_fa++;
            for (u32 i = 0u; i < sh->n_tverts; i++)   if (sh->tverts[i].sheet_id == s) tv_loc[i] = l_tv++;
            for (u32 h = 0u; h < sh->n_hes; h++) {
                u32 fi = sh->hes[h].face_id;
                if (fi < sh->n_faces && sh->faces[fi].sheet_id == s) he_loc[h] = l_he++;
            }
            for (u32 e = 0u; e < sh->n_tedges; e++) {
                u32 h0 = sh->tedges[e].he0;
                if (h0 < sh->n_hes && he_loc[h0] != UINT32_MAX) te_loc[e] = l_te++;
            }
            for (u32 h = 0u; h < sh->n_hes; h++) {
                u32 lh = he_loc[h];
                if (lh == UINT32_MAX) continue;
                const BrepHalfEdge *src = &sh->hes[h];
                shes[lh].src_tv = (src->src_topo_vert < sh->n_tverts) ? tv_loc[src->src_topo_vert] : UINT32_MAX;
                shes[lh].dst_tv = (src->dst_topo_vert < sh->n_tverts) ? tv_loc[src->dst_topo_vert] : UINT32_MAX;
                shes[lh].src_gv = src->src_geom_vert;
                shes[lh].dst_gv = src->dst_geom_vert;
                shes[lh].topo_edge = (src->topo_edge_id < sh->n_tedges) ? te_loc[src->topo_edge_id] : UINT32_MAX;
                shes[lh].geom_curve = src->geom_curve_id;
                shes[lh].face_idx = (src->face_id < sh->n_faces) ? fa_loc[src->face_id] : UINT32_MAX;
                shes[lh].twin = (src->twin_he < sh->n_hes) ? he_loc[src->twin_he] : UINT32_MAX;
                shes[lh].next = (src->next_he < sh->n_hes) ? he_loc[src->next_he] : UINT32_MAX;
                shes[lh].prev = (src->prev_he < sh->n_hes) ? he_loc[src->prev_he] : UINT32_MAX;
                shes[lh].is_pole = src->is_pole ? 1u : 0u;
                shes[lh].pad = 0u;
            }
            u64 xrc = leanqbe_brep_check_sheet_topo(
                shes, (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa,
                (u64)sh->sheets[s].n_hole_rings
            );
            brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
            free(he_loc); free(tv_loc); free(te_loc); free(fa_loc); free(shes);
            if (xrc != BREP_OK) {
                char msg[128];
                snprintf(msg, sizeof(msg), "verified x86-64 check_sheet_topo failed on sheet %u", s);
                v03_set_err_(err_buf, err_sz, msg);
                return 0;
            }
        }
#endif
    }

    BrepMeshOut mesh;
    brep_mesh_init(&mesh);
    u64 mrc = brep_export_mesh(ctx, &mesh, sh, 12u, 0ULL);
    if (mrc != BREP_OK || mesh.n_tris == 0u) {
        brep_mesh_free(&mesh);
        v03_set_err_(err_buf, err_sz, "mesh export failed during cert verification");
        return 0;
    }
    u64 wrc = brep_x64_verify_mesh_out_watertight(ctx, &mesh);
    brep_mesh_free(&mesh);
    if (wrc != BREP_OK) {
        v03_set_err_(err_buf, err_sz, "verified x86-64 mesh watertightness check failed");
        return 0;
    }
    return 1;
}

/* ============================================================================
 * 5. `brep_profiles` C11 Entrypoints (Extrude, Revolve, Mirror, Linear/Polar Array)
 * ============================================================================ */

static int v03_build_prof_loops_(const PybProfLoop2D *in_loops, uint32_t n_loops,
                                 const PybProfSeg2D *in_segs, uint32_t n_segs_total,
                                 BrepProfLoop2D **loops_out,
                                 BrepProfSeg2D **segs_out) {
    *loops_out = NULL;
    *segs_out = NULL;
    if (!in_loops || n_loops == 0u) return 0;

    BrepProfSeg2D *segs = NULL;
    if (n_segs_total > 0u) {
        if (!in_segs) return 0;
        segs = (BrepProfSeg2D *)calloc(n_segs_total, sizeof(BrepProfSeg2D));
        if (!segs) return 0;
        for (uint32_t i = 0u; i < n_segs_total; i++) {
            brep_prof_seg_init(&segs[i]);
            BrepBigRat u0, v0, u1, v1, cu, cv;
            if (!v03_parse_rat_(&u0, in_segs[i].u0_num, in_segs[i].u0_den)) goto fail_segs;
            if (!v03_parse_rat_(&v0, in_segs[i].v0_num, in_segs[i].v0_den)) { br_clear(&u0); goto fail_segs; }
            if (!v03_parse_rat_(&u1, in_segs[i].u1_num, in_segs[i].u1_den)) { br_clear(&u0); br_clear(&v0); goto fail_segs; }
            if (!v03_parse_rat_(&v1, in_segs[i].v1_num, in_segs[i].v1_den)) { br_clear(&u0); br_clear(&v0); br_clear(&u1); goto fail_segs; }
            if (in_segs[i].kind == (int32_t)BREP_PROF_SEG_ARC) {
                if (!v03_parse_rat_(&cu, in_segs[i].cu_num, in_segs[i].cu_den)) {
                    br_clear(&u0); br_clear(&v0); br_clear(&u1); br_clear(&v1);
                    goto fail_segs;
                }
                if (!v03_parse_rat_(&cv, in_segs[i].cv_num, in_segs[i].cv_den)) {
                    br_clear(&u0); br_clear(&v0); br_clear(&u1); br_clear(&v1); br_clear(&cu);
                    goto fail_segs;
                }
                brep_prof_seg_set_arc_rat(&segs[i], &u0, &v0, &u1, &v1, &cu, &cv,
                                          in_segs[i].ccw != 0, in_segs[i].face_entity);
                br_clear(&cu);
                br_clear(&cv);
            } else if (in_segs[i].kind == (int32_t)BREP_PROF_SEG_LINE) {
                brep_prof_seg_set_line_rat(&segs[i], &u0, &v0, &u1, &v1, in_segs[i].face_entity);
            } else {
                br_clear(&u0); br_clear(&v0); br_clear(&u1); br_clear(&v1);
                goto fail_segs;
            }
            br_clear(&u0); br_clear(&v0); br_clear(&u1); br_clear(&v1);
            continue;
        fail_segs:
            for (uint32_t k = 0u; k <= i; k++) brep_prof_seg_clear(&segs[k]);
            free(segs);
            return 0;
        }
    }

    BrepProfLoop2D *loops = (BrepProfLoop2D *)calloc(n_loops, sizeof(BrepProfLoop2D));
    if (!loops) {
        if (segs) {
            for (uint32_t i = 0u; i < n_segs_total; i++) brep_prof_seg_clear(&segs[i]);
            free(segs);
        }
        return 0;
    }

    for (uint32_t i = 0u; i < n_loops; i++) {
        BrepProfLoopKind k = (BrepProfLoopKind)in_loops[i].kind;
        brep_prof_loop_init(&loops[i], k, in_loops[i].is_hole != 0);
        if (k == BREP_PROF_LOOP_SEGMENTS) {
            if (in_loops[i].n_segs == 0u ||
                (size_t)in_loops[i].seg_offset + (size_t)in_loops[i].n_segs > (size_t)n_segs_total) {
                for (uint32_t j = 0u; j <= i; j++) brep_prof_loop_clear(&loops[j]);
                free(loops);
                if (segs) {
                    for (uint32_t j = 0u; j < n_segs_total; j++) brep_prof_seg_clear(&segs[j]);
                    free(segs);
                }
                return 0;
            }
            loops[i].n_segs = in_loops[i].n_segs;
            loops[i].segs = segs + in_loops[i].seg_offset;
        } else if (k == BREP_PROF_LOOP_CIRCLE) {
            BrepBigRat cu, cv, rr;
            int ok_c = v03_parse_rat_(&cu, in_loops[i].cu_num, in_loops[i].cu_den);
            int ok_v = ok_c ? v03_parse_rat_(&cv, in_loops[i].cv_num, in_loops[i].cv_den) : 0;
            int ok_r = ok_v ? v03_parse_rat_(&rr, in_loops[i].r_num, in_loops[i].r_den) : 0;
            if (!ok_r) {
                if (ok_c) br_clear(&cu);
                if (ok_v) br_clear(&cv);
                for (uint32_t j = 0u; j <= i; j++) brep_prof_loop_clear(&loops[j]);
                free(loops);
                if (segs) {
                    for (uint32_t j = 0u; j < n_segs_total; j++) brep_prof_seg_clear(&segs[j]);
                    free(segs);
                }
                return 0;
            }
            br_copy(&loops[i].cu, &cu);
            br_copy(&loops[i].cv, &cv);
            br_copy(&loops[i].radius, &rr);
            loops[i].circle_face_entity = in_loops[i].circle_face_entity;
            br_clear(&cu); br_clear(&cv); br_clear(&rr);
        } else {
            for (uint32_t j = 0u; j <= i; j++) brep_prof_loop_clear(&loops[j]);
            free(loops);
            if (segs) {
                for (uint32_t j = 0u; j < n_segs_total; j++) brep_prof_seg_clear(&segs[j]);
                free(segs);
            }
            return 0;
        }
    }

    *loops_out = loops;
    *segs_out = segs;
    return 1;
}

static void v03_free_prof_loops_(BrepProfLoop2D *loops, uint32_t n_loops,
                                 BrepProfSeg2D *segs, uint32_t n_segs_total) {
    if (loops) {
        for (uint32_t i = 0u; i < n_loops; i++) brep_prof_loop_clear(&loops[i]);
        free(loops);
    }
    if (segs) {
        for (uint32_t i = 0u; i < n_segs_total; i++) brep_prof_seg_clear(&segs[i]);
        free(segs);
    }
}

PYB_API void *pyb_make_extrude_profile_rat(const char *const origin_n[3], const char *const origin_d[3],
                                           const char *const u_n[3], const char *const u_d[3],
                                           const char *const v_n[3], const char *const v_d[3],
                                           const char *const n_n[3], const char *const n_d[3],
                                           const char *const tbot_n[3], const char *const tbot_d[3],
                                           const char *const ttop_n[3], const char *const ttop_d[3],
                                           const PybProfLoop2D *in_loops, uint32_t n_loops,
                                           const PybProfSeg2D *in_segs, uint32_t n_segs_total,
                                           uint64_t bot_face_entity, uint64_t top_face_entity,
                                           uint32_t user_color, uint32_t user_tag,
                                           char *err_buf, size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    BrepBigRat orig[3], uvec[3], vvec[3], norm[3], tbot[3], ttop[3];
    if (!v03_parse_vec3_rat_(orig, origin_n, origin_d)) { v03_set_err_(err_buf, err_sz, "invalid origin"); return NULL; }
    if (!v03_parse_vec3_rat_(uvec, u_n, u_d)) { v03_clear_vec3_rat_(orig); v03_set_err_(err_buf, err_sz, "invalid u_vec"); return NULL; }
    if (!v03_parse_vec3_rat_(vvec, v_n, v_d)) { v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(uvec); v03_set_err_(err_buf, err_sz, "invalid v_vec"); return NULL; }
    if (!v03_parse_vec3_rat_(norm, n_n, n_d)) { v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(uvec); v03_clear_vec3_rat_(vvec); v03_set_err_(err_buf, err_sz, "invalid normal"); return NULL; }
    if (!v03_parse_vec3_rat_(tbot, tbot_n, tbot_d)) { v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(uvec); v03_clear_vec3_rat_(vvec); v03_clear_vec3_rat_(norm); v03_set_err_(err_buf, err_sz, "invalid tbot"); return NULL; }
    if (!v03_parse_vec3_rat_(ttop, ttop_n, ttop_d)) { v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(uvec); v03_clear_vec3_rat_(vvec); v03_clear_vec3_rat_(norm); v03_clear_vec3_rat_(tbot); v03_set_err_(err_buf, err_sz, "invalid ttop"); return NULL; }

    BrepProfLoop2D *loops = NULL;
    BrepProfSeg2D *segs = NULL;
    if (!v03_build_prof_loops_(in_loops, n_loops, in_segs, n_segs_total, &loops, &segs)) {
        v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(uvec); v03_clear_vec3_rat_(vvec);
        v03_clear_vec3_rat_(norm); v03_clear_vec3_rat_(tbot); v03_clear_vec3_rat_(ttop);
        v03_set_err_(err_buf, err_sz, "invalid 2D profile loops or segments");
        return NULL;
    }

    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) {
        v03_free_prof_loops_(loops, n_loops, segs, n_segs_total);
        v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(uvec); v03_clear_vec3_rat_(vvec);
        v03_clear_vec3_rat_(norm); v03_clear_vec3_rat_(tbot); v03_clear_vec3_rat_(ttop);
        v03_set_err_(err_buf, err_sz, "out of memory");
        return NULL;
    }

    u64 rc = brep_make_extrude_profile_rat(
        sh, orig, uvec, vvec, norm, tbot, ttop,
        loops, n_loops, bot_face_entity, top_face_entity,
        user_color, user_tag
    );

    v03_free_prof_loops_(loops, n_loops, segs, n_segs_total);
    v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(uvec); v03_clear_vec3_rat_(vvec);
    v03_clear_vec3_rat_(norm); v03_clear_vec3_rat_(tbot); v03_clear_vec3_rat_(ttop);

    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_make_extrude_profile_rat failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_revolve_profile_rat(const char *const orig_n[3], const char *const orig_d[3],
                                           const char *const r_n[3], const char *const r_d[3],
                                           const char *const t_n[3], const char *const t_d[3],
                                           const char *const ax_n[3], const char *const ax_d[3],
                                           const PybProfLoop2D *in_loops, uint32_t n_loops,
                                           const PybProfSeg2D *in_segs, uint32_t n_segs_total,
                                           int32_t angle_kind, int32_t deg_mul_15,
                                           uint32_t q_quads,
                                           const char *t_rem_num, const char *t_rem_den,
                                           uint64_t start_cap_entity, uint64_t end_cap_entity,
                                           uint32_t user_color, uint32_t user_tag,
                                           char *err_buf, size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    BrepBigRat orig[3], rvec[3], tvec[3], avec[3];
    if (!v03_parse_vec3_rat_(orig, orig_n, orig_d)) { v03_set_err_(err_buf, err_sz, "invalid axis_origin"); return NULL; }
    if (!v03_parse_vec3_rat_(rvec, r_n, r_d)) { v03_clear_vec3_rat_(orig); v03_set_err_(err_buf, err_sz, "invalid r_vec"); return NULL; }
    if (!v03_parse_vec3_rat_(tvec, t_n, t_d)) { v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(rvec); v03_set_err_(err_buf, err_sz, "invalid t_vec"); return NULL; }
    if (!v03_parse_vec3_rat_(avec, ax_n, ax_d)) { v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(rvec); v03_clear_vec3_rat_(tvec); v03_set_err_(err_buf, err_sz, "invalid axis_vec"); return NULL; }

    BrepRevolveAngle ang;
    brep_revolve_angle_init(&ang);
    if (angle_kind == (int32_t)BREP_REVOLVE_FULL_360) {
        ang.kind = BREP_REVOLVE_FULL_360;
        ang.deg_mul_15 = 24;
    } else if (angle_kind == (int32_t)BREP_REVOLVE_DEG_MUL_15) {
        ang.kind = BREP_REVOLVE_DEG_MUL_15;
        ang.deg_mul_15 = deg_mul_15;
    } else if (angle_kind == (int32_t)BREP_REVOLVE_CAYLEY_Q) {
        ang.kind = BREP_REVOLVE_CAYLEY_Q;
        ang.q_quads = q_quads;
        BrepBigRat tr;
        if (!v03_parse_rat_(&tr, t_rem_num ? t_rem_num : "0", t_rem_den ? t_rem_den : "1")) {
            brep_revolve_angle_clear(&ang);
            v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(rvec);
            v03_clear_vec3_rat_(tvec); v03_clear_vec3_rat_(avec);
            v03_set_err_(err_buf, err_sz, "invalid Cayley t_rem");
            return NULL;
        }
        br_copy(&ang.t_rem, &tr);
        br_clear(&tr);
    } else {
        brep_revolve_angle_clear(&ang);
        v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(rvec);
        v03_clear_vec3_rat_(tvec); v03_clear_vec3_rat_(avec);
        v03_set_err_(err_buf, err_sz, "invalid revolve angle kind");
        return NULL;
    }

    BrepProfLoop2D *loops = NULL;
    BrepProfSeg2D *segs = NULL;
    if (!v03_build_prof_loops_(in_loops, n_loops, in_segs, n_segs_total, &loops, &segs)) {
        brep_revolve_angle_clear(&ang);
        v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(rvec);
        v03_clear_vec3_rat_(tvec); v03_clear_vec3_rat_(avec);
        v03_set_err_(err_buf, err_sz, "invalid revolve profile loops");
        return NULL;
    }

    BrepShell *sh = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!sh) {
        v03_free_prof_loops_(loops, n_loops, segs, n_segs_total);
        brep_revolve_angle_clear(&ang);
        v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(rvec);
        v03_clear_vec3_rat_(tvec); v03_clear_vec3_rat_(avec);
        v03_set_err_(err_buf, err_sz, "out of memory");
        return NULL;
    }

    u64 rc = brep_make_revolve_profile_rat(
        sh, orig, rvec, tvec, avec, loops, n_loops, &ang,
        start_cap_entity, end_cap_entity, user_color, user_tag
    );

    v03_free_prof_loops_(loops, n_loops, segs, n_segs_total);
    brep_revolve_angle_clear(&ang);
    v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(rvec);
    v03_clear_vec3_rat_(tvec); v03_clear_vec3_rat_(avec);

    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_make_revolve_profile_rat failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        brep_shell_free(sh);
        free(sh);
        return NULL;
    }
    return (void *)sh;
}

PYB_API void *pyb_make_mirror_plane_rat(void *ctx_in,
                                        const void *src_in,
                                        const char *const pt_n[3], const char *const pt_d[3],
                                        const char *const n_n[3], const char *const n_d[3],
                                        int32_t include_original,
                                        uint64_t flags,
                                        char *err_buf, size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!src_in) { v03_set_err_(err_buf, err_sz, "null source shell"); return NULL; }
    BrepBigRat pt[3], nrm[3];
    if (!v03_parse_vec3_rat_(pt, pt_n, pt_d)) { v03_set_err_(err_buf, err_sz, "invalid plane_pt"); return NULL; }
    if (!v03_parse_vec3_rat_(nrm, n_n, n_d)) { v03_clear_vec3_rat_(pt); v03_set_err_(err_buf, err_sz, "invalid plane_n"); return NULL; }

    BrepShell *out = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!out) {
        v03_clear_vec3_rat_(pt); v03_clear_vec3_rat_(nrm);
        v03_set_err_(err_buf, err_sz, "out of memory");
        return NULL;
    }
    u64 rc = brep_make_mirror_plane_rat(
        (BrepCtx *)ctx_in, out, (const BrepShell *)src_in,
        pt, nrm, include_original != 0, flags
    );
    v03_clear_vec3_rat_(pt);
    v03_clear_vec3_rat_(nrm);
    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_make_mirror_plane_rat failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        brep_shell_free(out);
        free(out);
        return NULL;
    }
    return (void *)out;
}

PYB_API void *pyb_make_linear_array_rat(void *ctx_in,
                                        const void *src_in,
                                        uint32_t count,
                                        const char *const step_n[3], const char *const step_d[3],
                                        uint64_t flags,
                                        char *err_buf, size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!src_in || count == 0u) { v03_set_err_(err_buf, err_sz, "invalid src or count"); return NULL; }
    BrepBigRat step[3];
    if (!v03_parse_vec3_rat_(step, step_n, step_d)) { v03_set_err_(err_buf, err_sz, "invalid step"); return NULL; }

    BrepShell *out = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!out) {
        v03_clear_vec3_rat_(step);
        v03_set_err_(err_buf, err_sz, "out of memory");
        return NULL;
    }
    u64 rc = brep_make_linear_array_rat(
        (BrepCtx *)ctx_in, out, (const BrepShell *)src_in,
        count, step, flags
    );
    v03_clear_vec3_rat_(step);
    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_make_linear_array_rat failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        brep_shell_free(out);
        free(out);
        return NULL;
    }
    return (void *)out;
}

PYB_API void *pyb_make_polar_array_rat(void *ctx_in,
                                       const void *src_in,
                                       const char *const orig_n[3], const char *const orig_d[3],
                                       const char *const dir_n[3], const char *const dir_d[3],
                                       uint32_t count,
                                       int32_t offset_num,
                                       int32_t step_num,
                                       uint32_t angle_den,
                                       uint64_t flags,
                                       char *err_buf, size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!src_in || count == 0u || angle_den == 0u) {
        v03_set_err_(err_buf, err_sz, "invalid src, count, or angle_den");
        return NULL;
    }
    BrepBigRat orig[3], dir[3];
    if (!v03_parse_vec3_rat_(orig, orig_n, orig_d)) { v03_set_err_(err_buf, err_sz, "invalid axis_origin"); return NULL; }
    if (!v03_parse_vec3_rat_(dir, dir_n, dir_d)) { v03_clear_vec3_rat_(orig); v03_set_err_(err_buf, err_sz, "invalid axis_dir"); return NULL; }

    BrepShell *out = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!out) {
        v03_clear_vec3_rat_(orig); v03_clear_vec3_rat_(dir);
        v03_set_err_(err_buf, err_sz, "out of memory");
        return NULL;
    }
    u64 rc = brep_make_polar_array_rat(
        (BrepCtx *)ctx_in, out, (const BrepShell *)src_in,
        orig, dir, count, offset_num, step_num, angle_den, flags
    );
    v03_clear_vec3_rat_(orig);
    v03_clear_vec3_rat_(dir);
    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_make_polar_array_rat failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        brep_shell_free(out);
        free(out);
        return NULL;
    }
    return (void *)out;
}

#ifdef PYBREP_HAVE_FLINT_SOLVE

PYB_API void *pyb_make_mirror_plane_alg(void *ctx_in,
                                        void *pool_in,
                                        const void *src_in,
                                        const PybV03AlgHandle pt_in[3],
                                        const PybV03AlgHandle n_in[3],
                                        int32_t include_original,
                                        uint64_t flags,
                                        char *err_buf,
                                        size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!pool_in || !src_in || !pt_in || !n_in) {
        v03_set_err_(err_buf, err_sz, "null argument");
        return NULL;
    }
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    const BrepShell *src = (const BrepShell *)src_in;
    BqAlg vals[6], emb[6];
    for (int i = 0; i < 3; i++) {
        vals[i] = v03_to_bq_alg_(pt_in[i]);
        vals[3 + i] = v03_to_bq_alg_(n_in[i]);
    }
    size_t pfid = 0u;
    if (!bq_alg_unify_many(pool, vals, 6u, &pfid, emb)) {
        v03_set_err_(err_buf, err_sz, "failed to unify mirror plane scalars");
        return NULL;
    }
    const BrepNumField *pnf = pool->fields[pfid];

    BrepNumField joined_nf;
    int used_flint = 0;
    BrepNfElem src_in_j, p_in_j;
    if (!v03_join_fields_general_(&joined_nf, &used_flint, &src_in_j, &p_in_j, &src->nf, pnf)) {
        v03_set_err_(err_buf, err_sz, "failed to join shell field and mirror plane field");
        return NULL;
    }

    BrepShell lifted;
    memset(&lifted, 0, sizeof(lifted));
    const BrepShell *src_use = src;
    if (!nf_fields_equal(&src->nf, &joined_nf)) {
        u64 lrc = v03_shell_lift_to_field_(&lifted, src, &joined_nf, used_flint ? &src_in_j : NULL);
        if (lrc != BREP_OK) {
            if (used_flint) { nfe_clear(&src_in_j); nfe_clear(&p_in_j); }
            nf_clear_field(&joined_nf);
            v03_set_err_(err_buf, err_sz, "failed to lift shell for algebraic mirror");
            return NULL;
        }
        src_use = &lifted;
    }

    u32 dj = joined_nf.deg;
    BrepVec3Nf pt_j, n_j;
    nfe_init(&pt_j.x, dj); nfe_init(&pt_j.y, dj); nfe_init(&pt_j.z, dj);
    nfe_init(&n_j.x, dj);  nfe_init(&n_j.y, dj);  nfe_init(&n_j.z, dj);
    int lift_ok =
        v03_nfe_lift_(&pt_j.x, &joined_nf, pool->elems[emb[0].elem_id], pnf, used_flint ? &p_in_j : NULL) &&
        v03_nfe_lift_(&pt_j.y, &joined_nf, pool->elems[emb[1].elem_id], pnf, used_flint ? &p_in_j : NULL) &&
        v03_nfe_lift_(&pt_j.z, &joined_nf, pool->elems[emb[2].elem_id], pnf, used_flint ? &p_in_j : NULL) &&
        v03_nfe_lift_(&n_j.x,  &joined_nf, pool->elems[emb[3].elem_id], pnf, used_flint ? &p_in_j : NULL) &&
        v03_nfe_lift_(&n_j.y,  &joined_nf, pool->elems[emb[4].elem_id], pnf, used_flint ? &p_in_j : NULL) &&
        v03_nfe_lift_(&n_j.z,  &joined_nf, pool->elems[emb[5].elem_id], pnf, used_flint ? &p_in_j : NULL);

    BrepShell *out = lift_ok ? (BrepShell *)calloc(1u, sizeof(BrepShell)) : NULL;
    u64 rc = !lift_ok ? BREP_ERR_UNSUPPORTED
                      : (out ? brep_make_mirror_plane_nf((BrepCtx *)ctx_in, out, src_use, &pt_j, &n_j,
                                                         include_original != 0, flags)
                             : BREP_ERR_OOM);

    nfe_clear(&pt_j.x); nfe_clear(&pt_j.y); nfe_clear(&pt_j.z);
    nfe_clear(&n_j.x);  nfe_clear(&n_j.y);  nfe_clear(&n_j.z);
    if (src_use == &lifted) brep_shell_free(&lifted);
    if (used_flint) { nfe_clear(&src_in_j); nfe_clear(&p_in_j); }
    nf_clear_field(&joined_nf);

    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_make_mirror_plane_nf failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        if (out) { brep_shell_free(out); free(out); }
        return NULL;
    }
    return (void *)out;
}

PYB_API void *pyb_make_linear_array_alg(void *ctx_in,
                                        void *pool_in,
                                        const void *src_in,
                                        uint32_t count,
                                        const PybV03AlgHandle step_in[3],
                                        uint64_t flags,
                                        char *err_buf,
                                        size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!pool_in || !src_in || !step_in || count == 0u) {
        v03_set_err_(err_buf, err_sz, "invalid argument");
        return NULL;
    }
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    const BrepShell *src = (const BrepShell *)src_in;
    BqAlg vals[3], emb[3];
    for (int i = 0; i < 3; i++) vals[i] = v03_to_bq_alg_(step_in[i]);
    size_t sfid = 0u;
    if (!bq_alg_unify_many(pool, vals, 3u, &sfid, emb)) {
        v03_set_err_(err_buf, err_sz, "failed to unify linear array step");
        return NULL;
    }
    const BrepNumField *snf = pool->fields[sfid];

    BrepNumField joined_nf;
    int used_flint = 0;
    BrepNfElem src_in_j, s_in_j;
    if (!v03_join_fields_general_(&joined_nf, &used_flint, &src_in_j, &s_in_j, &src->nf, snf)) {
        v03_set_err_(err_buf, err_sz, "failed to join shell field and linear array step field");
        return NULL;
    }

    BrepShell lifted;
    memset(&lifted, 0, sizeof(lifted));
    const BrepShell *src_use = src;
    if (!nf_fields_equal(&src->nf, &joined_nf)) {
        u64 lrc = v03_shell_lift_to_field_(&lifted, src, &joined_nf, used_flint ? &src_in_j : NULL);
        if (lrc != BREP_OK) {
            if (used_flint) { nfe_clear(&src_in_j); nfe_clear(&s_in_j); }
            nf_clear_field(&joined_nf);
            v03_set_err_(err_buf, err_sz, "failed to lift shell for algebraic linear array");
            return NULL;
        }
        src_use = &lifted;
    }

    u32 dj = joined_nf.deg;
    BrepVec3Nf step_j;
    nfe_init(&step_j.x, dj); nfe_init(&step_j.y, dj); nfe_init(&step_j.z, dj);
    int lift_ok =
        v03_nfe_lift_(&step_j.x, &joined_nf, pool->elems[emb[0].elem_id], snf, used_flint ? &s_in_j : NULL) &&
        v03_nfe_lift_(&step_j.y, &joined_nf, pool->elems[emb[1].elem_id], snf, used_flint ? &s_in_j : NULL) &&
        v03_nfe_lift_(&step_j.z, &joined_nf, pool->elems[emb[2].elem_id], snf, used_flint ? &s_in_j : NULL);

    BrepShell *out = lift_ok ? (BrepShell *)calloc(1u, sizeof(BrepShell)) : NULL;
    u64 rc = !lift_ok ? BREP_ERR_UNSUPPORTED
                      : (out ? brep_make_linear_array_nf((BrepCtx *)ctx_in, out, src_use, count, &step_j, flags)
                             : BREP_ERR_OOM);

    nfe_clear(&step_j.x); nfe_clear(&step_j.y); nfe_clear(&step_j.z);
    if (src_use == &lifted) brep_shell_free(&lifted);
    if (used_flint) { nfe_clear(&src_in_j); nfe_clear(&s_in_j); }
    nf_clear_field(&joined_nf);

    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_make_linear_array_nf failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        if (out) { brep_shell_free(out); free(out); }
        return NULL;
    }
    return (void *)out;
}

PYB_API void *pyb_make_polar_array_alg(void *ctx_in,
                                       void *pool_in,
                                       const void *src_in,
                                       const PybV03AlgHandle orig_in[3],
                                       const PybV03AlgHandle unit_dir_in[3],
                                       uint32_t count,
                                       int32_t offset_num,
                                       int32_t step_num,
                                       uint32_t angle_den,
                                       uint64_t flags,
                                       char *err_buf,
                                       size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!pool_in || !src_in || !orig_in || !unit_dir_in || count == 0u || angle_den == 0u) {
        v03_set_err_(err_buf, err_sz, "invalid argument");
        return NULL;
    }
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    const BrepShell *src = (const BrepShell *)src_in;
    BqAlg vals[6], emb[6];
    for (int i = 0; i < 3; i++) {
        vals[i] = v03_to_bq_alg_(orig_in[i]);
        vals[3 + i] = v03_to_bq_alg_(unit_dir_in[i]);
    }
    size_t afid = 0u;
    if (!bq_alg_unify_many(pool, vals, 6u, &afid, emb)) {
        v03_set_err_(err_buf, err_sz, "failed to unify polar axis scalars");
        return NULL;
    }
    const BrepNumField *anf = pool->fields[afid];

    BrepNumField joined_nf;
    int used_flint = 0;
    BrepNfElem src_in_j, a_in_j;
    if (!v03_join_fields_general_(&joined_nf, &used_flint, &src_in_j, &a_in_j, &src->nf, anf)) {
        v03_set_err_(err_buf, err_sz, "failed to join shell field and polar axis field");
        return NULL;
    }

    BrepShell lifted;
    memset(&lifted, 0, sizeof(lifted));
    const BrepShell *src_use = src;
    if (!nf_fields_equal(&src->nf, &joined_nf)) {
        u64 lrc = v03_shell_lift_to_field_(&lifted, src, &joined_nf, used_flint ? &src_in_j : NULL);
        if (lrc != BREP_OK) {
            if (used_flint) { nfe_clear(&src_in_j); nfe_clear(&a_in_j); }
            nf_clear_field(&joined_nf);
            v03_set_err_(err_buf, err_sz, "failed to lift shell for algebraic polar array");
            return NULL;
        }
        src_use = &lifted;
    }

    u32 dj = joined_nf.deg;
    BrepVec3Nf orig_j, dir_j;
    nfe_init(&orig_j.x, dj); nfe_init(&orig_j.y, dj); nfe_init(&orig_j.z, dj);
    nfe_init(&dir_j.x, dj);  nfe_init(&dir_j.y, dj);  nfe_init(&dir_j.z, dj);
    int lift_ok =
        v03_nfe_lift_(&orig_j.x, &joined_nf, pool->elems[emb[0].elem_id], anf, used_flint ? &a_in_j : NULL) &&
        v03_nfe_lift_(&orig_j.y, &joined_nf, pool->elems[emb[1].elem_id], anf, used_flint ? &a_in_j : NULL) &&
        v03_nfe_lift_(&orig_j.z, &joined_nf, pool->elems[emb[2].elem_id], anf, used_flint ? &a_in_j : NULL) &&
        v03_nfe_lift_(&dir_j.x,  &joined_nf, pool->elems[emb[3].elem_id], anf, used_flint ? &a_in_j : NULL) &&
        v03_nfe_lift_(&dir_j.y,  &joined_nf, pool->elems[emb[4].elem_id], anf, used_flint ? &a_in_j : NULL) &&
        v03_nfe_lift_(&dir_j.z,  &joined_nf, pool->elems[emb[5].elem_id], anf, used_flint ? &a_in_j : NULL);

    BrepShell *out = lift_ok ? (BrepShell *)calloc(1u, sizeof(BrepShell)) : NULL;
    u64 rc = !lift_ok ? BREP_ERR_UNSUPPORTED
                      : (out ? brep_make_polar_array_nf((BrepCtx *)ctx_in, out, src_use, &orig_j, &dir_j,
                                                        count, offset_num, step_num, angle_den, flags)
                             : BREP_ERR_OOM);

    nfe_clear(&orig_j.x); nfe_clear(&orig_j.y); nfe_clear(&orig_j.z);
    nfe_clear(&dir_j.x);  nfe_clear(&dir_j.y);  nfe_clear(&dir_j.z);
    if (src_use == &lifted) brep_shell_free(&lifted);
    if (used_flint) { nfe_clear(&src_in_j); nfe_clear(&a_in_j); }
    nf_clear_field(&joined_nf);

    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_make_polar_array_nf failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        if (out) { brep_shell_free(out); free(out); }
        return NULL;
    }
    return (void *)out;
}

#endif /* PYBREP_HAVE_FLINT_SOLVE */

PYB_API void *pyb_shell_assemble_v03(const void *a_in, const void *b_in,
                                     char *err_buf, size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!a_in || !b_in) {
        v03_set_err_(err_buf, err_sz, "null shell");
        return NULL;
    }
    const BrepShell *a = (const BrepShell *)a_in;
    const BrepShell *b = (const BrepShell *)b_in;

    BrepNumField joined_nf;
    int used_flint = 0;
    BrepNfElem a_in_j, b_in_j;
    if (!v03_join_fields_general_(&joined_nf, &used_flint, &a_in_j, &b_in_j, &a->nf, &b->nf)) {
        v03_set_err_(err_buf, err_sz, "failed to join number fields for assembly (degree > 16?)");
        return NULL;
    }

    BrepShell *out = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!out) {
        if (used_flint) { nfe_clear(&a_in_j); nfe_clear(&b_in_j); }
        nf_clear_field(&joined_nf);
        v03_set_err_(err_buf, err_sz, "out of memory");
        return NULL;
    }

    u64 rc = BREP_OK;
    if (!used_flint) {
        rc = brep_shell_assemble(out, a, b);
    } else {
        BrepShell la, lb;
        memset(&la, 0, sizeof(la));
        memset(&lb, 0, sizeof(lb));
        rc = v03_shell_lift_to_field_(&la, a, &joined_nf, &a_in_j);
        if (rc == BREP_OK) rc = v03_shell_lift_to_field_(&lb, b, &joined_nf, &b_in_j);
        if (rc == BREP_OK) rc = brep_shell_assemble(out, &la, &lb);
        brep_shell_free(&la);
        brep_shell_free(&lb);
    }

    if (used_flint) { nfe_clear(&a_in_j); nfe_clear(&b_in_j); }
    nf_clear_field(&joined_nf);

    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_shell_assemble failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        brep_shell_free(out);
        free(out);
        return NULL;
    }
    return (void *)out;
}

PYB_API void *pyb_boolean_op_v03(void *ctx_in, const void *a_in, const void *b_in,
                                 uint64_t op, PybCertReportV03 *cert_out) {
    if (cert_out) memset(cert_out, 0, sizeof(*cert_out));
    if (!ctx_in || !a_in || !b_in) {
        if (cert_out) v03_set_err_(cert_out->fail_reason, sizeof(cert_out->fail_reason), "null context or shell");
        return NULL;
    }
    BrepCtx *ctx = (BrepCtx *)ctx_in;
    const BrepShell *a = (const BrepShell *)a_in;
    const BrepShell *b = (const BrepShell *)b_in;

    BrepNumField joined_nf;
    int used_flint = 0;
    BrepNfElem a_in_j, b_in_j;
    if (!v03_join_fields_general_(&joined_nf, &used_flint, &a_in_j, &b_in_j, &a->nf, &b->nf)) {
        if (cert_out) v03_set_err_(cert_out->fail_reason, sizeof(cert_out->fail_reason),
                                   "failed to join number fields for Boolean");
        return NULL;
    }

    BrepShell la, lb;
    memset(&la, 0, sizeof(la));
    memset(&lb, 0, sizeof(lb));
    const BrepShell *a_use = a;
    const BrepShell *b_use = b;
    u64 lrc = BREP_OK;
    if (used_flint) {
        lrc = v03_shell_lift_to_field_(&la, a, &joined_nf, &a_in_j);
        if (lrc == BREP_OK) lrc = v03_shell_lift_to_field_(&lb, b, &joined_nf, &b_in_j);
        a_use = &la;
        b_use = &lb;
    }

    if (lrc != BREP_OK) {
        if (used_flint) { brep_shell_free(&la); brep_shell_free(&lb); nfe_clear(&a_in_j); nfe_clear(&b_in_j); }
        nf_clear_field(&joined_nf);
        if (cert_out) v03_set_err_(cert_out->fail_reason, sizeof(cert_out->fail_reason),
                                   "failed to lift shells into joined primitive field");
        return NULL;
    }

    BrepShell *out = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!out) {
        if (used_flint) { brep_shell_free(&la); brep_shell_free(&lb); nfe_clear(&a_in_j); nfe_clear(&b_in_j); }
        nf_clear_field(&joined_nf);
        if (cert_out) v03_set_err_(cert_out->fail_reason, sizeof(cert_out->fail_reason), "out of memory");
        return NULL;
    }

    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, out, &wit, a_use, b_use, op);
    if (rc != BREP_OK) {
        brep_witness_free(&wit);
        brep_shell_free(out);
        free(out);
        if (used_flint) { brep_shell_free(&la); brep_shell_free(&lb); nfe_clear(&a_in_j); nfe_clear(&b_in_j); }
        nf_clear_field(&joined_nf);
        if (cert_out) {
            char msg[128];
            snprintf(msg, sizeof(msg), "brep_boolean_exec failed: %s", v03_brep_err_name_(rc));
            v03_set_err_(cert_out->fail_reason, sizeof(cert_out->fail_reason), msg);
        }
        return NULL;
    }

    BrepCertReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 crc = brep_cert_check(ctx, &rep, &wit, out, a_use, b_use);
    brep_witness_free(&wit);
    if (used_flint) { brep_shell_free(&la); brep_shell_free(&lb); nfe_clear(&a_in_j); nfe_clear(&b_in_j); }
    nf_clear_field(&joined_nf);

    if (cert_out) {
        cert_out->ok = (crc == BREP_OK && rep.status == BREP_OK) ? 1 : 0;
        cert_out->cond1_uv_partition_ok = rep.cond1_uv_partition_ok ? 1 : 0;
        cert_out->cond2_cross_disjoint_ok = rep.cond2_cross_disjoint_ok ? 1 : 0;
        cert_out->cond3_selection_bijection_ok = rep.cond3_selection_bijection_ok ? 1 : 0;
        cert_out->cond4_manifold_embedded_ok = rep.cond4_manifold_embedded_ok ? 1 : 0;
        cert_out->cond5_infinity_orient_ok = rep.cond5_infinity_orient_ok ? 1 : 0;
        cert_out->used_zero_bignum_fast_path = rep.used_zero_bignum_fast_path ? 1 : 0;
        cert_out->verified_x64_active = rep.verified_x64_active ? 1 : 0;
        cert_out->verified_x64_calls = rep.verified_x64_calls;
        cert_out->x64_distinct_fns = rep.x64_stats.distinct_fns;
        cert_out->x64_fn_mask = rep.x64_stats.fn_mask;
        v03_set_err_(cert_out->fail_reason, sizeof(cert_out->fail_reason), rep.fail_reason);
    }

    if (crc != BREP_OK || rep.status != BREP_OK) {
        brep_shell_free(out);
        free(out);
        return NULL;
    }
    return (void *)out;
}

PYB_API int32_t pyb_export_step_ap214(const void *sh_in,
                                      const char *path,
                                      const char *product_name,
                                      PybV03StepOut *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!sh_in || !path || path[0] == '\0') {
        if (out) v03_set_err_(out->fail_reason, sizeof(out->fail_reason), "invalid shell or path");
        return 0;
    }
    const BrepShell *sh = (const BrepShell *)sh_in;
    const char *pname = (product_name && product_name[0] != '\0') ? product_name : "PyBRepAssembly";
    u64 exp_before = 0ULL, ver_before = 0ULL, exp_after = 0ULL, ver_after = 0ULL;
    brep_step_v2_global_stats(&exp_before, &ver_before);
    u64 erc = brep_export_step_ap214(sh, path, pname);
    brep_step_v2_global_stats(&exp_after, &ver_after);
    if (erc != BREP_OK) {
        if (out) {
            char msg[128];
            snprintf(msg, sizeof(msg), "brep_export_step_ap214 failed: %s", v03_brep_err_name_(erc));
            v03_set_err_(out->fail_reason, sizeof(out->fail_reason), msg);
        }
        return 0;
    }
    BrepStepVerifyReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 vrc = brep_verify_step_watertight(path, sh, &rep);
    int32_t ok = (vrc == BREP_OK && rep.ok &&
                  rep.n_naked_edges == 0u &&
                  rep.n_collapsed_verts == 0u &&
                  rep.n_broken_loops == 0u) ? 1 : 0;
    if (out) {
        out->ok = ok;
        out->n_cartesian_points = rep.n_cartesian_points;
        out->n_vertex_points = rep.n_vertex_points;
        out->n_edge_curves = rep.n_edge_curves;
        out->n_oriented_edges = rep.n_oriented_edges;
        out->n_edge_loops = rep.n_edge_loops;
        out->n_advanced_faces = rep.n_advanced_faces;
        out->n_closed_shells = rep.n_closed_shells;
        out->n_degenerate_edges = rep.n_degenerate_edges;
        out->n_naked_edges = rep.n_naked_edges;
        out->n_broken_loops = rep.n_broken_loops;
        out->n_collapsed_verts = rep.n_collapsed_verts;
        v03_set_err_(out->fail_reason, sizeof(out->fail_reason), rep.fail_reason);
        out->x64_verified = (rep.x64_verified || (ok && ver_after > ver_before)) ? 1u : 0u;
        out->used_export_v2 = (exp_after > exp_before) ? 1u : 0u;
        out->x64_err_code = rep.x64_err_code;
    }
    return ok;
}
