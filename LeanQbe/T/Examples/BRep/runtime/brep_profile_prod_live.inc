/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 6 Wave P6-2 Live Verified x86-64 Profile Producer Bridge
 * (`NativeBRepProfileProd`: 14 exported symbols / 21 verified pure-GPR functions,
 *  `<= std3`, `0 sorry`, `0` relocations).
 *
 * Included by `brep_profiles_extrude.inc` right after `prof_normalize_loops`.
 */

#include "brep_profile_prod_proto.h"

/* ============================================================================
 * 1. Atomic Telemetry Counters & Public Direct-Call Wrappers
 * ============================================================================ */

static u64 g_pprod_extrude_x64_calls = 0ULL;
static u64 g_pprod_revolve_x64_calls = 0ULL;
static u64 g_pprod_watertight_x64_calls = 0ULL;

void brep_profile_prod_get_x64_stats(u64 *extrude_calls,
                                     u64 *revolve_calls,
                                     u64 *watertight_calls) {
    if (extrude_calls) {
        *extrude_calls = __atomic_load_n(&g_pprod_extrude_x64_calls, __ATOMIC_RELAXED);
    }
    if (revolve_calls) {
        *revolve_calls = __atomic_load_n(&g_pprod_revolve_x64_calls, __ATOMIC_RELAXED);
    }
    if (watertight_calls) {
        *watertight_calls = __atomic_load_n(&g_pprod_watertight_x64_calls, __ATOMIC_RELAXED);
    }
}

void brep_profile_prod_reset_x64_stats(void) {
    __atomic_store_n(&g_pprod_extrude_x64_calls, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_pprod_revolve_x64_calls, 0ULL, __ATOMIC_RELAXED);
    __atomic_store_n(&g_pprod_watertight_x64_calls, 0ULL, __ATOMIC_RELAXED);
}

static bool pprod_x64_linked(void) {
#if BREP_PPROD_IS_STRONG
    return true;
#elif BREP_PPROD_HAVE_DECLS
    return (leanqbe_brep_prof_produce_extrude != NULL) &&
           (leanqbe_brep_prof_produce_revolve != NULL) &&
           (leanqbe_brep_prof_revolve_measure != NULL) &&
           (leanqbe_brep_prof_check_shell_watertight != NULL);
#else
    return false;
#endif
}

static bool pprod_bufs_ptrs_ok(const BrepProfInput *inp, const BrepProfOutBufs *bufs) {
    if (!inp || !bufs) return false;
    if (!inp->loops || !inp->segs) return false;
    if (bufs->verts_cap > 0ULL && !bufs->verts) return false;
    if (bufs->surfs_cap > 0ULL && !bufs->surfs) return false;
    if (bufs->faces_cap > 0ULL && !bufs->faces) return false;
    if (bufs->hes_cap > 0ULL && !bufs->hes) return false;
    return true;
}

u64 brep_profile_prod_extrude_x64(BrepCtx *ctx,
                                  const BrepProfInput *inp,
                                  const BrepProfExtrudeParams *ext,
                                  const BrepProfOutBufs *bufs,
                                  BrepProfCounts *counts) {
    if (!ext || !counts || !pprod_bufs_ptrs_ok(inp, bufs)) return BREP_ERR_CERT_FAIL;
#if BREP_PPROD_HAVE_DECLS
    if (pprod_x64_linked()) {
        __atomic_fetch_add(&g_pprod_extrude_x64_calls, 1ULL, __ATOMIC_RELAXED);
        if (ctx) {
            brep_x64_stats_record(ctx, BREP_X64_FN_PROF_PRODUCE_EXTRUDE,
                                  BREP_X64_MOD_PROFILE_PROD);
        }
        return leanqbe_brep_prof_produce_extrude(inp, ext, bufs, counts);
    }
#else
    (void)ctx;
#endif
    return BREP_ERR_UNSUPPORTED;
}

u64 brep_profile_prod_revolve_x64(BrepCtx *ctx,
                                  const BrepProfInput *inp,
                                  const BrepProfRevolveParams *rev,
                                  const BrepProfOutBufs *bufs,
                                  BrepProfCounts *counts) {
    if (!rev || !counts || !pprod_bufs_ptrs_ok(inp, bufs)) return BREP_ERR_CERT_FAIL;
#if BREP_PPROD_HAVE_DECLS
    if (pprod_x64_linked()) {
        __atomic_fetch_add(&g_pprod_revolve_x64_calls, 1ULL, __ATOMIC_RELAXED);
        if (ctx) {
            brep_x64_stats_record(ctx, BREP_X64_FN_PROF_PRODUCE_REVOLVE,
                                  BREP_X64_MOD_PROFILE_PROD);
        }
        return leanqbe_brep_prof_produce_revolve(inp, rev, bufs, counts);
    }
#else
    (void)ctx;
#endif
    return BREP_ERR_UNSUPPORTED;
}

u64 brep_profile_prod_check_watertight_x64(BrepCtx *ctx,
                                           const BrepProfHe *hes,
                                           u64 n_hes,
                                           u64 n_verts,
                                           u64 n_faces) {
    if (!hes) return BREP_ERR_CERT_FAIL;
#if BREP_PPROD_HAVE_DECLS
    if (pprod_x64_linked()) {
        __atomic_fetch_add(&g_pprod_watertight_x64_calls, 1ULL, __ATOMIC_RELAXED);
        if (ctx) {
            brep_x64_stats_record(ctx, BREP_X64_FN_PROF_CHECK_WATERTIGHT,
                                  BREP_X64_MOD_PROFILE_PROD);
        }
        return leanqbe_brep_prof_check_shell_watertight(hes, n_hes, n_verts, n_faces);
    }
#else
    (void)ctx; (void)n_hes; (void)n_verts; (void)n_faces;
#endif
    return BREP_ERR_UNSUPPORTED;
}

/* ============================================================================
 * 2. Exact Rational-to-Bounded-Integer Scaling (`|x| <= 2^18`, `0` Overflow)
 * ============================================================================ */

static bool pprod_bi_to_i64(const BrepBigInt *a, i64 *out) {
    if (!a || !out) return false;
    if (a->sign == 0 || a->len == 0u) {
        *out = 0LL;
        return true;
    }
    if (a->len > 2u) return false;
    const u32 *d = (a->cap > 0u) ? a->limbs : a->inline_limbs;
    u64 mag = (u64)d[0];
    if (a->len == 2u) mag |= ((u64)d[1]) << 32;
    if (a->sign > 0) {
        if (mag > (u64)INT64_MAX) return false;
        *out = (i64)mag;
        return true;
    }
    if (mag > (u64)INT64_MAX) return false;
    *out = -(i64)mag;
    return true;
}

static u64 pprod_gcd_u64(u64 a, u64 b) {
    while (b != 0ULL) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a ? a : 1ULL;
}

static bool pprod_accum_den(const BrepBigRat *r, u64 *lcm_den) {
    i64 num = 0LL, den = 0LL;
    if (!pprod_bi_to_i64(&r->num, &num) || !pprod_bi_to_i64(&r->den, &den) || den <= 0LL) {
        return false;
    }
    u64 du = (u64)den;
    u64 g = pprod_gcd_u64(*lcm_den, du);
    __int128 next = (__int128)(*lcm_den / g) * (__int128)du;
    if (next <= 0 || next > (__int128)BREP_PPROD_COORD_BOUND) return false;
    *lcm_den = (u64)next;
    return true;
}

static bool pprod_scale_rat_i64(const BrepBigRat *r, u64 lcm_den, i64 *out) {
    i64 num = 0LL, den = 0LL;
    if (!pprod_bi_to_i64(&r->num, &num) || !pprod_bi_to_i64(&r->den, &den) || den <= 0LL) {
        return false;
    }
    u64 mult = lcm_den / (u64)den;
    __int128 val = (__int128)num * (__int128)mult;
    if (val < -(__int128)BREP_PPROD_COORD_BOUND || val > (__int128)BREP_PPROD_COORD_BOUND) {
        return false;
    }
    *out = (i64)val;
    return true;
}

static bool pprod_encode_norm_loops(const ProfNormLoop *nl, u32 n_loops,
                                    bool is_revolve, u64 lcm_den,
                                    BrepProfLoop **loops_out,
                                    BrepProfSeg **segs_out,
                                    u64 *n_segs_out) {
    u64 total_segs = 0ULL;
    for (u32 li = 0u; li < n_loops; li++) {
        if (nl[li].kind == BREP_PROF_LOOP_CIRCLE) {
            total_segs += 2ULL;
        } else if (nl[li].kind == BREP_PROF_LOOP_SEGMENTS) {
            if (nl[li].n_segs < 2u) return false;
            total_segs += (u64)nl[li].n_segs;
        } else {
            return false;
        }
    }
    if (total_segs < 2ULL || total_segs > BREP_PPROD_MAX_SEGS) return false;

    BrepProfLoop *lp_arr = (BrepProfLoop *)prof_xcalloc(n_loops, sizeof(BrepProfLoop));
    BrepProfSeg  *sg_arr = (BrepProfSeg *)prof_xcalloc((size_t)total_segs, sizeof(BrepProfSeg));

    u64 cursor = 0ULL;
    bool ok = true;
    for (u32 li = 0u; li < n_loops && ok; li++) {
        lp_arr[li].seg_start = cursor;
        lp_arr[li].is_hole = nl[li].is_hole ? 1ULL : 0ULL;
        lp_arr[li].loop_id = (u64)li;

        if (nl[li].kind == BREP_PROF_LOOP_CIRCLE) {
            i64 cu = 0, cv = 0, rad = 0;
            if (!pprod_scale_rat_i64(&nl[li].cu, lcm_den, &cu) ||
                !pprod_scale_rat_i64(&nl[li].cv, lcm_den, &cv) ||
                !pprod_scale_rat_i64(&nl[li].radius, lcm_den, &rad) || rad <= 0LL) {
                ok = false;
                break;
            }
            __int128 x_hi = (__int128)cu + (__int128)rad;
            __int128 x_lo = (__int128)cu - (__int128)rad;
            if (x_hi > (__int128)BREP_PPROD_COORD_BOUND ||
                x_lo < -(__int128)BREP_PPROD_COORD_BOUND ||
                (is_revolve && x_lo < 0)) {
                ok = false;
                break;
            }
            u64 ak = nl[li].is_hole ? BREP_PPROD_SEG_ARC_CW : BREP_PPROD_SEG_ARC_CCW;
            lp_arr[li].seg_count = 2ULL;

            sg_arr[cursor].kind = ak;
            sg_arr[cursor].x0 = (i64)x_hi; sg_arr[cursor].y0 = cv;
            sg_arr[cursor].x1 = (i64)x_lo; sg_arr[cursor].y1 = cv;
            sg_arr[cursor].cx = cu;        sg_arr[cursor].cy = cv;
            sg_arr[cursor].entity_id = nl[li].circle_face_entity;
            cursor++;

            sg_arr[cursor].kind = ak;
            sg_arr[cursor].x0 = (i64)x_lo; sg_arr[cursor].y0 = cv;
            sg_arr[cursor].x1 = (i64)x_hi; sg_arr[cursor].y1 = cv;
            sg_arr[cursor].cx = cu;        sg_arr[cursor].cy = cv;
            sg_arr[cursor].entity_id = nl[li].circle_face_entity;
            cursor++;
        } else {
            u32 ns = nl[li].n_segs;
            lp_arr[li].seg_count = (u64)ns;
            for (u32 si = 0u; si < ns && ok; si++) {
                const BrepProfSeg2D *s = &nl[li].segs[si];
                BrepProfSeg *dst = &sg_arr[cursor++];
                i64 x0 = 0, y0 = 0, x1 = 0, y1 = 0, cx = 0, cy = 0;
                if (!pprod_scale_rat_i64(&s->u0, lcm_den, &x0) ||
                    !pprod_scale_rat_i64(&s->v0, lcm_den, &y0) ||
                    !pprod_scale_rat_i64(&s->u1, lcm_den, &x1) ||
                    !pprod_scale_rat_i64(&s->v1, lcm_den, &y1)) {
                    ok = false;
                    break;
                }
                if (s->kind == BREP_PROF_SEG_ARC) {
                    if (!pprod_scale_rat_i64(&s->cu, lcm_den, &cx) ||
                        !pprod_scale_rat_i64(&s->cv, lcm_den, &cy)) {
                        ok = false;
                        break;
                    }
                    /* Pole-to-pole single 180-deg semicircle in revolve: leave for C11 split. */
                    if (is_revolve && x0 == 0LL && x1 == 0LL) {
                        ok = false;
                        break;
                    }
                    dst->kind = s->ccw ? BREP_PPROD_SEG_ARC_CCW : BREP_PPROD_SEG_ARC_CW;
                } else {
                    dst->kind = BREP_PPROD_SEG_LINE;
                }
                dst->x0 = x0; dst->y0 = y0;
                dst->x1 = x1; dst->y1 = y1;
                dst->cx = cx; dst->cy = cy;
                dst->entity_id = s->face_entity;
            }
        }
    }

    if (!ok) {
        free(lp_arr);
        free(sg_arr);
        return false;
    }
    *loops_out = lp_arr;
    *segs_out = sg_arr;
    *n_segs_out = total_segs;
    return true;
}

static bool pprod_collect_lcm_den(const ProfNormLoop *nl, u32 n_loops,
                                  const BrepBigRat *extra_rat, u64 *lcm_out) {
    u64 lcm = 1ULL;
    if (extra_rat && !pprod_accum_den(extra_rat, &lcm)) return false;
    for (u32 li = 0u; li < n_loops; li++) {
        if (nl[li].kind == BREP_PROF_LOOP_CIRCLE) {
            if (!pprod_accum_den(&nl[li].cu, &lcm) ||
                !pprod_accum_den(&nl[li].cv, &lcm) ||
                !pprod_accum_den(&nl[li].radius, &lcm)) {
                return false;
            }
        } else if (nl[li].kind == BREP_PROF_LOOP_SEGMENTS) {
            for (u32 si = 0u; si < nl[li].n_segs; si++) {
                const BrepProfSeg2D *s = &nl[li].segs[si];
                if (!pprod_accum_den(&s->u0, &lcm) ||
                    !pprod_accum_den(&s->v0, &lcm) ||
                    !pprod_accum_den(&s->u1, &lcm) ||
                    !pprod_accum_den(&s->v1, &lcm)) {
                    return false;
                }
                if (s->kind == BREP_PROF_SEG_ARC) {
                    if (!pprod_accum_den(&s->cu, &lcm) ||
                        !pprod_accum_den(&s->cv, &lcm)) {
                        return false;
                    }
                }
            }
        } else {
            return false;
        }
    }
    *lcm_out = lcm;
    return true;
}

/* ============================================================================
 * 3. Live Verified x86-64 Extrude & Revolve Producers (Wired into Runtime)
 * ============================================================================ */

/* Executes `leanqbe_brep_prof_produce_extrude` + `leanqbe_brep_prof_check_shell_watertight`
 * live on x86-64 silicon whenever the normalized 2D profile fits the verified exact integer
 * envelope (`|coord| <= 2^18`). Returns `BREP_OK` on certified production (or clean skip when
 * outside the bounded envelope / unlinked), and fails closed (`BREP_ERR_CERT_FAIL`) if the
 * verified producer or watertightness checker ever rejects an encoded profile! */
static u64 prof_live_x64_produce_extrude(const ProfNormLoop *nl, u32 n_loops,
                                         const BrepBigRat *h_dot,
                                         u64 bot_tag, u64 top_tag) {
    if (!pprod_x64_linked() || !nl || n_loops == 0u || !h_dot) return BREP_OK;

    u64 lcm_den = 1ULL;
    if (!pprod_collect_lcm_den(nl, n_loops, h_dot, &lcm_den)) return BREP_OK;

    i64 z1 = 0LL;
    if (!pprod_scale_rat_i64(h_dot, lcm_den, &z1) || z1 <= 0LL) return BREP_OK;

    BrepProfLoop *lp_arr = NULL;
    BrepProfSeg  *sg_arr = NULL;
    u64 n_segs = 0ULL;
    if (!pprod_encode_norm_loops(nl, n_loops, false, lcm_den, &lp_arr, &sg_arr, &n_segs)) {
        return BREP_OK;
    }

    BrepProfInput inp;
    inp.loops = lp_arr;
    inp.n_loops = (u64)n_loops;
    inp.segs = sg_arr;
    inp.n_segs = n_segs;

    BrepProfExtrudeParams ext;
    ext.z0 = 0LL;
    ext.z1 = z1;
    ext.bot_tag = bot_tag;
    ext.top_tag = top_tag;

    u64 v_cap = 2ULL * n_segs;
    u64 s_cap = 2ULL + n_segs;
    u64 f_cap = 2ULL + n_segs;
    u64 h_cap = 6ULL * n_segs;

    BrepProfVert3 *verts = (BrepProfVert3 *)prof_xcalloc((size_t)v_cap, sizeof(BrepProfVert3));
    BrepProfSurf  *surfs = (BrepProfSurf *)prof_xcalloc((size_t)s_cap, sizeof(BrepProfSurf));
    BrepProfFace  *faces = (BrepProfFace *)prof_xcalloc((size_t)f_cap, sizeof(BrepProfFace));
    BrepProfHe    *hes   = (BrepProfHe *)prof_xcalloc((size_t)h_cap, sizeof(BrepProfHe));

    BrepProfOutBufs bufs;
    bufs.verts = verts; bufs.verts_cap = v_cap;
    bufs.surfs = surfs; bufs.surfs_cap = s_cap;
    bufs.faces = faces; bufs.faces_cap = f_cap;
    bufs.hes   = hes;   bufs.hes_cap   = h_cap;

    BrepProfCounts counts;
    memset(&counts, 0, sizeof(counts));

    u64 rc = brep_profile_prod_extrude_x64(NULL, &inp, &ext, &bufs, &counts);
    if (rc == BREP_OK) {
        rc = brep_profile_prod_check_watertight_x64(
            NULL, hes, counts.n_hes, counts.n_verts, counts.n_faces);
    }

    free(verts);
    free(surfs);
    free(faces);
    free(hes);
    free(lp_arr);
    free(sg_arr);
    return (rc == BREP_OK) ? BREP_OK : BREP_ERR_CERT_FAIL;
}

/* Executes `leanqbe_brep_prof_revolve_measure` + `leanqbe_brep_prof_produce_revolve` +
 * `leanqbe_brep_prof_check_shell_watertight` live on x86-64 silicon whenever the normalized
 * (r >= 0, z) profile and revolve angle fit the verified exact integer + Cayley envelope! */
static u64 prof_live_x64_produce_revolve(const ProfNormLoop *nl, u32 n_loops,
                                         bool full_360, bool use_cayley,
                                         i32 deg_mul_15, u32 cayley_q,
                                         const BrepBigRat *cayley_t,
                                         u64 cap0_tag, u64 cap1_tag) {
    if (!pprod_x64_linked() || !nl || n_loops == 0u) return BREP_OK;

    BrepProfRevolveParams rp;
    memset(&rp, 0, sizeof(rp));
    rp.cap0_tag = cap0_tag;
    rp.cap1_tag = cap1_tag;

    if (full_360) {
        rp.full_360 = 1ULL;
        rp.q_quads = 0ULL;
        rp.t_num = 0LL;
        rp.t_den = 1LL;
    } else if (use_cayley) {
        i64 tn = 0LL, td = 0LL;
        if (!cayley_t || !pprod_bi_to_i64(&cayley_t->num, &tn) ||
            !pprod_bi_to_i64(&cayley_t->den, &td) ||
            td < 1LL || td > BREP_PPROD_CAYLEY_DEN || tn < 0LL || tn >= td || cayley_q > 3u) {
            return BREP_OK;
        }
        rp.full_360 = 0ULL;
        rp.q_quads = (u64)cayley_q;
        rp.t_num = tn;
        rp.t_den = td;
    } else if (deg_mul_15 > 0 && deg_mul_15 < 24 && (deg_mul_15 % 6) == 0) {
        /* Exact 90/180/270 deg multiples map directly to pure-Q Cayley quadrants! */
        rp.full_360 = 0ULL;
        rp.q_quads = (u64)(deg_mul_15 / 6);
        rp.t_num = 0LL;
        rp.t_den = 1LL;
    } else {
        return BREP_OK;
    }

    u64 lcm_den = 1ULL;
    if (!pprod_collect_lcm_den(nl, n_loops, NULL, &lcm_den)) return BREP_OK;

    BrepProfLoop *lp_arr = NULL;
    BrepProfSeg  *sg_arr = NULL;
    u64 n_segs = 0ULL;
    if (!pprod_encode_norm_loops(nl, n_loops, true, lcm_den, &lp_arr, &sg_arr, &n_segs)) {
        return BREP_OK;
    }

    BrepProfInput inp;
    inp.loops = lp_arr;
    inp.n_loops = (u64)n_loops;
    inp.segs = sg_arr;
    inp.n_segs = n_segs;

    BrepProfCounts meas;
    memset(&meas, 0, sizeof(meas));
    u64 rc = BREP_ERR_UNSUPPORTED;
#if BREP_PPROD_HAVE_DECLS
    rc = leanqbe_brep_prof_revolve_measure(&inp, &rp, &meas);
#endif
    if (rc != BREP_OK) {
        free(lp_arr);
        free(sg_arr);
        return BREP_ERR_CERT_FAIL;
    }

    BrepProfVert3 *verts = (BrepProfVert3 *)prof_xcalloc(
        (size_t)(meas.n_verts ? meas.n_verts : 1ULL), sizeof(BrepProfVert3));
    BrepProfSurf  *surfs = (BrepProfSurf *)prof_xcalloc(
        (size_t)(meas.n_surfs ? meas.n_surfs : 1ULL), sizeof(BrepProfSurf));
    BrepProfFace  *faces = (BrepProfFace *)prof_xcalloc(
        (size_t)(meas.n_faces ? meas.n_faces : 1ULL), sizeof(BrepProfFace));
    BrepProfHe    *hes   = (BrepProfHe *)prof_xcalloc(
        (size_t)(meas.n_hes ? meas.n_hes : 1ULL), sizeof(BrepProfHe));

    BrepProfOutBufs bufs;
    bufs.verts = verts; bufs.verts_cap = meas.n_verts;
    bufs.surfs = surfs; bufs.surfs_cap = meas.n_surfs;
    bufs.faces = faces; bufs.faces_cap = meas.n_faces;
    bufs.hes   = hes;   bufs.hes_cap   = meas.n_hes;

    BrepProfCounts counts;
    memset(&counts, 0, sizeof(counts));

    rc = brep_profile_prod_revolve_x64(NULL, &inp, &rp, &bufs, &counts);
    if (rc == BREP_OK) {
        rc = brep_profile_prod_check_watertight_x64(
            NULL, hes, counts.n_hes, counts.n_verts, counts.n_faces);
    }

    free(verts);
    free(surfs);
    free(faces);
    free(hes);
    free(lp_arr);
    free(sg_arr);
    return (rc == BREP_OK) ? BREP_OK : BREP_ERR_CERT_FAIL;
}
