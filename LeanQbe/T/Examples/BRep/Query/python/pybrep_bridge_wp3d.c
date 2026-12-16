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
 * 3. General Primitive-Field Homomorphism Shell Lifting (`BREP_NF_PRIMITIVE`)
 * ============================================================================ */

int v03_nfe_lift_(BrepNfElem *dst, const BrepNumField *dst_nf,
                  const BrepNfElem *src, const BrepNumField *src_nf,
                  const BrepNfElem *alpha_in_dst) {
    if (alpha_in_dst != NULL) {
        BrepNfElem lifted;
        bq_nfe_horner_eval_(&lifted, dst_nf, src, alpha_in_dst);
        nfe_copy(dst, &lifted);
        nfe_clear(&lifted);
        return 1;
    }
    return nfe_embed_field(dst, dst_nf, src, src_nf) ? 1 : 0;
}

static int v03_vec3_lift_(BrepVec3Nf *dst, const BrepNumField *dst_nf,
                          const BrepVec3Nf *src, const BrepNumField *src_nf,
                          const BrepNfElem *alpha_in_dst) {
    return v03_nfe_lift_(&dst->x, dst_nf, &src->x, src_nf, alpha_in_dst) &&
           v03_nfe_lift_(&dst->y, dst_nf, &src->y, src_nf, alpha_in_dst) &&
           v03_nfe_lift_(&dst->z, dst_nf, &src->z, src_nf, alpha_in_dst);
}

static void v03_ra_init_(BrepRealAlg *ra, u32 deg) {
    memset(ra, 0, sizeof(*ra));
    ra->is_nf = true;
    nfe_init(&ra->val, deg);
    br_init(&ra->lo);
    br_init(&ra->hi);
}

static u64 v03_ra_lift_(BrepRealAlg *dst, const BrepNumField *dst_nf,
                        const BrepRealAlg *src, const BrepNumField *src_nf,
                        const BrepNfElem *alpha_in_dst) {
    dst->is_nf = src->is_nf;
    if (!v03_nfe_lift_(&dst->val, dst_nf, &src->val, src_nf, alpha_in_dst)) {
        return BREP_ERR_UNSUPPORTED;
    }
    if (!src->is_nf && src->poly) {
        BrepPoly1 *p = (BrepPoly1 *)calloc(1u, sizeof(BrepPoly1));
        if (!p) return BREP_ERR_OOM;
        p->deg = src->poly->deg;
        p->alloc_deg = src->poly->deg;
        for (i32 i = 0; i <= src->poly->deg; i++) {
            nfe_init(&p->c[i], dst_nf->deg);
            if (!v03_nfe_lift_(&p->c[i], dst_nf, &src->poly->c[i], src_nf, alpha_in_dst)) {
                for (i32 k = 0; k <= i; k++) nfe_clear(&p->c[k]);
                free(p);
                return BREP_ERR_UNSUPPORTED;
            }
        }
        dst->poly = p;
    } else {
        dst->poly = NULL;
    }
    br_copy(&dst->lo, &src->lo);
    br_copy(&dst->hi, &src->hi);
    dst->sgn_lo = src->sgn_lo;
    dst->sgn_hi = src->sgn_hi;
    return BREP_OK;
}

static void v03_surf_init_(BrepSurf *s, u32 deg) {
    memset(s, 0, sizeof(*s));
    nfe_init(&s->origin.x, deg); nfe_init(&s->origin.y, deg); nfe_init(&s->origin.z, deg);
    nfe_init(&s->e1.x, deg);     nfe_init(&s->e1.y, deg);     nfe_init(&s->e1.z, deg);
    nfe_init(&s->e2.x, deg);     nfe_init(&s->e2.y, deg);     nfe_init(&s->e2.z, deg);
    nfe_init(&s->axis.x, deg);   nfe_init(&s->axis.y, deg);   nfe_init(&s->axis.z, deg);
    nfe_init(&s->r_major, deg);
    nfe_init(&s->r_minor, deg);
    nfe_init(&s->z0, deg);
    nfe_init(&s->z1, deg);
    for (int i = 0; i < 10; i++) nfe_init(&s->imp_q[i], deg);
}

u64 v03_shell_lift_to_field_(BrepShell *out,
                                    const BrepShell *in,
                                    const BrepNumField *dst_nf,
                                    const BrepNfElem *alpha_in_dst) {
    if (!out || !in || !dst_nf) return BREP_ERR_DEGENERATE;
    brep_shell_init_field(out, dst_nf);
    u32 d = out->nf.deg;

    if (in->n_surfs > 0u) {
        out->surfs = (BrepSurf *)calloc(in->n_surfs, sizeof(BrepSurf));
        if (!out->surfs) {
            brep_shell_free(out);
            return BREP_ERR_OOM;
        }
        out->cap_surfs = in->n_surfs;
        out->n_surfs = in->n_surfs;
        for (u32 i = 0u; i < in->n_surfs; i++) {
            BrepSurf *ds = &out->surfs[i];
            const BrepSurf *ss = &in->surfs[i];
            v03_surf_init_(ds, d);
            ds->kind = ss->kind;
            ds->orient = ss->orient;
            ds->certified = ss->certified;
            int ok_s =
                v03_vec3_lift_(&ds->origin, &out->nf, &ss->origin, &in->nf, alpha_in_dst) &&
                v03_vec3_lift_(&ds->e1, &out->nf, &ss->e1, &in->nf, alpha_in_dst) &&
                v03_vec3_lift_(&ds->e2, &out->nf, &ss->e2, &in->nf, alpha_in_dst) &&
                v03_vec3_lift_(&ds->axis, &out->nf, &ss->axis, &in->nf, alpha_in_dst) &&
                v03_nfe_lift_(&ds->r_major, &out->nf, &ss->r_major, &in->nf, alpha_in_dst) &&
                v03_nfe_lift_(&ds->r_minor, &out->nf, &ss->r_minor, &in->nf, alpha_in_dst) &&
                v03_nfe_lift_(&ds->z0, &out->nf, &ss->z0, &in->nf, alpha_in_dst) &&
                v03_nfe_lift_(&ds->z1, &out->nf, &ss->z1, &in->nf, alpha_in_dst);
            ds->hemi = ss->hemi;
            ds->minor_quad = ss->minor_quad;
            ds->quad_idx = ss->quad_idx;
            for (int q = 0; q < 10 && ok_s; q++) {
                ok_s = v03_nfe_lift_(&ds->imp_q[q], &out->nf, &ss->imp_q[q], &in->nf, alpha_in_dst);
            }
            if (!ok_s) {
                brep_shell_free(out);
                return BREP_ERR_UNSUPPORTED;
            }
            ds->proxy = ss->proxy;
            ds->bbox = ss->bbox;
        }
    }

    if (in->n_faces > 0u) {
        out->faces = (BrepFace *)calloc(in->n_faces, sizeof(BrepFace));
        if (!out->faces) {
            brep_shell_free(out);
            return BREP_ERR_OOM;
        }
        out->cap_faces = in->n_faces;
        out->n_faces = in->n_faces;
        for (u32 fi = 0u; fi < in->n_faces; fi++) {
            BrepFace *df = &out->faces[fi];
            const BrepFace *sf = &in->faces[fi];
            memset(df, 0, sizeof(*df));
            br_init(&df->wit_u);
            br_init(&df->wit_v);
            nfe_init(&df->wit_pt3.x, d);
            nfe_init(&df->wit_pt3.y, d);
            nfe_init(&df->wit_pt3.z, d);

            df->surf_id = sf->surf_id;
            df->orient = sf->orient;
            df->sheet_id = sf->sheet_id;
            df->origin_shell = sf->origin_shell;
            df->origin_face = sf->origin_face;
            df->user_face_entity = sf->user_face_entity;
            df->user_color = sf->user_color;
            df->user_tag = sf->user_tag;
            br_copy(&df->wit_u, &sf->wit_u);
            br_copy(&df->wit_v, &sf->wit_v);
            if (!v03_vec3_lift_(&df->wit_pt3, &out->nf, &sf->wit_pt3, &in->nf, alpha_in_dst)) {
                brep_shell_free(out);
                return BREP_ERR_UNSUPPORTED;
            }
            df->bbox = sf->bbox;

            if (sf->n_loops > 0u) {
                df->loops = (BrepUvLoop *)calloc(sf->n_loops, sizeof(BrepUvLoop));
                if (!df->loops) {
                    brep_shell_free(out);
                    return BREP_ERR_OOM;
                }
                df->cap_loops = sf->n_loops;
                df->n_loops = sf->n_loops;
                for (u32 li = 0u; li < sf->n_loops; li++) {
                    BrepUvLoop *dl = &df->loops[li];
                    const BrepUvLoop *sl = &sf->loops[li];
                    dl->is_hole = sl->is_hole;
                    if (sl->n_segs > 0u) {
                        dl->segs = (BrepUvSeg *)calloc(sl->n_segs, sizeof(BrepUvSeg));
                        if (!dl->segs) {
                            brep_shell_free(out);
                            return BREP_ERR_OOM;
                        }
                        dl->cap_segs = sl->n_segs;
                        dl->n_segs = sl->n_segs;
                        for (u32 si = 0u; si < sl->n_segs; si++) {
                            BrepUvSeg *de = &dl->segs[si];
                            const BrepUvSeg *se = &sl->segs[si];
                            de->kind = se->kind;
                            v03_ra_init_(&de->u0, d);
                            v03_ra_init_(&de->v0, d);
                            v03_ra_init_(&de->u1, d);
                            v03_ra_init_(&de->v1, d);
                            v03_ra_init_(&de->mid_val, d);
                            br_init(&de->mid_param);
                            br_init(&de->mid_lo);
                            br_init(&de->mid_hi);

                            u64 rrc = v03_ra_lift_(&de->u0, &out->nf, &se->u0, &in->nf, alpha_in_dst);
                            if (rrc == BREP_OK) rrc = v03_ra_lift_(&de->v0, &out->nf, &se->v0, &in->nf, alpha_in_dst);
                            if (rrc == BREP_OK) rrc = v03_ra_lift_(&de->u1, &out->nf, &se->u1, &in->nf, alpha_in_dst);
                            if (rrc == BREP_OK) rrc = v03_ra_lift_(&de->v1, &out->nf, &se->v1, &in->nf, alpha_in_dst);
                            if (rrc != BREP_OK) {
                                brep_shell_free(out);
                                return rrc;
                            }
                            if (se->curve_g) {
                                BrepPoly2 *g = (BrepPoly2 *)calloc(1u, sizeof(BrepPoly2));
                                if (!g) {
                                    brep_shell_free(out);
                                    return BREP_ERR_OOM;
                                }
                                g->deg_u = se->curve_g->deg_u;
                                g->deg_v = se->curve_g->deg_v;
                                g->alloc_u = se->curve_g->deg_u;
                                g->alloc_v = se->curve_g->deg_v;
                                int g_ok = 1;
                                for (i32 iu = 0; iu <= se->curve_g->deg_u; iu++) {
                                    for (i32 iv = 0; iv <= se->curve_g->deg_v; iv++) {
                                        nfe_init(&g->c[iu][iv], d);
                                        if (g_ok && !v03_nfe_lift_(&g->c[iu][iv], &out->nf,
                                                                   &se->curve_g->c[iu][iv], &in->nf,
                                                                   alpha_in_dst)) {
                                            g_ok = 0;
                                        }
                                    }
                                }
                                de->curve_g = g;
                                if (!g_ok) {
                                    brep_shell_free(out);
                                    return BREP_ERR_UNSUPPORTED;
                                }
                            }
                            de->u_monotone = se->u_monotone;
                            br_copy(&de->mid_param, &se->mid_param);
                            rrc = v03_ra_lift_(&de->mid_val, &out->nf, &se->mid_val, &in->nf, alpha_in_dst);
                            if (rrc != BREP_OK) {
                                brep_shell_free(out);
                                return rrc;
                            }
                            br_copy(&de->mid_lo, &se->mid_lo);
                            br_copy(&de->mid_hi, &se->mid_hi);
                            de->alg_branch_rank = se->alg_branch_rank;
                            de->geom_curve_id = UINT32_MAX;
                            de->curve_reversed = se->curve_reversed;
                            de->src_vert_id = UINT32_MAX;
                            de->dst_vert_id = UINT32_MAX;
                            de->uv_box = se->uv_box;
                        }
                    }
                }
            }
        }
    }

    u64 rc = brep_shell_finalize(out);
    if (rc != BREP_OK) {
        brep_shell_free(out);
    }
    return rc;
}

/* Join two BrepNumFields using fast nf_join_fields first, falling back to
 * flint_nf_join_primitive (returning alpha_in_joined & beta_in_joined!). */
int v03_join_fields_general_(BrepNumField *joined_out,
                                    int *used_flint_out,
                                    BrepNfElem *a_in_j_out,
                                    BrepNfElem *b_in_j_out,
                                    const BrepNumField *fa,
                                    const BrepNumField *fb) {
    memset(joined_out, 0, sizeof(*joined_out));
    memset(a_in_j_out, 0, sizeof(*a_in_j_out));
    memset(b_in_j_out, 0, sizeof(*b_in_j_out));
    *used_flint_out = 0;

    if (nf_join_fields(joined_out, fa, fb)) {
        return 1;
    }
#if defined(PYBREP_HAVE_FLINT_SOLVE) && BQ_HAS_NF_PRIMITIVE
    FlintNfField ffa, ffb;
    FlintNfJoinOut jout;
    memset(&ffa, 0, sizeof(ffa));
    memset(&ffb, 0, sizeof(ffb));
    memset(&jout, 0, sizeof(jout));
    if (!bq_nf_to_flint_field_(&ffa, fa) || !bq_nf_to_flint_field_(&ffb, fb)) {
        bq_flint_field_clear_(&ffa);
        bq_flint_field_clear_(&ffb);
        return 0;
    }
    int jrc = flint_nf_join_primitive(&ffa, &ffb, &jout);
    bq_flint_field_clear_(&ffa);
    bq_flint_field_clear_(&ffb);
    if (jrc != FLINT_SOLVE_OK || !jout.a_in_joined || !jout.b_in_joined) {
        flint_nf_join_free(&jout);
        return 0;
    }
    if (!bq_flint_field_to_nf_(joined_out, &jout.joined)) {
        flint_nf_join_free(&jout);
        return 0;
    }
    u32 d = joined_out->deg;
    nfe_init(a_in_j_out, d);
    nfe_init(b_in_j_out, d);
    int ok = 1;
    for (u32 c = 0u; c < d; c++) {
        BrepBigRat r1, r2;
        br_init(&r1);
        br_init(&r2);
        if (!bq_flint_bigrat_to_br_(&r1, &jout.a_in_joined[c]) ||
            !bq_flint_bigrat_to_br_(&r2, &jout.b_in_joined[c])) {
            br_clear(&r1);
            br_clear(&r2);
            ok = 0;
            break;
        }
        br_copy(bq_nfe_at(a_in_j_out, c), &r1);
        br_copy(bq_nfe_at(b_in_j_out, c), &r2);
        br_clear(&r1);
        br_clear(&r2);
    }
    flint_nf_join_free(&jout);
    if (!ok) {
        nfe_clear(a_in_j_out);
        nfe_clear(b_in_j_out);
        nf_clear_field(joined_out);
        return 0;
    }
    *used_flint_out = 1;
    return 1;
#else
    return 0;
#endif
}


/* ============================================================================
 * 6. Exact Rigid `SO(3) x R^3` Transform, Assembly, Certified Boolean v03, STEP AP214
 * ============================================================================ */

static int v03_check_so3_exact_(const BrepNumField *nf, const BrepNfElem R[3][3],
                                char *err_buf, size_t err_sz) {
    u32 d = nf->deg;
    BrepNfElem one, acc, prod, diff;
    nfe_init(&one, d); nfe_init(&acc, d); nfe_init(&prod, d); nfe_init(&diff, d);
    nfe_set_i64(&one, d, 1, 1);

    int ok = 1;
    /* Check R^T * R == I */
    for (int i = 0; i < 3 && ok; i++) {
        for (int j = 0; j < 3 && ok; j++) {
            nfe_set_i64(&acc, d, 0, 1);
            for (int k = 0; k < 3; k++) {
                nfe_mul(&prod, nf, &R[k][i], &R[k][j]);
                nfe_add(&acc, nf, &acc, &prod);
            }
            if (i == j) {
                nfe_sub(&diff, nf, &acc, &one);
                if (!nfe_is_zero(&diff)) {
                    v03_set_err_(err_buf, err_sz, "rotation matrix fails exact R^T R = I (diagonal != 1)");
                    ok = 0;
                }
            } else {
                if (!nfe_is_zero(&acc)) {
                    v03_set_err_(err_buf, err_sz, "rotation matrix fails exact R^T R = I (off-diagonal != 0)");
                    ok = 0;
                }
            }
        }
    }

    /* Check det(R) == +1 */
    if (ok) {
        BrepNfElem m0, m1, m2, t0, t1, t2, det;
        nfe_init(&m0, d); nfe_init(&m1, d); nfe_init(&m2, d);
        nfe_init(&t0, d); nfe_init(&t1, d); nfe_init(&t2, d);
        nfe_init(&det, d);

        nfe_mul(&t0, nf, &R[1][1], &R[2][2]);
        nfe_mul(&t1, nf, &R[1][2], &R[2][1]);
        nfe_sub(&m0, nf, &t0, &t1);

        nfe_mul(&t0, nf, &R[1][0], &R[2][2]);
        nfe_mul(&t1, nf, &R[1][2], &R[2][0]);
        nfe_sub(&m1, nf, &t0, &t1);

        nfe_mul(&t0, nf, &R[1][0], &R[2][1]);
        nfe_mul(&t1, nf, &R[1][1], &R[2][0]);
        nfe_sub(&m2, nf, &t0, &t1);

        nfe_mul(&t0, nf, &R[0][0], &m0);
        nfe_mul(&t1, nf, &R[0][1], &m1);
        nfe_mul(&t2, nf, &R[0][2], &m2);
        nfe_sub(&det, nf, &t0, &t1);
        nfe_add(&det, nf, &det, &t2);
        nfe_sub(&diff, nf, &det, &one);
        if (!nfe_is_zero(&diff)) {
            v03_set_err_(err_buf, err_sz, "rotation matrix fails exact det(R) = +1");
            ok = 0;
        }

        nfe_clear(&m0); nfe_clear(&m1); nfe_clear(&m2);
        nfe_clear(&t0); nfe_clear(&t1); nfe_clear(&t2);
        nfe_clear(&det);
    }

    nfe_clear(&one); nfe_clear(&acc); nfe_clear(&prod); nfe_clear(&diff);
    return ok;
}

#ifdef PYBREP_HAVE_FLINT_SOLVE

/* Exact rigid transformation of `sh_in` by SO(3) matrix `rot[9]` (row-major) + `trans[3]`
 * stored in `BqAlgPool`. Automatically simplifies pure-rational transforms to BREP_NF_Q and
 * joins general BREP_NF_PRIMITIVE fields up to degree 16 via `flint_nf_join_primitive`. */
PYB_API void *pyb_shell_transform_rigid_alg(void *pool_in,
                                            const void *sh_in,
                                            const PybV03AlgHandle rot_in[9],
                                            const PybV03AlgHandle trans_in[3],
                                            char *err_buf,
                                            size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!pool_in || !sh_in || !rot_in || !trans_in) {
        v03_set_err_(err_buf, err_sz, "null pool, shell, rot, or trans");
        return NULL;
    }
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    const BrepShell *in = (const BrepShell *)sh_in;

    BqAlg vals[12], emb[12];
    for (int i = 0; i < 9; i++) vals[i] = v03_to_bq_alg_(rot_in[i]);
    for (int i = 0; i < 3; i++) vals[9 + i] = v03_to_bq_alg_(trans_in[i]);

    size_t tf_fid = 0u;
    if (!bq_alg_unify_many(pool, vals, 12u, &tf_fid, emb)) {
        v03_set_err_(err_buf, err_sz, "failed to unify SO(3) transform entries in AlgPool");
        return NULL;
    }

    /* Check if all 12 entries are actually purely rational -> avoid unnecessary field bloat! */
    int all_pure_rat = 1;
    for (int i = 0; i < 12; i++) {
        if (!bq_alg_is_pure_rat_(pool->elems[emb[i].elem_id])) {
            all_pure_rat = 0;
            break;
        }
    }

    BrepNumField tf_nf;
    if (all_pure_rat) {
        nf_init_field(&tf_nf, BREP_NF_Q);
    } else {
        nf_copy_field(&tf_nf, pool->fields[tf_fid]);
    }

    u32 d_tf = tf_nf.deg;
    BrepNfElem R_tf[3][3];
    BrepVec3Nf T_tf;
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++) {
            nfe_init(&R_tf[r][c], d_tf);
            const BrepNfElem *src_el = pool->elems[emb[r * 3 + c].elem_id];
            if (all_pure_rat) {
                nfe_set_rat(&R_tf[r][c], 1u, bq_nfe_at_c(src_el, 0u));
            } else {
                nfe_copy(&R_tf[r][c], src_el);
            }
        }
    }
    nfe_init(&T_tf.x, d_tf); nfe_init(&T_tf.y, d_tf); nfe_init(&T_tf.z, d_tf);
    {
        const BrepNfElem *sx = pool->elems[emb[9].elem_id];
        const BrepNfElem *sy = pool->elems[emb[10].elem_id];
        const BrepNfElem *sz = pool->elems[emb[11].elem_id];
        if (all_pure_rat) {
            nfe_set_rat(&T_tf.x, 1u, bq_nfe_at_c(sx, 0u));
            nfe_set_rat(&T_tf.y, 1u, bq_nfe_at_c(sy, 0u));
            nfe_set_rat(&T_tf.z, 1u, bq_nfe_at_c(sz, 0u));
        } else {
            nfe_copy(&T_tf.x, sx);
            nfe_copy(&T_tf.y, sy);
            nfe_copy(&T_tf.z, sz);
        }
    }

    if (!v03_check_so3_exact_(&tf_nf, R_tf, err_buf, err_sz)) {
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&R_tf[r][c]);
        nfe_clear(&T_tf.x); nfe_clear(&T_tf.y); nfe_clear(&T_tf.z);
        nf_clear_field(&tf_nf);
        return NULL;
    }

    BrepNumField joined_nf;
    int used_flint = 0;
    BrepNfElem sh_in_j, tf_in_j;
    if (!v03_join_fields_general_(&joined_nf, &used_flint, &sh_in_j, &tf_in_j, &in->nf, &tf_nf)) {
        v03_set_err_(err_buf, err_sz, "failed to join shell field and rigid transform field (degree > 16?)");
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&R_tf[r][c]);
        nfe_clear(&T_tf.x); nfe_clear(&T_tf.y); nfe_clear(&T_tf.z);
        nf_clear_field(&tf_nf);
        return NULL;
    }

    BrepShell *out = (BrepShell *)calloc(1u, sizeof(BrepShell));
    if (!out) {
        if (used_flint) { nfe_clear(&sh_in_j); nfe_clear(&tf_in_j); }
        nf_clear_field(&joined_nf);
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&R_tf[r][c]);
        nfe_clear(&T_tf.x); nfe_clear(&T_tf.y); nfe_clear(&T_tf.z);
        nf_clear_field(&tf_nf);
        v03_set_err_(err_buf, err_sz, "out of memory");
        return NULL;
    }

    u64 rc = BREP_OK;
    if (!used_flint) {
        rc = brep_shell_transform_field(out, in, &tf_nf, R_tf, &T_tf);
    } else {
        BrepShell lifted_in;
        memset(&lifted_in, 0, sizeof(lifted_in));
        rc = v03_shell_lift_to_field_(&lifted_in, in, &joined_nf, &sh_in_j);
        if (rc == BREP_OK) {
            u32 dj = joined_nf.deg;
            BrepNfElem R_j[3][3];
            BrepVec3Nf T_j;
            int lift_ok = 1;
            for (int r = 0; r < 3; r++) {
                for (int c = 0; c < 3; c++) {
                    nfe_init(&R_j[r][c], dj);
                    if (lift_ok && !v03_nfe_lift_(&R_j[r][c], &joined_nf, &R_tf[r][c], &tf_nf, &tf_in_j)) {
                        lift_ok = 0;
                    }
                }
            }
            nfe_init(&T_j.x, dj); nfe_init(&T_j.y, dj); nfe_init(&T_j.z, dj);
            if (lift_ok && !v03_vec3_lift_(&T_j, &joined_nf, &T_tf, &tf_nf, &tf_in_j)) {
                lift_ok = 0;
            }

            rc = lift_ok ? brep_shell_transform_field(out, &lifted_in, &joined_nf, R_j, &T_j)
                         : BREP_ERR_UNSUPPORTED;

            for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&R_j[r][c]);
            nfe_clear(&T_j.x); nfe_clear(&T_j.y); nfe_clear(&T_j.z);
            brep_shell_free(&lifted_in);
        }
    }

    if (used_flint) { nfe_clear(&sh_in_j); nfe_clear(&tf_in_j); }
    nf_clear_field(&joined_nf);
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) nfe_clear(&R_tf[r][c]);
    nfe_clear(&T_tf.x); nfe_clear(&T_tf.y); nfe_clear(&T_tf.z);
    nf_clear_field(&tf_nf);

    if (rc != BREP_OK) {
        char msg[128];
        snprintf(msg, sizeof(msg), "brep_shell_transform_field failed: %s", v03_brep_err_name_(rc));
        v03_set_err_(err_buf, err_sz, msg);
        brep_shell_free(out);
        free(out);
        return NULL;
    }
    return (void *)out;
}

#endif /* PYBREP_HAVE_FLINT_SOLVE */

/* ============================================================================
 * 7. Exact Face/Axis Inspection & Exact `workplane_on_face` Frame Extraction
 * ============================================================================ */

PYB_API int32_t pyb_shell_list_faces(const void *sh_in,
                                     PybFaceSummary *out_buf,
                                     uint32_t max_faces,
                                     uint32_t *n_faces_out) {
    if (n_faces_out) *n_faces_out = 0u;
    if (!sh_in) return 0;
    const BrepShell *sh = (const BrepShell *)sh_in;
    if (n_faces_out) *n_faces_out = sh->n_faces;
    if (!out_buf || max_faces == 0u) return 1;

    uint32_t lim = (sh->n_faces < max_faces) ? sh->n_faces : max_faces;
    for (uint32_t fi = 0u; fi < lim; fi++) {
        PybFaceSummary *dst = &out_buf[fi];
        memset(dst, 0, sizeof(*dst));
        const BrepFace *f = &sh->faces[fi];
        dst->face_id = fi;
        dst->surf_id = f->surf_id;
        dst->sheet_id = f->sheet_id;
        dst->user_face_entity = f->user_face_entity;
        dst->user_tag = f->user_tag;
        dst->wit_pt3[0] = nfe_to_double(&sh->nf, &f->wit_pt3.x);
        dst->wit_pt3[1] = nfe_to_double(&sh->nf, &f->wit_pt3.y);
        dst->wit_pt3[2] = nfe_to_double(&sh->nf, &f->wit_pt3.z);
        if (f->surf_id < sh->n_surfs) {
            const BrepSurf *s = &sh->surfs[f->surf_id];
            dst->surf_kind = (int32_t)s->kind;
            i32 sgn = s->orient * f->orient;
            dst->orient = sgn;
            dst->origin[0] = nfe_to_double(&sh->nf, &s->origin.x);
            dst->origin[1] = nfe_to_double(&sh->nf, &s->origin.y);
            dst->origin[2] = nfe_to_double(&sh->nf, &s->origin.z);
            double nx = nfe_to_double(&sh->nf, &s->axis.x) * (sgn >= 0 ? 1.0 : -1.0);
            double ny = nfe_to_double(&sh->nf, &s->axis.y) * (sgn >= 0 ? 1.0 : -1.0);
            double nz = nfe_to_double(&sh->nf, &s->axis.z) * (sgn >= 0 ? 1.0 : -1.0);
            double nl = sqrt(nx * nx + ny * ny + nz * nz);
            if (nl > 1e-30) { nx /= nl; ny /= nl; nz /= nl; }
            dst->normal[0] = nx; dst->normal[1] = ny; dst->normal[2] = nz;
            dst->e1[0] = nfe_to_double(&sh->nf, &s->e1.x);
            dst->e1[1] = nfe_to_double(&sh->nf, &s->e1.y);
            dst->e1[2] = nfe_to_double(&sh->nf, &s->e1.z);
            dst->e2[0] = nfe_to_double(&sh->nf, &s->e2.x);
            dst->e2[1] = nfe_to_double(&sh->nf, &s->e2.y);
            dst->e2[2] = nfe_to_double(&sh->nf, &s->e2.z);
            dst->r_major = nfe_to_double(&sh->nf, &s->r_major);
            dst->r_minor = nfe_to_double(&sh->nf, &s->r_minor);
            dst->z0 = nfe_to_double(&sh->nf, &s->z0);
            dst->z1 = nfe_to_double(&sh->nf, &s->z1);
        }
    }
    return 1;
}

/* Exact selection of extreme planar face along arbitrary rational direction D = (dx, dy, dz).
 * If require_parallel != 0, requires exact N x D == 0 and N . D > 0;
 * otherwise picks the planar face maximizing (N_hat . D_hat) / extreme projection D . wit_pt3. */
PYB_API int32_t pyb_select_planar_face_dir(const void *sh_in,
                                           const char *dx_n, const char *dx_d,
                                           const char *dy_n, const char *dy_d,
                                           const char *dz_n, const char *dz_d,
                                           int32_t require_parallel,
                                           int32_t require_unique,
                                           uint32_t *face_id_out) {
    if (!sh_in || !face_id_out) return 0;
    *face_id_out = UINT32_MAX;
    const BrepShell *sh = (const BrepShell *)sh_in;
    const BrepNumField *nf = &sh->nf;
    u32 d = nf->deg;

    BrepBigRat rx, ry, rz;
    if (!v03_parse_rat_(&rx, dx_n, dx_d)) return 0;
    if (!v03_parse_rat_(&ry, dy_n, dy_d)) { br_clear(&rx); return 0; }
    if (!v03_parse_rat_(&rz, dz_n, dz_d)) { br_clear(&rx); br_clear(&ry); return 0; }
    if (br_is_zero(&rx) && br_is_zero(&ry) && br_is_zero(&rz)) {
        br_clear(&rx); br_clear(&ry); br_clear(&rz);
        return 0;
    }

    BrepVec3Nf D, N, cr;
    nfe_init(&D.x, d); nfe_init(&D.y, d); nfe_init(&D.z, d);
    nfe_init(&N.x, d); nfe_init(&N.y, d); nfe_init(&N.z, d);
    nfe_init(&cr.x, d); nfe_init(&cr.y, d); nfe_init(&cr.z, d);
    nfe_set_rat(&D.x, d, &rx);
    nfe_set_rat(&D.y, d, &ry);
    nfe_set_rat(&D.z, d, &rz);
    br_clear(&rx); br_clear(&ry); br_clear(&rz);

    BrepNfElem t1, t2, dot_nd, score, best_score;
    nfe_init(&t1, d); nfe_init(&t2, d); nfe_init(&dot_nd, d);
    nfe_init(&score, d); nfe_init(&best_score, d);

    int has_best = 0;
    uint32_t best_fi = UINT32_MAX;
    uint32_t n_tied = 0u;

    for (u32 fi = 0u; fi < sh->n_faces; fi++) {
        const BrepFace *f = &sh->faces[fi];
        if (f->surf_id >= sh->n_surfs) continue;
        const BrepSurf *s = &sh->surfs[f->surf_id];
        if (s->kind != BREP_SURF_PLANE) continue;

        i32 sgn = s->orient * f->orient;
        if (sgn >= 0) {
            nfe_copy(&N.x, &s->axis.x);
            nfe_copy(&N.y, &s->axis.y);
            nfe_copy(&N.z, &s->axis.z);
        } else {
            nfe_neg(&N.x, &s->axis.x);
            nfe_neg(&N.y, &s->axis.y);
            nfe_neg(&N.z, &s->axis.z);
        }

        /* dot_nd = N . D */
        nfe_mul(&t1, nf, &N.x, &D.x);
        nfe_mul(&t2, nf, &N.y, &D.y);
        nfe_add(&dot_nd, nf, &t1, &t2);
        nfe_mul(&t1, nf, &N.z, &D.z);
        nfe_add(&dot_nd, nf, &dot_nd, &t1);
        if (nfe_sgn(nf, &dot_nd) <= 0) continue;

        if (require_parallel) {
            /* cr = N x D must be exactly 0 */
            nfe_mul(&t1, nf, &N.y, &D.z); nfe_mul(&t2, nf, &N.z, &D.y); nfe_sub(&cr.x, nf, &t1, &t2);
            nfe_mul(&t1, nf, &N.z, &D.x); nfe_mul(&t2, nf, &N.x, &D.z); nfe_sub(&cr.y, nf, &t1, &t2);
            nfe_mul(&t1, nf, &N.x, &D.y); nfe_mul(&t2, nf, &N.y, &D.x); nfe_sub(&cr.z, nf, &t1, &t2);
            if (!nfe_is_zero(&cr.x) || !nfe_is_zero(&cr.y) || !nfe_is_zero(&cr.z)) continue;
        }

        /* score = D . s->origin (plane support projection along D) */
        nfe_mul(&t1, nf, &D.x, &s->origin.x);
        nfe_mul(&t2, nf, &D.y, &s->origin.y);
        nfe_add(&score, nf, &t1, &t2);
        nfe_mul(&t1, nf, &D.z, &s->origin.z);
        nfe_add(&score, nf, &score, &t1);

        if (!has_best) {
            has_best = 1;
            best_fi = fi;
            nfe_copy(&best_score, &score);
            n_tied = 1u;
        } else {
            i32 cmp = nfe_cmp(nf, &score, &best_score);
            if (cmp > 0) {
                best_fi = fi;
                nfe_copy(&best_score, &score);
                n_tied = 1u;
            } else if (cmp == 0) {
                n_tied++;
            }
        }
    }

    nfe_clear(&t1); nfe_clear(&t2); nfe_clear(&dot_nd);
    nfe_clear(&score); nfe_clear(&best_score);
    nfe_clear(&D.x); nfe_clear(&D.y); nfe_clear(&D.z);
    nfe_clear(&N.x); nfe_clear(&N.y); nfe_clear(&N.z);
    nfe_clear(&cr.x); nfe_clear(&cr.y); nfe_clear(&cr.z);

    if (has_best && (!require_unique || n_tied == 1u)) {
        *face_id_out = best_fi;
        return 1;
    }
    return 0;
}

#ifdef PYBREP_HAVE_FLINT_SOLVE

static BqAlg v03_alg_store_simplified_(BqAlgPool *pool, size_t fid, const BrepNfElem *el) {
    if (bq_alg_is_pure_rat_(el)) {
        BrepNfElem qel;
        nfe_init(&qel, 1u);
        nfe_set_rat(&qel, 1u, bq_nfe_at_c(el, 0u));
        BqAlg r = bq_alg_store(pool, 0u, &qel);
        nfe_clear(&qel);
        return r;
    }
    return bq_alg_store(pool, fid, el);
}

static BqAlg v03_alg_dot3_(BqAlgPool *pool, const BqAlg a[3], const BqAlg b[3]) {
    BqAlg p0 = bq_alg_mul(pool, a[0], b[0]);
    BqAlg p1 = bq_alg_mul(pool, a[1], b[1]);
    BqAlg p2 = bq_alg_mul(pool, a[2], b[2]);
    return bq_alg_add(pool, bq_alg_add(pool, p0, p1), p2);
}

static int v03_alg_cross3_(BqAlgPool *pool, BqAlg out[3], const BqAlg a[3], const BqAlg b[3]) {
    out[0] = bq_alg_sub(pool, bq_alg_mul(pool, a[1], b[2]), bq_alg_mul(pool, a[2], b[1]));
    out[1] = bq_alg_sub(pool, bq_alg_mul(pool, a[2], b[0]), bq_alg_mul(pool, a[0], b[2]));
    out[2] = bq_alg_sub(pool, bq_alg_mul(pool, a[0], b[1]), bq_alg_mul(pool, a[1], b[0]));
    return (bq_alg_is_valid(out[0]) && bq_alg_is_valid(out[1]) && bq_alg_is_valid(out[2])) ? 1 : 0;
}

static BqAlg v03_alg_div_(BqAlgPool *pool, BqAlg a, BqAlg b) {
    BqAlg in[2] = { a, b };
    BqAlg emb[2];
    size_t fid = 0u;
    if (!bq_alg_unify_many(pool, in, 2u, &fid, emb)) return bq_alg_invalid();
    const BrepNumField *nf = pool->fields[fid];
    if (nfe_sgn(nf, pool->elems[emb[1].elem_id]) == 0) return bq_alg_invalid();
    BrepNfElem res;
    nfe_init(&res, nf->deg);
    bool ok = nfe_div(&res, nf, pool->elems[emb[0].elem_id], pool->elems[emb[1].elem_id]);
    BqAlg r = ok ? v03_alg_store_simplified_(pool, fid, &res) : bq_alg_invalid();
    nfe_clear(&res);
    return r;
}

static int v03_alg_normalize3_(BqAlgPool *pool, BqAlg out[3], const BqAlg v[3]) {
    BqAlg n2 = v03_alg_dot3_(pool, v, v);
    int s = 0;
    if (!bq_alg_sgn(pool, n2, &s) || s <= 0) return 0;
    BqAlg len = bq_alg_sqrt(pool, n2);
    if (!bq_alg_is_valid(len)) return 0;
    for (int i = 0; i < 3; i++) {
        out[i] = v03_alg_div_(pool, v[i], len);
        if (!bq_alg_is_valid(out[i])) return 0;
    }
    return 1;
}

/* Extract exact algebraic orthonormal right-handed frame (O, U, V, N) on planar face `face_id`
 * directly into `BqAlgPool`:
 *   origin_mode == 0: exact plane UV box midpoint S(u_mid, v_mid) (centroid for rectangles/circles)
 *   origin_mode == 1: exact face rational witness f->wit_pt3
 *   origin_mode == 2: surface origin s->origin */
PYB_API int32_t pyb_face_exact_workplane(void *pool_in,
                                         const void *sh_in,
                                         uint32_t face_id,
                                         int32_t origin_mode,
                                         PybV03AlgHandle origin_out[3],
                                         PybV03AlgHandle u_out[3],
                                         PybV03AlgHandle v_out[3],
                                         PybV03AlgHandle n_out[3],
                                         char *err_buf,
                                         size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!pool_in || !sh_in || !origin_out || !u_out || !v_out || !n_out) {
        v03_set_err_(err_buf, err_sz, "null argument");
        return 0;
    }
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    const BrepShell *sh = (const BrepShell *)sh_in;
    if (face_id >= sh->n_faces) {
        v03_set_err_(err_buf, err_sz, "face_id out of range");
        return 0;
    }
    const BrepFace *f = &sh->faces[face_id];
    if (f->surf_id >= sh->n_surfs) {
        v03_set_err_(err_buf, err_sz, "surf_id out of range");
        return 0;
    }
    const BrepSurf *s = &sh->surfs[f->surf_id];
    if (s->kind != BREP_SURF_PLANE) {
        v03_set_err_(err_buf, err_sz, "workplane_on_face requires a planar face");
        return 0;
    }

    size_t fid = bq_alg_pool_add_field(pool, &sh->nf);
    if (fid == BQ_ALG_INVALID_ID) {
        v03_set_err_(err_buf, err_sz, "failed to import shell field into AlgPool");
        return 0;
    }

    /* 1. Compute exact origin on the face plane */
    BqAlg orig_a[3];
    if (origin_mode == 1) {
        orig_a[0] = v03_alg_store_simplified_(pool, fid, &f->wit_pt3.x);
        orig_a[1] = v03_alg_store_simplified_(pool, fid, &f->wit_pt3.y);
        orig_a[2] = v03_alg_store_simplified_(pool, fid, &f->wit_pt3.z);
    } else if (origin_mode == 2) {
        orig_a[0] = v03_alg_store_simplified_(pool, fid, &s->origin.x);
        orig_a[1] = v03_alg_store_simplified_(pool, fid, &s->origin.y);
        orig_a[2] = v03_alg_store_simplified_(pool, fid, &s->origin.z);
    } else {
        /* Exact midpoint of outer UV loop bounding box if all endpoints are nf elements, else S(1/2, 1/2) */
        const BrepNumField *nf = &sh->nf;
        u32 d = nf->deg;
        BrepNfElem umid, vmid, two;
        nfe_init(&umid, d); nfe_init(&vmid, d); nfe_init(&two, d);
        nfe_set_i64(&umid, d, 1, 2);
        nfe_set_i64(&vmid, d, 1, 2);
        nfe_set_i64(&two, d, 2, 1);

        if (f->n_loops > 0u && f->loops[0].n_segs > 0u) {
            const BrepUvLoop *outer = &f->loops[0];
            int have_uv = 0;
            BrepNfElem umin, umax, vmin, vmax;
            nfe_init(&umin, d); nfe_init(&umax, d);
            nfe_init(&vmin, d); nfe_init(&vmax, d);
            for (u32 si = 0u; si < outer->n_segs; si++) {
                const BrepUvSeg *seg = &outer->segs[si];
                if (!seg->u0.is_nf || !seg->v0.is_nf) { have_uv = 0; break; }
                if (!have_uv) {
                    nfe_copy(&umin, &seg->u0.val); nfe_copy(&umax, &seg->u0.val);
                    nfe_copy(&vmin, &seg->v0.val); nfe_copy(&vmax, &seg->v0.val);
                    have_uv = 1;
                } else {
                    if (nfe_cmp(nf, &seg->u0.val, &umin) < 0) nfe_copy(&umin, &seg->u0.val);
                    if (nfe_cmp(nf, &seg->u0.val, &umax) > 0) nfe_copy(&umax, &seg->u0.val);
                    if (nfe_cmp(nf, &seg->v0.val, &vmin) < 0) nfe_copy(&vmin, &seg->v0.val);
                    if (nfe_cmp(nf, &seg->v0.val, &vmax) > 0) nfe_copy(&vmax, &seg->v0.val);
                }
            }
            if (have_uv) {
                BrepNfElem sum_u, sum_v;
                nfe_init(&sum_u, d); nfe_init(&sum_v, d);
                nfe_add(&sum_u, nf, &umin, &umax);
                nfe_add(&sum_v, nf, &vmin, &vmax);
                (void)nfe_div(&umid, nf, &sum_u, &two);
                (void)nfe_div(&vmid, nf, &sum_v, &two);
                nfe_clear(&sum_u); nfe_clear(&sum_v);
            }
            nfe_clear(&umin); nfe_clear(&umax);
            nfe_clear(&vmin); nfe_clear(&vmax);
        }

        /* O = s->origin + umid * s->e1 + vmid * s->e2 */
        const BrepNfElem *o_c[3]  = { &s->origin.x, &s->origin.y, &s->origin.z };
        const BrepNfElem *e1_c[3] = { &s->e1.x, &s->e1.y, &s->e1.z };
        const BrepNfElem *e2_c[3] = { &s->e2.x, &s->e2.y, &s->e2.z };
        BrepNfElem p1, p2, pt;
        nfe_init(&p1, d); nfe_init(&p2, d); nfe_init(&pt, d);
        for (int c = 0; c < 3; c++) {
            nfe_mul(&p1, nf, &umid, e1_c[c]);
            nfe_mul(&p2, nf, &vmid, e2_c[c]);
            nfe_add(&pt, nf, o_c[c], &p1);
            nfe_add(&pt, nf, &pt, &p2);
            orig_a[c] = v03_alg_store_simplified_(pool, fid, &pt);
        }
        nfe_clear(&p1); nfe_clear(&p2); nfe_clear(&pt);
        nfe_clear(&umid); nfe_clear(&vmid); nfe_clear(&two);
    }

    /* 2. Exact outward unit normal n_hat */
    i32 sgn = s->orient * f->orient;
    BqAlg n_raw[3];
    n_raw[0] = v03_alg_store_simplified_(pool, fid, &s->axis.x);
    n_raw[1] = v03_alg_store_simplified_(pool, fid, &s->axis.y);
    n_raw[2] = v03_alg_store_simplified_(pool, fid, &s->axis.z);
    if (sgn < 0) {
        for (int c = 0; c < 3; c++) n_raw[c] = bq_alg_neg(pool, n_raw[c]);
    }

    BqAlg n_hat[3];
    if (!v03_alg_normalize3_(pool, n_hat, n_raw)) {
        v03_set_err_(err_buf, err_sz, "failed to normalize planar face normal");
        return 0;
    }

    /* 3. Exact orthonormal tangent u_hat from s->e1 (Gram-Schmidt against n_hat) */
    BqAlg e1_raw[3];
    e1_raw[0] = v03_alg_store_simplified_(pool, fid, &s->e1.x);
    e1_raw[1] = v03_alg_store_simplified_(pool, fid, &s->e1.y);
    e1_raw[2] = v03_alg_store_simplified_(pool, fid, &s->e1.z);

    BqAlg dot_en = v03_alg_dot3_(pool, e1_raw, n_hat);
    BqAlg u_raw[3];
    for (int c = 0; c < 3; c++) {
        u_raw[c] = bq_alg_sub(pool, e1_raw[c], bq_alg_mul(pool, dot_en, n_hat[c]));
    }
    BqAlg u_hat[3];
    if (!v03_alg_normalize3_(pool, u_hat, u_raw)) {
        /* Fallback to canonical axis not parallel to n_hat */
        BqAlg cand[3] = {
            bq_alg_from_i64_rat(pool, 1, 1),
            bq_alg_from_i64_rat(pool, 0, 1),
            bq_alg_from_i64_rat(pool, 0, 1)
        };
        BqAlg d0 = v03_alg_dot3_(pool, cand, n_hat);
        for (int c = 0; c < 3; c++) {
            u_raw[c] = bq_alg_sub(pool, cand[c], bq_alg_mul(pool, d0, n_hat[c]));
        }
        if (!v03_alg_normalize3_(pool, u_hat, u_raw)) {
            cand[0] = bq_alg_from_i64_rat(pool, 0, 1);
            cand[1] = bq_alg_from_i64_rat(pool, 1, 1);
            cand[2] = bq_alg_from_i64_rat(pool, 0, 1);
            d0 = v03_alg_dot3_(pool, cand, n_hat);
            for (int c = 0; c < 3; c++) {
                u_raw[c] = bq_alg_sub(pool, cand[c], bq_alg_mul(pool, d0, n_hat[c]));
            }
            if (!v03_alg_normalize3_(pool, u_hat, u_raw)) {
                v03_set_err_(err_buf, err_sz, "failed to construct orthonormal tangent basis");
                return 0;
            }
        }
    }

    /* 4. v_hat = n_hat x u_hat (exact right-handed frame det([u_hat, v_hat, n_hat]) == +1!) */
    BqAlg v_hat[3];
    if (!v03_alg_cross3_(pool, v_hat, n_hat, u_hat)) {
        v03_set_err_(err_buf, err_sz, "failed to compute v_hat = n_hat x u_hat");
        return 0;
    }

    for (int c = 0; c < 3; c++) {
        v03_from_bq_alg_(&origin_out[c], orig_a[c]);
        v03_from_bq_alg_(&u_out[c], u_hat[c]);
        v03_from_bq_alg_(&v_out[c], v_hat[c]);
        v03_from_bq_alg_(&n_out[c], n_hat[c]);
    }
    return 1;
}

/* Extract exact algebraic axis (origin, unit_dir, unit_ref_u, radius) of a cylindrical,
 * conical, toroidal, or planar face directly into BqAlgPool. */
PYB_API int32_t pyb_face_exact_axis(void *pool_in,
                                    const void *sh_in,
                                    uint32_t face_id,
                                    PybV03AlgHandle origin_out[3],
                                    PybV03AlgHandle dir_out[3],
                                    PybV03AlgHandle ref_u_out[3],
                                    PybV03AlgHandle *radius_out,
                                    char *err_buf,
                                    size_t err_sz) {
    v03_set_err_(err_buf, err_sz, "");
    if (!pool_in || !sh_in || !origin_out || !dir_out || !ref_u_out || !radius_out) {
        v03_set_err_(err_buf, err_sz, "null argument");
        return 0;
    }
    BqAlgPool *pool = (BqAlgPool *)pool_in;
    const BrepShell *sh = (const BrepShell *)sh_in;
    if (face_id >= sh->n_faces) {
        v03_set_err_(err_buf, err_sz, "face_id out of range");
        return 0;
    }
    const BrepFace *f = &sh->faces[face_id];
    if (f->surf_id >= sh->n_surfs) {
        v03_set_err_(err_buf, err_sz, "surf_id out of range");
        return 0;
    }
    const BrepSurf *s = &sh->surfs[f->surf_id];
    if (s->kind == BREP_SURF_PLANE) {
        PybV03AlgHandle v_tmp[3];
        if (!pyb_face_exact_workplane(pool_in, sh_in, face_id, 0,
                                      origin_out, ref_u_out, v_tmp, dir_out,
                                      err_buf, err_sz)) {
            return 0;
        }
        v03_from_bq_alg_(radius_out, bq_alg_from_i64_rat(pool, 0, 1));
        return 1;
    }

    size_t fid = bq_alg_pool_add_field(pool, &sh->nf);
    if (fid == BQ_ALG_INVALID_ID) {
        v03_set_err_(err_buf, err_sz, "failed to import shell field into AlgPool");
        return 0;
    }

    BqAlg orig_a[3], ax_raw[3], e1_raw[3];
    orig_a[0] = v03_alg_store_simplified_(pool, fid, &s->origin.x);
    orig_a[1] = v03_alg_store_simplified_(pool, fid, &s->origin.y);
    orig_a[2] = v03_alg_store_simplified_(pool, fid, &s->origin.z);
    ax_raw[0] = v03_alg_store_simplified_(pool, fid, &s->axis.x);
    ax_raw[1] = v03_alg_store_simplified_(pool, fid, &s->axis.y);
    ax_raw[2] = v03_alg_store_simplified_(pool, fid, &s->axis.z);
    e1_raw[0] = v03_alg_store_simplified_(pool, fid, &s->e1.x);
    e1_raw[1] = v03_alg_store_simplified_(pool, fid, &s->e1.y);
    e1_raw[2] = v03_alg_store_simplified_(pool, fid, &s->e1.z);

    BqAlg dir_hat[3], ref_hat[3];
    if (!v03_alg_normalize3_(pool, dir_hat, ax_raw)) {
        v03_set_err_(err_buf, err_sz, "failed to normalize surface axis");
        return 0;
    }
    BqAlg dot_ed = v03_alg_dot3_(pool, e1_raw, dir_hat);
    BqAlg ref_raw[3];
    for (int c = 0; c < 3; c++) {
        ref_raw[c] = bq_alg_sub(pool, e1_raw[c], bq_alg_mul(pool, dot_ed, dir_hat[c]));
    }
    if (!v03_alg_normalize3_(pool, ref_hat, ref_raw)) {
        v03_set_err_(err_buf, err_sz, "failed to normalize axis reference direction");
        return 0;
    }
    BqAlg rad = v03_alg_store_simplified_(pool, fid, &s->r_major);

    for (int c = 0; c < 3; c++) {
        v03_from_bq_alg_(&origin_out[c], orig_a[c]);
        v03_from_bq_alg_(&dir_out[c], dir_hat[c]);
        v03_from_bq_alg_(&ref_u_out[c], ref_hat[c]);
    }
    v03_from_bq_alg_(radius_out, rad);
    return 1;
}

/* Export exact Q(theta) representation of an AlgPool scalar so Python can inspect
 * exact rationals or adjoin algebraic field generators to a PolySystem. */
PYB_API int32_t pyb_alg_exact_repr(const void *pool_in,
                                   PybV03AlgHandle h,
                                   uint32_t *deg_out,
                                   int32_t *is_pure_rat_out,
                                   char *minpoly_csv, size_t mp_sz,
                                   char *lo_buf, size_t lo_sz,
                                   char *hi_buf, size_t hi_sz,
                                   char *coeffs_csv, size_t coeff_sz) {
    if (!pool_in) return 0;
    const BqAlgPool *pool = (const BqAlgPool *)pool_in;
    BqAlg a = v03_to_bq_alg_(h);
    if (!bq_alg_is_valid(a) || a.field_id >= pool->n_fields || a.elem_id >= pool->n_elems) {
        return 0;
    }
    const BrepNumField *nf = pool->fields[a.field_id];
    const BrepNfElem *el = pool->elems[a.elem_id];
    int pure_rat = bq_alg_is_pure_rat_(el) ? 1 : 0;

    if (deg_out) *deg_out = pure_rat ? 1u : nf->deg;
    if (is_pure_rat_out) *is_pure_rat_out = pure_rat;

    if (minpoly_csv && mp_sz > 0u) {
        minpoly_csv[0] = '\0';
        size_t pos = 0u;
        if (pure_rat || nf->kind == BREP_NF_Q || nf->deg == 1u) {
            if (!v03_sb_put_(minpoly_csv, mp_sz, &pos, "0,1")) return 0;
        } else {
            for (u32 j = 0u; j <= nf->deg; j++) {
                if (j > 0u && !v03_sb_put_(minpoly_csv, mp_sz, &pos, ",")) return 0;
#if BQ_HAS_NF_PRIMITIVE
                if (nf->has_minpoly_bi) {
                    char *dec = bq_bigint_to_dec_(&nf->minpoly_bi[j]);
                    if (!dec) return 0;
                    int ok_dec = v03_sb_put_(minpoly_csv, mp_sz, &pos, dec);
                    free(dec);
                    if (!ok_dec) return 0;
                    continue;
                }
#endif
                char tmp[32];
                snprintf(tmp, sizeof(tmp), "%" PRId64, (j <= 4u) ? (int64_t)nf->minpoly[j] : (int64_t)0);
                if (!v03_sb_put_(minpoly_csv, mp_sz, &pos, tmp)) return 0;
            }
        }
    }

    if (lo_buf && lo_sz > 0u) {
        lo_buf[0] = '\0';
        size_t pos = 0u;
        if (pure_rat) {
            if (!v03_sb_put_(lo_buf, lo_sz, &pos, "0")) return 0;
        } else if (!v03_sb_put_br_(lo_buf, lo_sz, &pos, &nf->theta_lo)) {
            return 0;
        }
    }
    if (hi_buf && hi_sz > 0u) {
        hi_buf[0] = '\0';
        size_t pos = 0u;
        if (pure_rat) {
            if (!v03_sb_put_(hi_buf, hi_sz, &pos, "0")) return 0;
        } else if (!v03_sb_put_br_(hi_buf, hi_sz, &pos, &nf->theta_hi)) {
            return 0;
        }
    }

    if (coeffs_csv && coeff_sz > 0u) {
        coeffs_csv[0] = '\0';
        size_t pos = 0u;
        u32 n_c = pure_rat ? 1u : nf->deg;
        for (u32 j = 0u; j < n_c; j++) {
            if (j > 0u && !v03_sb_put_(coeffs_csv, coeff_sz, &pos, ",")) return 0;
            if (!v03_sb_put_br_(coeffs_csv, coeff_sz, &pos, bq_nfe_at_c(el, j))) return 0;
        }
    }
    return 1;
}

#endif /* PYBREP_HAVE_FLINT_SOLVE */
