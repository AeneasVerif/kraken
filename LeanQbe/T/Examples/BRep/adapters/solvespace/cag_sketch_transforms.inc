// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// Exact Rigid Transformations (TRANSLATE, ROTATE, LINKED) & Step-and-Repeat Booleans.

namespace SolveSpace {

bool CagTransformTranslate(const CagShell &in, Vector delta, CagShell *out,
                           const CagSnapConfig &cfg) {
    using namespace cag_detail;
    if (!in.initialized || !out) return false;
    out->Clear();
    BrepNfKind fk = in.sh.nf.kind;
    u32 d = nf_deg(fk);

    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    BrepVec3Nf tr;
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    Rat tx = r_snap(delta.x, cfg), ty = r_snap(delta.y, cfg), tz = r_snap(delta.z, cfg);
    nfe_set_rat(&tr.x, d, &tx.r);
    nfe_set_rat(&tr.y, d, &ty.r);
    nfe_set_rat(&tr.z, d, &tz.r);

    u64 rc = brep_shell_transform_nf(&out->sh, &in.sh, fk, rot, &tr);

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);

    if (rc != BREP_OK) {
        brep_shell_free(&out->sh);
        return false;
    }
    out->initialized = true;
    return true;
}

bool CagTransformRotate(const CagShell &in, Vector center, Vector axis,
                        double angle_rad, CagShell *out,
                        const CagSnapConfig &cfg) {
    using namespace cag_detail;
    if (!in.initialized || !out) return false;
    if (axis.Magnitude() < 1e-12) return false;
    out->Clear();

    Vector ax_u = axis.WithMagnitude(1.0);
    Quaternion q = Quaternion::From(ax_u, angle_rad);

    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_init(&rot[i][j], 1);
    BrepNfKind rot_nf = exact_rot_from_quat(q, rot, cfg);
    u32 dr = nf_deg(rot_nf);

    BrepNumField rnf;
    nf_init_field(&rnf, rot_nf);

    // Rotation about center: x' = R*(x - c) + c = R*x + (c - R*c)
    Vec3Nf c_nf(dr, r_snap(center.x, cfg), r_snap(center.y, cfg), r_snap(center.z, cfg));
    Nf c_arr[3] = { c_nf.x, c_nf.y, c_nf.z };
    Nf rc_arr[3] = { Nf(dr), Nf(dr), Nf(dr) };
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            Nf prod(dr);
            nfe_mul(&prod.e, &rnf, &rot[i][j], &c_arr[j].e);
            rc_arr[i] = nf_add(&rnf, rc_arr[i], prod);
        }
    }
    BrepVec3Nf tr;
    nfe_init(&tr.x, dr); nfe_init(&tr.y, dr); nfe_init(&tr.z, dr);
    nfe_sub(&tr.x, &rnf, &c_arr[0].e, &rc_arr[0].e);
    nfe_sub(&tr.y, &rnf, &c_arr[1].e, &rc_arr[1].e);
    nfe_sub(&tr.z, &rnf, &c_arr[2].e, &rc_arr[2].e);

    u64 rc = brep_shell_transform_nf(&out->sh, &in.sh, rot_nf, rot, &tr);

    nf_clear_field(&rnf);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);

    if (rc != BREP_OK) {
        brep_shell_free(&out->sh);
        return false;
    }
    out->initialized = true;
    return true;
}

bool CagTransformRigid(const CagShell &in, Vector translation, Quaternion q,
                       CagShell *out, const CagSnapConfig &cfg) {
    using namespace cag_detail;
    if (!in.initialized || !out) return false;
    out->Clear();

    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_init(&rot[i][j], 1);
    BrepNfKind rot_nf = exact_rot_from_quat(q, rot, cfg);
    u32 dr = nf_deg(rot_nf);

    BrepVec3Nf tr;
    nfe_init(&tr.x, dr); nfe_init(&tr.y, dr); nfe_init(&tr.z, dr);
    Rat tx = r_snap(translation.x, cfg), ty = r_snap(translation.y, cfg), tz = r_snap(translation.z, cfg);
    nfe_set_rat(&tr.x, dr, &tx.r);
    nfe_set_rat(&tr.y, dr, &ty.r);
    nfe_set_rat(&tr.z, dr, &tz.r);

    u64 rc = brep_shell_transform_nf(&out->sh, &in.sh, rot_nf, rot, &tr);

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);

    if (rc != BREP_OK) {
        brep_shell_free(&out->sh);
        return false;
    }
    out->initialized = true;
    return true;
}

CagShell CagTransformTranslate(const CagShell &in, Vector delta, const CagSnapConfig &cfg) {
    CagShell out;
    CagTransformTranslate(in, delta, &out, cfg);
    return out;
}

CagShell CagTransformRotate(const CagShell &in, Vector center, Vector axis,
                            double angle_rad, const CagSnapConfig &cfg) {
    CagShell out;
    CagTransformRotate(in, center, axis, angle_rad, &out, cfg);
    return out;
}

CagShell CagTransformRigid(const CagShell &in, Vector translation, Quaternion q,
                           const CagSnapConfig &cfg) {
    CagShell out;
    CagTransformRigid(in, translation, q, &out, cfg);
    return out;
}

bool CagBuildStepAndRepeatInstances(const CagShell &proto,
                                    const CagStepRepeatSpec &spec,
                                    std::vector<CagShell> *instances_out,
                                    const CagSnapConfig &cfg) {
    if (!proto.initialized || !instances_out || spec.count < 1) return false;
    instances_out->clear();

    int n = spec.count;
    int a0 = 0;
    if (spec.one_sided && spec.skip_first) {
        a0 = 1;
        n += 1;
    }
    instances_out->reserve((size_t)(n - a0));

    for (int a = a0; a < n; a++) {
        // One-sided: step multiplier = a (0, 1, ..., n-1)
        // Two-sided: symmetric multiplier = a - 0.5*(n-1) -> matches SolveSpace centered steps
        double mult = spec.one_sided ? (double)a : ((double)a - 0.5 * (double)(n - 1));
        CagShell inst;
        bool ok = false;
        if (!spec.is_rotate) {
            ok = CagTransformTranslate(proto, spec.delta.ScaledBy(mult), &inst, cfg);
        } else {
            ok = CagTransformRotate(proto, spec.center, spec.axis, mult * spec.step_angle_rad, &inst, cfg);
        }
        if (!ok) {
            instances_out->clear();
            return false;
        }
        instances_out->push_back(std::move(inst));
    }
    return !instances_out->empty();
}

namespace cag_detail {

// Exact +/-90-deg UV chart re-parameterization of planar faces so ALL rotated planes share a
// consistent +X v'-axis (zero 3D geometry change, exact Q(theta)!, E1' x E2' == E1 x E2).
// - If E1.x >= 0: (u', v') = (1 - v, u), O' = O + E2, E1' = -E2, E2' = +E1
// - If E1.x <  0: (u', v') = (v, 1 - u), O' = O + E1, E1' = +E2, E2' = -E1
inline bool clone_rotate_planar_uv_align_vx(const BrepShell *in, CagShell *out, bool flip_sign = false) {
    if (!in || !out) return false;
    BrepNfKind fk = in->nf.kind;
    u32 d = in->nf.deg;
    const BrepNumField *nf = &in->nf;

    BrepShell raw;
    brep_shell_init(&raw, fk);
    Nf one(d, 1, 1), two(d, 2, 1);

    // mode[si]: 0 = unchanged, +1 = (1-v, u), -1 = (v, 1-u)
    std::vector<int> surf_rot_mode(in->n_surfs, 0);
    for (u32 si = 0; si < in->n_surfs; si++) {
        const BrepSurf &src = in->surfs[si];
        BrepSurf *dst = raw_add_surf(&raw);
        dst->kind = src.kind;
        dst->orient = src.orient;
        dst->hemi = src.hemi;
        dst->minor_quad = src.minor_quad;
        dst->quad_idx = src.quad_idx;
        nfe_copy(&dst->r_major, &src.r_major);
        nfe_copy(&dst->r_minor, &src.r_minor);
        nfe_copy(&dst->z0, &src.z0);
        nfe_copy(&dst->z1, &src.z1);
        nfe_copy(&dst->axis.x, &src.axis.x);
        nfe_copy(&dst->axis.y, &src.axis.y);
        nfe_copy(&dst->axis.z, &src.axis.z);
        if (src.kind == BREP_SURF_PLANE) {
            double e1x = nfe_to_double(nf, &src.e1.x);
            int mode = ((e1x >= 0.0) ^ flip_sign) ? 1 : -1;
            surf_rot_mode[si] = mode;
            Vec3Nf O(Nf(src.origin.x), Nf(src.origin.y), Nf(src.origin.z));
            Vec3Nf E1(Nf(src.e1.x), Nf(src.e1.y), Nf(src.e1.z));
            Vec3Nf E2(Nf(src.e2.x), Nf(src.e2.y), Nf(src.e2.z));
            if (mode > 0) {
                Vec3Nf nE2(nf_neg(E2.x), nf_neg(E2.y), nf_neg(E2.z));
                v3_write(&dst->origin, v3_add(nf, O, E2));
                v3_write(&dst->e1, nE2);
                v3_write(&dst->e2, E1);
            } else {
                Vec3Nf nE1(nf_neg(E1.x), nf_neg(E1.y), nf_neg(E1.z));
                v3_write(&dst->origin, v3_add(nf, O, E1));
                v3_write(&dst->e1, E2);
                v3_write(&dst->e2, nE1);
            }
        } else {
            nfe_copy(&dst->origin.x, &src.origin.x);
            nfe_copy(&dst->origin.y, &src.origin.y);
            nfe_copy(&dst->origin.z, &src.origin.z);
            nfe_copy(&dst->e1.x, &src.e1.x);
            nfe_copy(&dst->e1.y, &src.e1.y);
            nfe_copy(&dst->e1.z, &src.e1.z);
            nfe_copy(&dst->e2.x, &src.e2.x);
            nfe_copy(&dst->e2.y, &src.e2.y);
            nfe_copy(&dst->e2.z, &src.e2.z);
        }
    }

    for (u32 fi = 0; fi < in->n_faces; fi++) {
        const BrepFace &sf = in->faces[fi];
        BrepFace *df = raw_add_face(&raw, sf.surf_id, sf.orient);
        int mode = (sf.surf_id < in->n_surfs) ? surf_rot_mode[sf.surf_id] : 0;
        if (mode > 0) {
            Rat wu = r_sub(Rat(1, 1), Rat(sf.wit_v));
            Rat wv(sf.wit_u);
            br_copy(&df->wit_u, &wu.r);
            br_copy(&df->wit_v, &wv.r);
        } else if (mode < 0) {
            Rat wu(sf.wit_v);
            Rat wv = r_sub(Rat(1, 1), Rat(sf.wit_u));
            br_copy(&df->wit_u, &wu.r);
            br_copy(&df->wit_v, &wv.r);
        } else {
            br_copy(&df->wit_u, &sf.wit_u);
            br_copy(&df->wit_v, &sf.wit_v);
        }
        for (u32 li = 0; li < sf.n_loops; li++) {
            const BrepUvLoop &sl = sf.loops[li];
            BrepUvLoop *dl = raw_push_loop(df, sl.is_hole);
            for (u32 ki = 0; ki < sl.n_segs; ki++) {
                const BrepUvSeg &se = sl.segs[ki];
                if (!se.u0.is_nf || !se.v0.is_nf || !se.u1.is_nf || !se.v1.is_nf) {
                    brep_shell_free(&raw);
                    return false;
                }
                BrepUvSeg *de = raw_push_seg(dl, d);
                de->kind = se.kind;
                de->u_monotone = se.u_monotone;
                if (mode == 0) {
                    raw_ra_set_nf(&de->u0, Nf(se.u0.val));
                    raw_ra_set_nf(&de->v0, Nf(se.v0.val));
                    raw_ra_set_nf(&de->u1, Nf(se.u1.val));
                    raw_ra_set_nf(&de->v1, Nf(se.v1.val));
                    if (se.curve_g) {
                        BrepPoly2 *p = (BrepPoly2 *)std::calloc(1, sizeof(BrepPoly2));
                        p->deg_u = se.curve_g->deg_u; p->deg_v = se.curve_g->deg_v;
                        p->alloc_u = se.curve_g->alloc_u; p->alloc_v = se.curve_g->alloc_v;
                        for (int i = 0; i <= p->alloc_u; i++)
                            for (int j = 0; j <= p->alloc_v; j++) {
                                nfe_init(&p->c[i][j], d);
                                nfe_copy(&p->c[i][j], &se.curve_g->c[i][j]);
                            }
                        de->curve_g = p;
                        br_copy(&de->mid_param, &se.mid_param);
                        if (se.mid_val.is_nf) raw_ra_set_nf(&de->mid_val, Nf(se.mid_val.val));
                        br_copy(&de->mid_lo, &se.mid_lo);
                        br_copy(&de->mid_hi, &se.mid_hi);
                        de->alg_branch_rank = se.alg_branch_rank;
                    }
                } else {
                    Nf u0p = (mode > 0) ? nf_sub(nf, one, Nf(se.v0.val)) : Nf(se.v0.val);
                    Nf v0p = (mode > 0) ? Nf(se.u0.val) : nf_sub(nf, one, Nf(se.u0.val));
                    Nf u1p = (mode > 0) ? nf_sub(nf, one, Nf(se.v1.val)) : Nf(se.v1.val);
                    Nf v1p = (mode > 0) ? Nf(se.u1.val) : nf_sub(nf, one, Nf(se.u1.val));
                    raw_ra_set_nf(&de->u0, u0p);
                    raw_ra_set_nf(&de->v0, v0p);
                    raw_ra_set_nf(&de->u1, u1p);
                    raw_ra_set_nf(&de->v1, v1p);
                    if (se.kind == BREP_UV_SEG_ALG && se.curve_g &&
                        se.curve_g->deg_u == 2 && se.curve_g->deg_v == 2) {
                        Nf c20(se.curve_g->c[2][0]);
                        Nf c10 = nf_div(nf, Nf(se.curve_g->c[1][0]), c20);
                        Nf c01 = nf_div(nf, Nf(se.curve_g->c[0][1]), c20);
                        Nf c00 = nf_div(nf, Nf(se.curve_g->c[0][0]), c20);
                        Nf uc = nf_neg(nf_div(nf, c10, two));
                        Nf vc = nf_neg(nf_div(nf, c01, two));
                        Nf r2 = nf_sub(nf, nf_add(nf, nf_mul(nf, uc, uc), nf_mul(nf, vc, vc)), c00);
                        Nf ucp = (mode > 0) ? nf_sub(nf, one, vc) : vc;
                        Nf vcp = (mode > 0) ? uc : nf_sub(nf, one, uc);
                        de->curve_g = raw_alloc_circle_poly2(nf, ucp, vcp, r2);
                        bool u_inc = (nf_sgn(nf, nf_sub(nf, u1p, u0p)) > 0);
                        const Nf &umin = u_inc ? u0p : u1p;
                        const Nf &umax = u_inc ? u1p : u0p;
                        double vmid_d = 0.5 * (nfe_to_double(nf, &v0p.e) + nfe_to_double(nf, &v1p.e));
                        bool upper = (vmid_d >= nfe_to_double(nf, &vcp.e));
                        Rat umid = pick_dyadic_between(nf, umin, umax);
                        raw_set_circle_alg_mid(nf, de, ucp, vcp, r2, umid, upper);
                    }
                }
            }
        }
    }

    BrepNfElem I[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&I[i][j], 1);
            nfe_set_i64(&I[i][j], 1, (i == j) ? 1 : 0, 1);
        }
    Vec3Nf Z(1, Rat(0), Rat(0), Rat(0));
    bool ok = finalize_raw_shell_transformed(&raw, BREP_NF_Q, I, Z, out);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&I[i][j]);
    brep_shell_free(&raw);
    return ok;
}

inline bool certified_boolean_step_raw(BrepCtx *ctx,
                                       const BrepShell *shA, const BrepShell *shB,
                                       u64 op_flags,
                                       CagShell *out,
                                       CagStepRepeatStats *stats,
                                       bool record_on_fail = true) {
    out->Clear();
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 rc = brep_boolean_exec(ctx, &out->sh, &wit, shA, shB, op_flags);
    if (rc != BREP_OK) {
        brep_witness_free(&wit);
        brep_shell_free(&out->sh);
        return false;
    }
    BrepCertReport rep;
    u64 crc = brep_cert_check(ctx, &rep, &wit, &out->sh, shA, shB);
    brep_witness_free(&wit);
    if (crc == BREP_OK || record_on_fail) {
        if (stats) {
            stats->n_booleans++;
            if (crc == BREP_OK) stats->n_certs_passed++;
            stats->verified_x64_calls += rep.verified_x64_calls;
            brep_x64_stats_merge(&stats->x64_stats, &rep.x64_stats);
        }
    }
    if (crc != BREP_OK) {
        brep_shell_free(&out->sh);
        return false;
    }
    out->initialized = true;
    return true;
}

inline bool certified_boolean_step(BrepCtx *ctx,
                                   const BrepShell *shA, const BrepShell *shB,
                                   u64 op_flags,
                                   CagShell *out,
                                   CagStepRepeatStats *stats) {
    if (certified_boolean_step_raw(ctx, shA, shB, op_flags, out, stats, false)) return true;

    CagShell rotA;
    if (clone_rotate_planar_uv_align_vx(shA, &rotA, false)) {
        if (certified_boolean_step_raw(ctx, &rotA.sh, shB, op_flags, out, stats, false)) return true;
    }
    CagShell rotA2;
    if (clone_rotate_planar_uv_align_vx(shA, &rotA2, true)) {
        if (certified_boolean_step_raw(ctx, &rotA2.sh, shB, op_flags, out, stats, true)) return true;
    }
    if (stats) stats->n_booleans++;
    return false;
}

// Balanced binary-tree certified UNION of a non-empty list of shells!
inline bool certified_union_tree(BrepCtx *ctx,
                                 const std::vector<const BrepShell *> &shells,
                                 CagShell *out,
                                 CagStepRepeatStats *stats) {
    if (shells.empty()) return false;
    if (shells.size() == 1) {
        // Clone single shell cleanly via identity transform
        CagShell dummy;
        dummy.sh = *shells[0];
        dummy.initialized = true;
        bool ok = CagTransformTranslate(dummy, Vector::From(0, 0, 0), out);
        // Prevent dummy destructor from freeing borrowed shell!
        std::memset(&dummy.sh, 0, sizeof(dummy.sh));
        dummy.initialized = false;
        return ok;
    }

    // Build initial layer by pairwise certified UNION
    std::vector<CagShell> cur;
    cur.reserve((shells.size() + 1) / 2);
    for (size_t i = 0; i < shells.size(); i += 2) {
        CagShell merged;
        if (i + 1 < shells.size()) {
            if (!certified_boolean_step(ctx, shells[i], shells[i + 1], BREP_OP_UNION, &merged, stats)) {
                return false;
            }
        } else {
            CagShell dummy;
            dummy.sh = *shells[i];
            dummy.initialized = true;
            bool ok = CagTransformTranslate(dummy, Vector::From(0, 0, 0), &merged);
            std::memset(&dummy.sh, 0, sizeof(dummy.sh));
            dummy.initialized = false;
            if (!ok) return false;
        }
        cur.push_back(std::move(merged));
    }

    while (cur.size() > 1) {
        std::vector<CagShell> nxt;
        nxt.reserve((cur.size() + 1) / 2);
        for (size_t i = 0; i < cur.size(); i += 2) {
            if (i + 1 < cur.size()) {
                CagShell merged;
                if (!certified_boolean_step(ctx, &cur[i].sh, &cur[i + 1].sh, BREP_OP_UNION, &merged, stats)) {
                    return false;
                }
                nxt.push_back(std::move(merged));
            } else {
                nxt.push_back(std::move(cur[i]));
            }
        }
        cur = std::move(nxt);
    }

    *out = std::move(cur[0]);
    return out->initialized;
}

} // namespace cag_detail

bool CagStepAndRepeatUnion(BrepCtx *ctx,
                           const CagShell *base_opt,
                           const std::vector<CagShell> &instances,
                           CagShell *out,
                           CagStepRepeatStats *stats_out) {
    using namespace cag_detail;
    if (!out || instances.empty()) return false;
    CagStepRepeatStats st = {};
    st.n_instances = (uint32_t)instances.size();

    std::vector<const BrepShell *> ptrs;
    ptrs.reserve(instances.size());
    for (const auto &inst : instances) {
        if (!inst.initialized) return false;
        ptrs.push_back(&inst.sh);
    }

    CagShell pat;
    if (!certified_union_tree(ctx, ptrs, &pat, &st)) {
        if (stats_out) *stats_out = st;
        return false;
    }

    if (base_opt && base_opt->initialized) {
        if (!certified_boolean_step(ctx, &base_opt->sh, &pat.sh, BREP_OP_UNION, out, &st)) {
            if (stats_out) *stats_out = st;
            return false;
        }
    } else {
        *out = std::move(pat);
    }
    st.all_certs_ok = (st.n_certs_passed == st.n_booleans);
    if (stats_out) *stats_out = st;
    return true;
}

bool CagStepAndRepeatUnion(BrepCtx *ctx,
                           const CagShell *base_opt,
                           const CagShell &proto,
                           const CagStepRepeatSpec &spec,
                           CagShell *out,
                           CagStepRepeatStats *stats_out,
                           const CagSnapConfig &cfg) {
    std::vector<CagShell> insts;
    if (!CagBuildStepAndRepeatInstances(proto, spec, &insts, cfg)) return false;
    return CagStepAndRepeatUnion(ctx, base_opt, insts, out, stats_out);
}

bool CagStepAndRepeatDiff(BrepCtx *ctx,
                          const CagShell &target,
                          const std::vector<CagShell> &tool_instances,
                          CagShell *out,
                          CagStepRepeatStats *stats_out) {
    using namespace cag_detail;
    if (!target.initialized || !out || tool_instances.empty()) return false;
    CagStepRepeatStats st = {};
    st.n_instances = (uint32_t)tool_instances.size();

    std::vector<const BrepShell *> ptrs;
    ptrs.reserve(tool_instances.size());
    for (const auto &inst : tool_instances) {
        if (!inst.initialized) return false;
        ptrs.push_back(&inst.sh);
    }

    // Mirrors SolveSpace Group::GenerateForStepAndRepeat + Group::GenerateForBoolean:
    // 1. Combine all tool instances via certified binary-tree UNION (zero-bignum fast path when disjoint!)
    CagShell tool_all;
    if (!certified_union_tree(ctx, ptrs, &tool_all, &st)) {
        if (stats_out) *stats_out = st;
        return false;
    }

    // 2. Fast single-pass certified DIFFERENCE(target, tool_all)
    if (certified_boolean_step_raw(ctx, &target.sh, &tool_all.sh, BREP_OP_DIFFERENCE, out, &st, false)) {
        st.all_certs_ok = (st.n_certs_passed == st.n_booleans);
        if (stats_out) *stats_out = st;
        return true;
    }

    // 3. Ascending-coordinate layered fallback for complex multi-hole arrangements (e.g. 6x60 polar
    //    flange where holes stack along both X and Y around an existing inner bore):
    //    try fast 2-batch (lower-v half, then upper-v half) across aligned planar UV orientations
    //    before sequential fallback so every hole's downward slab probe hits only already-resolved loops!
    auto box_center = [](const BrepIvBox3 &b, int axis) -> double {
        u64 lo_k = (axis == 0) ? b.xmin_k : (axis == 1) ? b.ymin_k : b.zmin_k;
        u64 hi_k = (axis == 0) ? b.xmax_k : (axis == 1) ? b.ymax_k : b.zmax_k;
        u64 lo_b = brep_key_to_f64_bits(lo_k), hi_b = brep_key_to_f64_bits(hi_k);
        double lo = 0.0, hi = 0.0;
        std::memcpy(&lo, &lo_b, 8);
        std::memcpy(&hi, &hi_b, 8);
        return 0.5 * (lo + hi);
    };

    // Pass A: fast 2-batch across v'=X (rot=1) and v=Y (rot=0)
    int rot_order[2] = { 1, 0 };
    for (int ri = 0; ri < 2; ri++) {
        int rot_mode = rot_order[ri];
        CagShell tgt_use;
        const BrepShell *tgt_ptr = &target.sh;
        if (rot_mode == 1) {
            if (!clone_rotate_planar_uv_align_vx(&target.sh, &tgt_use, false)) continue;
            tgt_ptr = &tgt_use.sh;
        }
        int sort_axis = (rot_mode == 0) ? 1 : 0;
        std::vector<size_t> order(tool_instances.size());
        for (size_t i = 0; i < order.size(); i++) order[i] = i;
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            return box_center(tool_instances[a].sh.bbox, sort_axis) <
                   box_center(tool_instances[b].sh.bbox, sort_axis);
        });

        if (order.size() >= 2) {
            size_t mid = order.size() / 2;
            std::vector<const BrepShell *> lo_p, hi_p;
            for (size_t i = 0; i < mid; i++) lo_p.push_back(&tool_instances[order[i]].sh);
            for (size_t i = mid; i < order.size(); i++) hi_p.push_back(&tool_instances[order[i]].sh);
            CagShell t_lo, t_hi, m_sh, res_sh;
            CagStepRepeatStats st2 = {};
            st2.n_instances = (uint32_t)tool_instances.size();
            if (certified_union_tree(ctx, lo_p, &t_lo, &st2) &&
                certified_union_tree(ctx, hi_p, &t_hi, &st2) &&
                certified_boolean_step_raw(ctx, tgt_ptr, &t_lo.sh, BREP_OP_DIFFERENCE, &m_sh, &st2, false) &&
                certified_boolean_step_raw(ctx, &m_sh.sh, &t_hi.sh, BREP_OP_DIFFERENCE, &res_sh, &st2, false)) {
                *out = std::move(res_sh);
                st2.all_certs_ok = (st2.n_certs_passed == st2.n_booleans);
                if (stats_out) *stats_out = st2;
                return true;
            }
        }
    }

    // Pass B: general sequential ascending-v fallback (one instance at a time)
    for (int ri = 0; ri < 2; ri++) {
        int rot_mode = rot_order[ri];
        CagShell tgt_use;
        const BrepShell *tgt_ptr = &target.sh;
        if (rot_mode == 1) {
            if (!clone_rotate_planar_uv_align_vx(&target.sh, &tgt_use, false)) continue;
            tgt_ptr = &tgt_use.sh;
        }
        int sort_axis = (rot_mode == 0) ? 1 : 0;
        std::vector<size_t> order(tool_instances.size());
        for (size_t i = 0; i < order.size(); i++) order[i] = i;
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            return box_center(tool_instances[a].sh.bbox, sort_axis) <
                   box_center(tool_instances[b].sh.bbox, sort_axis);
        });
        CagShell acc;
        CagStepRepeatStats st_seq = {};
        st_seq.n_instances = (uint32_t)tool_instances.size();
        bool seq_ok = true;
        for (size_t idx = 0; idx < order.size(); idx++) {
            const BrepShell *cur_a = (idx == 0) ? tgt_ptr : &acc.sh;
            CagShell nxt;
            if (!certified_boolean_step_raw(ctx, cur_a, &tool_instances[order[idx]].sh,
                                            BREP_OP_DIFFERENCE, &nxt, &st_seq, false)) {
                seq_ok = false;
                break;
            }
            acc = std::move(nxt);
        }
        if (seq_ok && acc.initialized) {
            *out = std::move(acc);
            st_seq.all_certs_ok = (st_seq.n_certs_passed == st_seq.n_booleans);
            if (stats_out) *stats_out = st_seq;
            return true;
        }
    }

    if (stats_out) *stats_out = st;
    return false;
}

bool CagStepAndRepeatDiff(BrepCtx *ctx,
                          const CagShell &target,
                          const CagShell &tool_proto,
                          const CagStepRepeatSpec &spec,
                          CagShell *out,
                          CagStepRepeatStats *stats_out,
                          const CagSnapConfig &cfg) {
    std::vector<CagShell> insts;
    if (!CagBuildStepAndRepeatInstances(tool_proto, spec, &insts, cfg)) return false;
    return CagStepAndRepeatDiff(ctx, target, insts, out, stats_out);
}

bool CagCertifySingleShell(BrepCtx *ctx, const BrepShell *sh,
                           BrepCertReport *cert_rep_out,
                           bool *x64_watertight_out,
                           double *signed_vol_out) {
    if (!sh || sh->n_faces == 0u) return false;

    // Construct a strictly disjoint probe box far outside sh->bbox and certify
    // DIFF(sh, far_box) through full live 5-part verified x86-64 brep_cert_check
    // (runs verified x86-64 check_sheet_topo on every sheet, surf.certified, twin
    // involution, cover tree, sheet bijection, and ray regop checks!).
    u64 xmax_bits = brep_key_to_f64_bits(sh->bbox.xmax_k);
    double xmax = 0.0;
    std::memcpy(&xmax, &xmax_bits, 8);
    i64 bx0 = (i64)std::ceil(std::isfinite(xmax) ? xmax : 0.0) + 10000;
    CagShell far_box = CagMakeBox(bx0, 0, 0, bx0 + 10, 10, 10);

    BrepShell tmp_out;
    BrepBoolWitness wit;
    brep_witness_init(&wit);
    u64 brc = brep_boolean_exec(ctx, &tmp_out, &wit, sh, &far_box.sh, BREP_OP_DIFFERENCE);
    if (brc != BREP_OK) {
        brep_witness_free(&wit);
        brep_shell_free(&tmp_out);
        return false;
    }

    BrepCertReport rep;
    u64 crc = brep_cert_check(ctx, &rep, &wit, &tmp_out, sh, &far_box.sh);
    brep_witness_free(&wit);
    brep_shell_free(&tmp_out);
    if (cert_rep_out) *cert_rep_out = rep;

    // Also verify watertightness via live x86-64 check_mesh_watertight & signed volume
    BrepMeshOut bm;
    u64 mrc = brep_export_mesh(ctx, &bm, sh, 16u, 0ULL);
    bool wt_ok = false;
    double vol = 0.0;
    if (mrc == BREP_OK && bm.n_tris > 0u) {
        wt_ok = (brep_x64_verify_mesh_out_watertight(ctx, &bm) == BREP_OK);
        vol = brep_mesh_signed_volume(&bm);
    }
    brep_mesh_free(&bm);
    if (x64_watertight_out) *x64_watertight_out = wt_ok;
    if (signed_vol_out) *signed_vol_out = vol;

    return (crc == BREP_OK) && wt_ok && (vol > 0.0);
}

} // namespace SolveSpace
