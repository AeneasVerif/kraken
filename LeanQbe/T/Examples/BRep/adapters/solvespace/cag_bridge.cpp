// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Clean-room SolveSpace <-> LeanQbe Verified Exact B-Rep Bridge Implementation.

#include "cag_bridge.h"
#include "cag_sketch_builders.h"
#include "cag_sketch_gear_twist.h"
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <vector>

namespace SolveSpace {

BrepCtx &CagThreadLocalCtx() {
    thread_local struct CtxHolder {
        BrepCtx ctx;
        CtxHolder() { brep_ctx_init(&ctx, 0ULL); }
    } holder;
    return holder.ctx;
}

static void apply_face_meta_to_shell(BrepShell *sh, Group *g, Sketch *sketch,
                                     const std::vector<CagFaceMeta> &metas) {
    u32 packed_col = g ? g->color.ToARGB32() : RGBi(180, 180, 180).ToARGB32();
    u32 gtag = g ? g->h.v : 0u;
    for (u32 i = 0; i < sh->n_faces; i++) {
        sh->faces[i].user_color = packed_col;
        sh->faces[i].user_tag   = gtag;
    }
    if (!g) return;
    for (const CagFaceMeta &m : metas) {
        if (m.face_idx >= sh->n_faces) continue;
        hEntity face = Entity::NO_ENTITY;
        switch (m.role) {
            case CagFaceRole::EXTRUDE_BOTTOM:
                face = g->Remap(Entity::NO_ENTITY, Group::REMAP_BOTTOM);
                break;
            case CagFaceRole::EXTRUDE_TOP:
                face = g->Remap(Entity::NO_ENTITY, Group::REMAP_TOP);
                break;
            case CagFaceRole::EXTRUDE_SIDE:
            case CagFaceRole::LATHE_SIDE:
                if (m.src_entity != 0u) {
                    face = g->Remap(hEntity{m.src_entity}, Group::REMAP_LINE_TO_FACE);
                }
                break;
            case CagFaceRole::REVOLVE_START:
                face = g->Remap(Entity::NO_ENTITY, Group::REMAP_LATHE_START);
                break;
            case CagFaceRole::REVOLVE_END:
                face = g->Remap(Entity::NO_ENTITY, Group::REMAP_LATHE_END);
                break;
            case CagFaceRole::UNKNOWN:
                break;
        }
        if (face != Entity::NO_ENTITY && (!sketch || sketch->entity.FindByIdNoOops(face) != nullptr)) {
            sh->faces[m.face_idx].user_face_entity = (u64)face.v;
        }
    }
}

static std::shared_ptr<CagShell> default_extrude_arc_hook(
    const SBezierLoopSet &sbls, Vector tbot, Vector ttop, Group *g,
    bool snap_rational, Sketch *sketch, std::string *reason)
{
    CagSnapConfig cfg;
    if (!snap_rational) cfg.coord_tol = 0.0;
    auto out = std::make_shared<CagShell>();
    std::vector<CagFaceMeta> metas;
    if (!CagMakeExtrudeFromLoopSetEx(&sbls, tbot, ttop, out.get(), cfg, &metas)) {
        if (reason) *reason = "arc_of_circle_extrude_failed";
        return nullptr;
    }
    for (u32 h = 0; h < out->sh.n_hes; h++) {
        if (out->sh.hes[h].twin_he == UINT32_MAX) {
            if (reason) *reason = "arc_extrude_non_watertight";
            return nullptr;
        }
    }
    apply_face_meta_to_shell(&out->sh, g, sketch, metas);
    return out;
}

static std::shared_ptr<CagShell> default_lathe_revolve_hook(
    const SBezierLoopSet &sbls, Vector pt, Vector axis,
    double angles, double anglef, Group *g,
    bool snap_rational, Sketch *sketch, std::string *reason)
{
    CagSnapConfig cfg;
    if (!snap_rational) cfg.coord_tol = 0.0;
    auto out = std::make_shared<CagShell>();
    std::vector<CagFaceMeta> metas;
    if (!CagMakeLatheFromLoopSet(&sbls, pt, axis, out.get(), angles, anglef, cfg, &metas)) {
        if (reason) *reason = "lathe_revolve_unsupported";
        return nullptr;
    }
    for (u32 h = 0; h < out->sh.n_hes; h++) {
        if (out->sh.hes[h].twin_he == UINT32_MAX) {
            if (reason) *reason = "lathe_revolve_non_watertight";
            return nullptr;
        }
    }
    apply_face_meta_to_shell(&out->sh, g, sketch, metas);
    return out;
}

static std::shared_ptr<CagShell> default_step_repeat_hook(
    const CagShell &src, Group *g, Sketch *sketch, std::string *reason)
{
    if (!g || !sketch || !src.initialized) {
        if (reason) *reason = "step_repeat_invalid_input";
        return nullptr;
    }
    int n = (int)g->valA;
    if (n < 1) {
        if (reason) *reason = "step_repeat_empty";
        return nullptr;
    }
    CagStepRepeatSpec spec;
    spec.is_rotate  = (g->type == Group::Type::ROTATE);
    spec.count      = n;
    spec.one_sided  = (g->subtype == Group::Subtype::ONE_SIDED);
    spec.skip_first = (spec.one_sided && g->skipFirst);
    if (!spec.is_rotate) {
        spec.delta = sketch->VectorFrom(g->h.param(0), g->h.param(1), g->h.param(2)).ScaledBy(2.0);
    } else {
        spec.center         = sketch->VectorFrom(g->h.param(0), g->h.param(1), g->h.param(2));
        spec.step_angle_rad = sketch->GetParam(g->h.param(3))->val * 2.0;
        spec.axis           = sketch->VectorFrom(g->h.param(4), g->h.param(5), g->h.param(6));
    }

    std::vector<CagShell> insts;
    if (!CagBuildStepAndRepeatInstances(src, spec, &insts) || insts.empty()) {
        if (reason) *reason = "step_repeat_build_failed";
        return nullptr;
    }
    // Remap face hEntities on each transformed copy matching Group::GenerateForStepAndRepeat
    int a0 = (spec.one_sided && spec.skip_first) ? 1 : 0;
    int total_n = n + a0;
    for (size_t idx = 0; idx < insts.size(); idx++) {
        int a = a0 + (int)idx;
        int remap = (a == total_n - 1) ? Group::REMAP_LAST : a;
        for (u32 fi = 0; fi < insts[idx].sh.n_faces; fi++) {
            u64 fe = insts[idx].sh.faces[fi].user_face_entity;
            if (fe != 0ULL) {
                hEntity mapped = g->Remap(hEntity{(uint32_t)fe}, remap);
                if (sketch->entity.FindByIdNoOops(mapped) != nullptr) {
                    insts[idx].sh.faces[fi].user_face_entity = (u64)mapped.v;
                }
            }
        }
    }

    Group *srcg = sketch->GetGroup(g->opA);
    auto out = std::make_shared<CagShell>();
    if (srcg && srcg->meshCombine == Group::CombineAs::ASSEMBLE) {
        *out = std::move(insts[0]);
        for (size_t i = 1; i < insts.size(); i++) {
            CagShell next;
            if (brep_shell_assemble(&next.sh, &out->sh, &insts[i].sh) != BREP_OK) {
                if (reason) *reason = "step_repeat_assemble_failed";
                return nullptr;
            }
            next.initialized = true;
            *out = std::move(next);
        }
        return out;
    }

    BrepCtx &ctx = CagThreadLocalCtx();
    CagStepRepeatStats stats;
    if (!CagStepAndRepeatUnion(&ctx, nullptr, insts, out.get(), &stats) || !stats.all_certs_ok) {
        if (reason) *reason = "step_repeat_union_cert_failed";
        return nullptr;
    }
    return out;
}

static std::shared_ptr<CagShell> default_helix_check_hook(
    const SBezierLoopSetSet &sblss, Vector pt, Vector axis,
    double angles, double anglef, double dists, double distf, Group *g,
    bool snap_rational, Sketch *sketch, std::string *reason)
{
    if (sblss.l.n <= 0) {
        if (reason) *reason = "helix_empty_sketch";
        return nullptr;
    }

    Vector ax = (axis.Magnitude() > 1e-12) ? axis.WithMagnitude(1.0) : Vector::From(0, 0, 1);
    double max_r = 0.0;
    for (int isl = 0; isl < sblss.l.n; isl++) {
        const SBezierLoopSet &sbls = sblss.l[isl];
        for (int li = 0; li < sbls.l.n; li++) {
            const SBezierLoop &lp = sbls.l[li];
            for (int ci = 0; ci < lp.l.n; ci++) {
                const SBezier &sb = lp.l[ci];
                for (int k = 0; k <= sb.deg; k++) {
                    Vector d = sb.ctrl[k].Minus(pt);
                    Vector rad = d.Minus(ax.ScaledBy(d.Dot(ax)));
                    double r = rad.Magnitude();
                    if (r > max_r) max_r = r;
                }
            }
        }
    }

    CagRat::HelixSpec hspec;
    hspec.sweep_rad         = std::fabs(anglef - angles);
    hspec.axial_pitch       = std::fabs(distf - dists);
    hspec.max_profile_r     = max_r;
    hspec.is_constant_pitch = true;

    CagRat::CagDiagnostic diag;
    if (CagRat::CagRejectTranscendentalHelix(hspec, &diag)) {
        if (reason) *reason = diag.code.empty() ? "FAIL_CLOSED_TRANSCENDENTAL_HELIX" : diag.code;
        return nullptr;
    }

    // Degenerate zero-pitch helix is a pure algebraic REVOLVE/LATHE across ALL islands!
    if (hspec.axial_pitch <= 1e-12 && hspec.sweep_rad > 1e-12 && hspec.max_profile_r > 1e-12) {
        std::shared_ptr<CagShell> acc;
        for (int isl = 0; isl < sblss.l.n; isl++) {
            std::string isl_reason;
            auto part = default_lathe_revolve_hook(
                sblss.l[isl], pt, axis, angles, anglef, g, snap_rational, sketch, &isl_reason);
            if (!part || !part->initialized) {
                if (reason) *reason = isl_reason.empty() ? "helix_zero_pitch_revolve_failed" : isl_reason;
                return nullptr;
            }
            if (!acc) {
                acc = std::move(part);
            } else {
                auto combined = std::make_shared<CagShell>();
                if (brep_shell_assemble(&combined->sh, &acc->sh, &part->sh) != BREP_OK) {
                    if (reason) *reason = "helix_multi_island_assemble_failed";
                    return nullptr;
                }
                combined->initialized = true;
                acc = std::move(combined);
            }
        }
        return acc;
    }

    if (reason) *reason = "helix_degenerate";
    return nullptr;
}

CagExtensionHooks &CagGetExtensionHooks() {
    static CagExtensionHooks hooks = {
        &default_extrude_arc_hook,
        &default_lathe_revolve_hook,
        &default_step_repeat_hook,
        &default_helix_check_hook
    };
    return hooks;
}

u64 CagOpFromSolveSpace(SSurface::CombineAs op) {
    switch (op) {
        case SSurface::CombineAs::UNION:        return BREP_OP_UNION;
        case SSurface::CombineAs::INTERSECTION: return BREP_OP_INTERSECTION;
        case SSurface::CombineAs::DIFFERENCE:   return BREP_OP_DIFFERENCE;
    }
    return BREP_OP_UNION;
}

u64 CagOpFromGroupCombine(Group::CombineAs op) {
    switch (op) {
        case Group::CombineAs::UNION:        return BREP_OP_UNION;
        case Group::CombineAs::DIFFERENCE:   return BREP_OP_DIFFERENCE;
        case Group::CombineAs::INTERSECTION: return BREP_OP_INTERSECTION;
        case Group::CombineAs::ASSEMBLE:     return BREP_OP_UNION;
    }
    return BREP_OP_UNION;
}

static inline RgbaColor unpack_argb32(u32 c) {
    if (c == 0u) return RGBi(180, 180, 180);
    return RgbaColor::From(
        (int)((c >> 16) & 0xFFu),
        (int)((c >> 8) & 0xFFu),
        (int)(c & 0xFFu),
        (int)((c >> 24) & 0xFFu));
}

static inline void snap_rat_val(BrepBigRat *out, double v, bool snap_rational) {
    if (snap_rational) {
        br_snap_from_double(out, v, 10000000LL, 1e-9);
    } else {
        br_set_double_exact(out, v);
    }
}

namespace {

struct RatScoped {
    BrepBigRat r;
    RatScoped() { br_init(&r); }
    ~RatScoped() { br_clear(&r); }
    RatScoped(const RatScoped &o) { br_init(&r); br_copy(&r, &o.r); }
    RatScoped &operator=(const RatScoped &o) {
        if (this != &o) br_copy(&r, &o.r);
        return *this;
    }
    RatScoped(RatScoped &&o) noexcept {
        br_init(&r);
        br_copy(&r, &o.r);
    }
};

struct RatVec3 {
    BrepBigRat c[3];
    RatVec3() { for (int i = 0; i < 3; i++) br_init(&c[i]); }
    ~RatVec3() { for (int i = 0; i < 3; i++) br_clear(&c[i]); }
    void set_i64(i64 x, i64 y, i64 z) {
        br_set_i64(&c[0], x, 1);
        br_set_i64(&c[1], y, 1);
        br_set_i64(&c[2], z, 1);
    }
    Vector to_vec() const {
        return Vector::From(br_to_double(&c[0]), br_to_double(&c[1]), br_to_double(&c[2]));
    }
};

struct ParsedLoop {
    bool is_circle = false;
    bool is_hole   = false;
    // Polygon
    std::vector<Vector> pts;
    std::vector<u64> edge_face_ent;
    // Circle
    Vector center = {};
    double radius = 0.0;
    Vector u_hint = {};
    u64 circle_face_ent = 0ULL;
};

static u64 resolve_line_face_entity(const SBezier &sb, Group *g, Sketch *sketch, Vector ttop) {
    if (!g) return 0ULL;
    if (sb.entity != 0u) {
        hEntity src_e = { sb.entity };
        hEntity face = g->Remap(src_e, Group::REMAP_LINE_TO_FACE);
        if (!sketch || sketch->entity.FindByIdNoOops(face) != nullptr) {
            return (u64)face.v;
        }
    }
    if (sketch) {
        Vector sa = sb.Start().Plus(ttop);
        Vector sb_end = sb.Finish().Plus(ttop);
        for (Entity &e : sketch->entity) {
            if (e.group != g->opA) continue;
            if (e.type != Entity::Type::LINE_SEGMENT) continue;
#ifdef ENABLE_VERIFIED_BREP
            Vector a = sketch->GetEntity(e.point[0])->PointGetNum().Plus(ttop);
            Vector b = sketch->GetEntity(e.point[1])->PointGetNum().Plus(ttop);
#else
            Vector a = sketch->GetEntity(e.point[0])->actPoint.Plus(ttop);
            Vector b = sketch->GetEntity(e.point[1])->actPoint.Plus(ttop);
#endif
            if ((a.Equals(sa) && b.Equals(sb_end)) || (b.Equals(sa) && a.Equals(sb_end))) {
                hEntity face = g->Remap(e.h, Group::REMAP_LINE_TO_FACE);
                if (sketch->entity.FindByIdNoOops(face) != nullptr) {
                    return (u64)face.v;
                }
            }
        }
    }
    return 0ULL;
}

static bool try_parse_full_circle(const SBezierLoop &sbl, Vector n_plane,
                                  Vector *center_out, double *radius_out, Vector *u_hint_out) {
    if (sbl.l.n < 2) return false;
    Vector c0 = {};
    double r0 = 0.0;
    double sweep = 0.0;
    for (int i = 0; i < sbl.l.n; i++) {
        const SBezier &sb = sbl.l[i];
        if (sb.deg != 2) return false;
        Vector ci = {};
        double ri = 0.0;
        if (!sb.IsCircle(n_plane, &ci, &ri)) return false;
        if (ri < LENGTH_EPS) return false;
        if (i == 0) {
            c0 = ci;
            r0 = ri;
        } else {
            double tol = 1e-4 * std::max(1.0, r0);
            if (ci.Minus(c0).Magnitude() > tol || std::fabs(ri - r0) > tol) return false;
        }
        Vector p0 = sb.Start().Minus(c0);
        Vector pm = sb.PointAt(0.5).Minus(c0);
        Vector p1 = sb.Finish().Minus(c0);
        double a0 = std::atan2(n_plane.Dot(p0.Cross(pm)), p0.Dot(pm));
        double a1 = std::atan2(n_plane.Dot(pm.Cross(p1)), pm.Dot(p1));
        sweep += (a0 + a1);
    }
    if (std::fabs(std::fabs(sweep) - 2.0 * PI) > 1e-2) return false;
    *center_out = c0;
    *radius_out = r0;
    Vector uh = sbl.l[0].Start().Minus(c0);
    uh = uh.Minus(n_plane.ScaledBy(uh.Dot(n_plane)));
    if (uh.Magnitude() > LENGTH_EPS) *u_hint_out = uh.WithMagnitude(1.0);
    else *u_hint_out = n_plane.Normal(0);
    return true;
}

static void build_so3_q_frame(Vector u_f, Vector v_f, bool snap_rational,
                              RatVec3 &U_rat, RatVec3 &V_rat, RatVec3 &N_rat) {
    Quaternion q = Quaternion::From(u_f, v_f);
    BrepBigRat w, x, y, z, w2, x2, y2, z2, s, two, t1, t2;
    br_init(&w); br_init(&x); br_init(&y); br_init(&z);
    br_init(&w2); br_init(&x2); br_init(&y2); br_init(&z2);
    br_init(&s); br_init(&two); br_init(&t1); br_init(&t2);
    br_set_i64(&two, 2, 1);

    if (snap_rational) {
        br_snap_from_double(&w, q.w,  100000LL, 1e-9);
        br_snap_from_double(&x, q.vx, 100000LL, 1e-9);
        br_snap_from_double(&y, q.vy, 100000LL, 1e-9);
        br_snap_from_double(&z, q.vz, 100000LL, 1e-9);
    } else {
        br_set_double_exact(&w, q.w);
        br_set_double_exact(&x, q.vx);
        br_set_double_exact(&y, q.vy);
        br_set_double_exact(&z, q.vz);
    }
    br_mul(&w2, &w, &w); br_mul(&x2, &x, &x);
    br_mul(&y2, &y, &y); br_mul(&z2, &z, &z);
    br_add(&s, &w2, &x2); br_add(&s, &s, &y2); br_add(&s, &s, &z2);
    if (br_is_zero(&s)) {
        U_rat.set_i64(1, 0, 0);
        V_rat.set_i64(0, 1, 0);
        N_rat.set_i64(0, 0, 1);
    } else {
        // Matches SolveSpace Quaternion::RotationU/V/N divided by |q|^2 -> EXACT SO(3, Q)!
        // U = (w2+x2-y2-z2, 2*(w*z+x*y), 2*(x*z-w*y)) / s
        br_add(&t1, &w2, &x2); br_sub(&t1, &t1, &y2); br_sub(&t1, &t1, &z2); br_div(&U_rat.c[0], &t1, &s);
        br_mul(&t1, &w, &z); br_mul(&t2, &x, &y); br_add(&t1, &t1, &t2); br_mul(&t1, &two, &t1); br_div(&U_rat.c[1], &t1, &s);
        br_mul(&t1, &x, &z); br_mul(&t2, &w, &y); br_sub(&t1, &t1, &t2); br_mul(&t1, &two, &t1); br_div(&U_rat.c[2], &t1, &s);

        // V = (2*(x*y-w*z), w2-x2+y2-z2, 2*(w*x+y*z)) / s
        br_mul(&t1, &x, &y); br_mul(&t2, &w, &z); br_sub(&t1, &t1, &t2); br_mul(&t1, &two, &t1); br_div(&V_rat.c[0], &t1, &s);
        br_sub(&t1, &w2, &x2); br_add(&t1, &t1, &y2); br_sub(&t1, &t1, &z2); br_div(&V_rat.c[1], &t1, &s);
        br_mul(&t1, &w, &x); br_mul(&t2, &y, &z); br_add(&t1, &t1, &t2); br_mul(&t1, &two, &t1); br_div(&V_rat.c[2], &t1, &s);

        // N = (2*(w*y+x*z), 2*(y*z-w*x), w2-x2-y2+z2) / s
        br_mul(&t1, &w, &y); br_mul(&t2, &x, &z); br_add(&t1, &t1, &t2); br_mul(&t1, &two, &t1); br_div(&N_rat.c[0], &t1, &s);
        br_mul(&t1, &y, &z); br_mul(&t2, &w, &x); br_sub(&t1, &t1, &t2); br_mul(&t1, &two, &t1); br_div(&N_rat.c[1], &t1, &s);
        br_sub(&t1, &w2, &x2); br_sub(&t1, &t1, &y2); br_add(&t1, &t1, &z2); br_div(&N_rat.c[2], &t1, &s);
    }
    br_clear(&w); br_clear(&x); br_clear(&y); br_clear(&z);
    br_clear(&w2); br_clear(&x2); br_clear(&y2); br_clear(&z2);
    br_clear(&s); br_clear(&two); br_clear(&t1); br_clear(&t2);
}

static bool try_reuse_coplanar_plane(const BrepShell *prev_shell, Vector pt, Vector n_plane,
                                     RatVec3 &O_rat, RatVec3 &U_rat, RatVec3 &V_rat, RatVec3 &N_rat) {
    if (!prev_shell || prev_shell->nf.kind != BREP_NF_Q) return false;
    for (u32 i = 0; i < prev_shell->n_surfs; i++) {
        const BrepSurf &s = prev_shell->surfs[i];
        if (s.kind != BREP_SURF_PLANE) continue;
        Vector so = Vector::From(br_to_double(&s.origin.x.c[0]),
                                 br_to_double(&s.origin.y.c[0]),
                                 br_to_double(&s.origin.z.c[0]));
        Vector sn = Vector::From(br_to_double(&s.axis.x.c[0]),
                                 br_to_double(&s.axis.y.c[0]),
                                 br_to_double(&s.axis.z.c[0]));
        double nlen = sn.Magnitude();
        if (nlen < 1e-12) continue;
        Vector snu = sn.ScaledBy(1.0 / nlen);
        double dot = snu.Dot(n_plane);
        if (std::fabs(dot) < 1.0 - 1e-7) continue;
        double dist = std::fabs(pt.Minus(so).Dot(snu));
        if (dist > 1e-6) continue;

        br_copy(&O_rat.c[0], &s.origin.x.c[0]);
        br_copy(&O_rat.c[1], &s.origin.y.c[0]);
        br_copy(&O_rat.c[2], &s.origin.z.c[0]);
        br_copy(&U_rat.c[0], &s.e1.x.c[0]);
        br_copy(&U_rat.c[1], &s.e1.y.c[0]);
        br_copy(&U_rat.c[2], &s.e1.z.c[0]);
        br_copy(&V_rat.c[0], &s.e2.x.c[0]);
        br_copy(&V_rat.c[1], &s.e2.y.c[0]);
        br_copy(&V_rat.c[2], &s.e2.z.c[0]);
        br_copy(&N_rat.c[0], &s.axis.x.c[0]);
        br_copy(&N_rat.c[1], &s.axis.y.c[0]);
        br_copy(&N_rat.c[2], &s.axis.z.c[0]);
        if (dot < 0.0) {
            for (int c = 0; c < 3; c++) {
                BrepBigRat tmp; br_init(&tmp);
                br_sub(&tmp, &tmp, &V_rat.c[c]);
                br_copy(&V_rat.c[c], &tmp);
                br_set_i64(&tmp, 0, 1);
                br_sub(&tmp, &tmp, &N_rat.c[c]);
                br_copy(&N_rat.c[c], &tmp);
                br_clear(&tmp);
            }
        }
        return true;
    }
    return false;
}

} // anonymous namespace

std::shared_ptr<CagShell> CagMakeExtrudeFromLoopSet(
    const SBezierLoopSet &sbls, Vector tbot, Vector ttop, Group *g,
    bool snap_rational, Sketch *sketch,
    const BrepShell *prev_shell, std::string *fallback_reason)
{
    auto fail = [&](const char *why) -> std::shared_ptr<CagShell> {
        if (fallback_reason) *fallback_reason = why;
        return nullptr;
    };

    if (sbls.l.n < 1) return fail("empty_loop_set");
    double nmag = sbls.normal.Magnitude();
    if (nmag < LENGTH_EPS) return fail("degenerate_sketch_normal");
    Vector n_plane = sbls.normal.ScaledBy(1.0 / nmag);

    Vector d_ext_f = ttop.Minus(tbot);
    if (d_ext_f.Magnitude() < LENGTH_EPS) return fail("zero_extrude_vector");
    double dn = d_ext_f.Dot(n_plane);
    if (std::fabs(dn) < LENGTH_EPS) return fail("in_plane_extrude");
    if (dn < 0.0) {
        n_plane = n_plane.Negated();
        dn = -dn;
    }

    // 1. Classify every loop in sbls (lines + full circles + inner holes)
    std::vector<ParsedLoop> parsed;
    parsed.reserve((size_t)sbls.l.n);
    bool has_circle = false;
    bool has_circle_hint = false;
    Vector circle_u_hint = {};

    for (int li = 0; li < sbls.l.n; li++) {
        const SBezierLoop &sbl = sbls.l[li];
        if (sbl.l.n < 1) return fail("empty_loop");

        bool all_deg1 = true;
        bool all_deg2 = true;
        bool has_deg3 = false;
        for (int si = 0; si < sbl.l.n; si++) {
            int deg = sbl.l[si].deg;
            if (deg != 1) all_deg1 = false;
            if (deg != 2) all_deg2 = false;
            if (deg >= 3) has_deg3 = true;
        }
        if (has_deg3) return fail("cubic_spline_extrude");

        ParsedLoop pl;
        pl.is_hole = (li > 0);
        if (all_deg1) {
            pl.is_circle = false;
            for (int si = 0; si < sbl.l.n; si++) {
                const SBezier &sb = sbl.l[si];
                Vector p0 = sb.Start();
                if (!pl.pts.empty() && pl.pts.back().Minus(p0).Magnitude() < LENGTH_EPS * 0.1) {
                    continue;
                }
                pl.pts.push_back(p0);
                pl.edge_face_ent.push_back(resolve_line_face_entity(sb, g, sketch, ttop));
            }
            while (pl.pts.size() > 2 && pl.pts.back().Minus(pl.pts.front()).Magnitude() < LENGTH_EPS * 0.1) {
                pl.pts.pop_back();
                pl.edge_face_ent.pop_back();
            }
            if (pl.pts.size() < 3) return fail("degenerate_polygon_loop");
            parsed.push_back(std::move(pl));
        } else if (all_deg2 && try_parse_full_circle(sbl, n_plane, &pl.center, &pl.radius, &pl.u_hint)) {
            pl.is_circle = true;
            has_circle = true;
            if (!has_circle_hint) {
                circle_u_hint = pl.u_hint;
                has_circle_hint = true;
            }
            pl.circle_face_ent = 0ULL;
            parsed.push_back(std::move(pl));
        } else {
            // Partial circular arc or mixed line+arc loop -> delegate to Track 2 hook if registered!
            if (CagGetExtensionHooks().extrude_arc != nullptr) {
                return CagGetExtensionHooks().extrude_arc(
                    sbls, tbot, ttop, g, snap_rational, sketch, fallback_reason);
            }
            return fail("arc_of_circle_extrude");
        }
    }

    // 2. Construct exact rational plane frame (O_rat, U_rat, V_rat, N_rat) in Q^3
    RatVec3 O_rat, U_rat, V_rat, N_rat;
    bool frame_orthonormal = false;
    bool reused_plane = false;

    const double AXIS_TOL = 1e-9;
    bool is_axis_aligned = (std::fabs(n_plane.z) > 1.0 - AXIS_TOL) ||
                           (std::fabs(n_plane.y) > 1.0 - AXIS_TOL) ||
                           (std::fabs(n_plane.x) > 1.0 - AXIS_TOL);

    if (is_axis_aligned) {
        RatVec3 U_base, V_base;
        if (std::fabs(n_plane.z) > 1.0 - AXIS_TOL) {
            i64 sgn = (n_plane.z >= 0.0) ? 1 : -1;
            U_base.set_i64(1, 0, 0);
            V_base.set_i64(0, sgn, 0);
            N_rat.set_i64(0, 0, sgn);
            O_rat.set_i64(0, 0, 0);
            snap_rat_val(&O_rat.c[2], sbls.point.z, snap_rational);
        } else if (std::fabs(n_plane.y) > 1.0 - AXIS_TOL) {
            i64 sgn = (n_plane.y >= 0.0) ? 1 : -1;
            if (sgn > 0) { U_base.set_i64(0, 0, 1); V_base.set_i64(1, 0, 0); }
            else         { U_base.set_i64(1, 0, 0); V_base.set_i64(0, 0, 1); }
            N_rat.set_i64(0, sgn, 0);
            O_rat.set_i64(0, 0, 0);
            snap_rat_val(&O_rat.c[1], sbls.point.y, snap_rational);
        } else {
            i64 sgn = (n_plane.x >= 0.0) ? 1 : -1;
            if (sgn > 0) { U_base.set_i64(0, 1, 0); V_base.set_i64(0, 0, 1); }
            else         { U_base.set_i64(0, 0, 1); V_base.set_i64(0, 1, 0); }
            N_rat.set_i64(sgn, 0, 0);
            O_rat.set_i64(0, 0, 0);
            snap_rat_val(&O_rat.c[0], sbls.point.x, snap_rational);
        }

        // Preserve exact Cayley in-plane seam phase for rotated circles (e.g. near-tangent cylinders!)
        bool applied_phase = false;
        if (has_circle && has_circle_hint) {
            Vector ub = U_base.to_vec(), vb = V_base.to_vec();
            double ca = circle_u_hint.Dot(ub), sa = circle_u_hint.Dot(vb);
            double phi = std::atan2(sa, ca);
            if (std::fabs(std::sin(phi)) > 1e-7 && std::fabs(std::cos(phi)) > 1e-7) {
                // Map phi to (-pi/2, pi/2) mod pi/2 so |tan(half)| <= 1 for small exact Cayley rationals!
                while (phi >  PI * 0.25) phi -= PI * 0.5;
                while (phi < -PI * 0.25) phi += PI * 0.5;
                if (std::fabs(phi) > 1e-7) {
                    BrepBigRat t, t2, one, two, denom, c_rat, s_rat, a1, a2;
                    br_init(&t); br_init(&t2); br_init(&one); br_init(&two);
                    br_init(&denom); br_init(&c_rat); br_init(&s_rat); br_init(&a1); br_init(&a2);
                    br_set_i64(&one, 1, 1); br_set_i64(&two, 2, 1);
                    if (snap_rational) br_snap_from_double(&t, std::tan(0.5 * phi), 100000LL, 1e-9);
                    else               br_set_double_exact(&t, std::tan(0.5 * phi));
                    br_mul(&t2, &t, &t);
                    br_add(&denom, &one, &t2);
                    br_sub(&a1, &one, &t2); br_div(&c_rat, &a1, &denom);
                    br_mul(&a1, &two, &t);  br_div(&s_rat, &a1, &denom);
                    for (int c = 0; c < 3; c++) {
                        br_mul(&a1, &c_rat, &U_base.c[c]); br_mul(&a2, &s_rat, &V_base.c[c]);
                        br_add(&U_rat.c[c], &a1, &a2);
                        br_mul(&a1, &c_rat, &V_base.c[c]); br_mul(&a2, &s_rat, &U_base.c[c]);
                        br_sub(&V_rat.c[c], &a1, &a2);
                    }
                    br_clear(&t); br_clear(&t2); br_clear(&one); br_clear(&two);
                    br_clear(&denom); br_clear(&c_rat); br_clear(&s_rat); br_clear(&a1); br_clear(&a2);
                    applied_phase = true;
                }
            }
        }
        if (!applied_phase) {
            for (int c = 0; c < 3; c++) {
                br_copy(&U_rat.c[c], &U_base.c[c]);
                br_copy(&V_rat.c[c], &V_base.c[c]);
            }
        }
        frame_orthonormal = true;
    } else {
        if (!has_circle && try_reuse_coplanar_plane(prev_shell, sbls.point, n_plane,
                                                    O_rat, U_rat, V_rat, N_rat)) {
            reused_plane = true;
            frame_orthonormal = false;
        } else {
            Vector u_f = has_circle_hint ? circle_u_hint : n_plane.Normal(0);
            u_f = u_f.Minus(n_plane.ScaledBy(u_f.Dot(n_plane))).WithMagnitude(1.0);
            Vector v_f = n_plane.Cross(u_f).WithMagnitude(1.0);
            build_so3_q_frame(u_f, v_f, snap_rational, U_rat, V_rat, N_rat);
            snap_rat_val(&O_rat.c[0], sbls.point.x, snap_rational);
            snap_rat_val(&O_rat.c[1], sbls.point.y, snap_rational);
            snap_rat_val(&O_rat.c[2], sbls.point.z, snap_rational);
            frame_orthonormal = true;
        }
    }

    // 3. Exact extrusion shift vectors tbot_rat, ttop_rat
    RatVec3 tbot_rat, ttop_rat;
    Vector O_d = O_rat.to_vec();
    Vector U_d = U_rat.to_vec();
    Vector V_d = V_rat.to_vec();
    Vector N_d = N_rat.to_vec();
    Vector n_unit = N_d.WithMagnitude(1.0);

    bool tbot_along_n = tbot.Minus(n_unit.ScaledBy(tbot.Dot(n_unit))).Magnitude() <= 1e-6 * std::max(1.0, tbot.Magnitude());
    bool ttop_along_n = ttop.Minus(n_unit.ScaledBy(ttop.Dot(n_unit))).Magnitude() <= 1e-6 * std::max(1.0, ttop.Magnitude());

    if (frame_orthonormal && tbot_along_n && ttop_along_n) {
        BrepBigRat hb, ht;
        br_init(&hb); br_init(&ht);
        snap_rat_val(&hb, tbot.Dot(n_unit), snap_rational);
        snap_rat_val(&ht, ttop.Dot(n_unit), snap_rational);
        for (int c = 0; c < 3; c++) {
            br_mul(&tbot_rat.c[c], &hb, &N_rat.c[c]);
            br_mul(&ttop_rat.c[c], &ht, &N_rat.c[c]);
        }
        br_clear(&hb); br_clear(&ht);
    } else if (has_circle) {
        return fail("oblique_cylinder_extrude");
    } else {
        snap_rat_val(&tbot_rat.c[0], tbot.x, snap_rational);
        snap_rat_val(&tbot_rat.c[1], tbot.y, snap_rational);
        snap_rat_val(&tbot_rat.c[2], tbot.z, snap_rational);
        snap_rat_val(&ttop_rat.c[0], ttop.x, snap_rational);
        snap_rat_val(&ttop_rat.c[1], ttop.y, snap_rational);
        snap_rat_val(&ttop_rat.c[2], ttop.z, snap_rational);
    }
    (void)reused_plane;

    // 4. Project every loop into exact 2D plane coordinates (u, v) using Gram inverse
    double g00 = U_d.Dot(U_d), g01 = U_d.Dot(V_d), g11 = V_d.Dot(V_d);
    double gdet = g00 * g11 - g01 * g01;
    if (std::fabs(gdet) < 1e-24) return fail("degenerate_plane_basis");
    auto project_2d = [&](Vector p, double &uo, double &vo) {
        Vector d = p.Minus(O_d);
        double rhs0 = d.Dot(U_d), rhs1 = d.Dot(V_d);
        uo = ( g11 * rhs0 - g01 * rhs1) / gdet;
        vo = (-g01 * rhs0 + g00 * rhs1) / gdet;
    };

    std::vector<std::vector<RatScoped>> poly_us(parsed.size());
    std::vector<std::vector<RatScoped>> poly_vs(parsed.size());
    std::vector<std::vector<BrepBigRat>> poly_u_raw(parsed.size());
    std::vector<std::vector<BrepBigRat>> poly_v_raw(parsed.size());
    std::vector<std::vector<u64>> poly_ents(parsed.size());
    std::vector<BrepExtrudeLoop2D> cl(parsed.size());
    for (size_t li = 0; li < parsed.size(); li++) {
        memset(&cl[li], 0, sizeof(BrepExtrudeLoop2D));
        br_init(&cl[li].cu); br_init(&cl[li].cv); br_init(&cl[li].radius);
    }

    auto cleanup_cl = [&]() {
        for (size_t li = 0; li < cl.size(); li++) {
            br_clear(&cl[li].cu); br_clear(&cl[li].cv); br_clear(&cl[li].radius);
            for (size_t k = 0; k < poly_u_raw[li].size(); k++) {
                br_clear(&poly_u_raw[li][k]);
                br_clear(&poly_v_raw[li][k]);
            }
        }
    };

    for (size_t li = 0; li < parsed.size(); li++) {
        const ParsedLoop &pl = parsed[li];
        cl[li].is_hole = pl.is_hole;
        if (!pl.is_circle) {
            cl[li].kind = BREP_EXTRUDE_LOOP_POLY;
            std::vector<RatScoped> us_tmp, vs_tmp;
            std::vector<u64> ents_tmp;
            for (size_t k = 0; k < pl.pts.size(); k++) {
                double u_f = 0.0, v_f = 0.0;
                project_2d(pl.pts[k], u_f, v_f);
                RatScoped ru, rv;
                snap_rat_val(&ru.r, u_f, snap_rational);
                snap_rat_val(&rv.r, v_f, snap_rational);
                if (!us_tmp.empty() &&
                    br_cmp(&us_tmp.back().r, &ru.r) == 0 &&
                    br_cmp(&vs_tmp.back().r, &rv.r) == 0) {
                    continue;
                }
                us_tmp.push_back(ru);
                vs_tmp.push_back(rv);
                ents_tmp.push_back(pl.edge_face_ent[k]);
            }
            while (us_tmp.size() > 2 &&
                   br_cmp(&us_tmp.back().r, &us_tmp.front().r) == 0 &&
                   br_cmp(&vs_tmp.back().r, &vs_tmp.front().r) == 0) {
                us_tmp.pop_back();
                vs_tmp.pop_back();
                ents_tmp.pop_back();
            }
            if (us_tmp.size() < 3) {
                cleanup_cl();
                return fail("degenerate_snapped_polygon");
            }
            poly_u_raw[li].resize(us_tmp.size());
            poly_v_raw[li].resize(vs_tmp.size());
            poly_ents[li] = std::move(ents_tmp);
            for (size_t k = 0; k < us_tmp.size(); k++) {
                br_init(&poly_u_raw[li][k]); br_copy(&poly_u_raw[li][k], &us_tmp[k].r);
                br_init(&poly_v_raw[li][k]); br_copy(&poly_v_raw[li][k], &vs_tmp[k].r);
            }
            cl[li].n_verts = (u32)poly_u_raw[li].size();
            cl[li].u = poly_u_raw[li].data();
            cl[li].v = poly_v_raw[li].data();
            cl[li].edge_face_entity = poly_ents[li].data();
        } else {
            cl[li].kind = BREP_EXTRUDE_LOOP_CIRCLE;
            double cu_f = 0.0, cv_f = 0.0;
            project_2d(pl.center, cu_f, cv_f);
            snap_rat_val(&cl[li].cu, cu_f, snap_rational);
            snap_rat_val(&cl[li].cv, cv_f, snap_rational);
            snap_rat_val(&cl[li].radius, pl.radius, snap_rational);
            cl[li].circle_face_entity = pl.circle_face_ent;
        }
    }

    // 5. Face provenance metadata (top/bottom face hEntities + group color + group handle tag)
    u64 bot_face_ent = 0ULL;
    u64 top_face_ent = 0ULL;
    u32 packed_color = RGBi(180, 180, 180).ToARGB32();
    u32 group_tag = 0u;
    if (g) {
        hEntity hf_bot = g->Remap(Entity::NO_ENTITY, Group::REMAP_BOTTOM);
        hEntity hf_top = g->Remap(Entity::NO_ENTITY, Group::REMAP_TOP);
        if (!sketch || sketch->entity.FindByIdNoOops(hf_bot) != nullptr) bot_face_ent = (u64)hf_bot.v;
        if (!sketch || sketch->entity.FindByIdNoOops(hf_top) != nullptr) top_face_ent = (u64)hf_top.v;
        packed_color = g->color.ToARGB32();
        group_tag = g->h.v;
    }

    auto res = std::make_shared<CagShell>();
    u64 rc = brep_make_extrude_general_rat(
        &res->sh,
        O_rat.c, U_rat.c, V_rat.c, N_rat.c,
        tbot_rat.c, ttop_rat.c,
        cl.data(), (u32)cl.size(),
        bot_face_ent, top_face_ent,
        packed_color, group_tag);
    cleanup_cl();

    if (rc != BREP_OK) {
        return fail("extrude_general_failed");
    }
    res->initialized = true;
    // Sanity check: every half-edge must be paired (manifold closed extrusion!)
    if (res->sh.n_faces == 0u || res->sh.n_sheets == 0u) {
        return fail("extrude_empty_shell");
    }
    for (u32 h = 0; h < res->sh.n_hes; h++) {
        if (res->sh.hes[h].twin_he == UINT32_MAX) {
            return fail("extrude_non_watertight");
        }
    }
    return res;
}

std::shared_ptr<CagShell> CagBooleanExecAndCertify(
    const BrepShell *shA, const BrepShell *shB, Group::CombineAs how,
    std::string *status_out, BrepCertReport *report_out)
{
    if (!shA || !shB) {
        if (status_out) *status_out = "FALLBACK (null_input_shell)";
        return nullptr;
    }
    BrepCtx &ctx = CagThreadLocalCtx();
    brep_ctx_reset_stats(&ctx);

    auto out = std::make_shared<CagShell>();
    BrepBoolWitness wit;
    brep_witness_init(&wit);

    if (how == Group::CombineAs::ASSEMBLE) {
        u64 rc = brep_shell_assemble(&out->sh, shA, shB);
        brep_witness_free(&wit);
        if (rc != BREP_OK) {
            if (status_out) *status_out = "FALLBACK (assemble_failed)";
            return nullptr;
        }
        out->initialized = true;
        if (status_out) *status_out = "VERIFIED (ASSEMBLE OK)";
        return out;
    }

    u64 op = CagOpFromGroupCombine(how);
    u64 rc = brep_boolean_exec(&ctx, &out->sh, &wit, shA, shB, op);
    if (rc != BREP_OK) {
        brep_witness_free(&wit);
        if (status_out) *status_out = "FALLBACK (boolean_exec_failed)";
        return nullptr;
    }
    out->initialized = true;

    BrepCertReport rep;
    memset(&rep, 0, sizeof(rep));
    u64 crc = brep_cert_check(&ctx, &rep, &wit, &out->sh, shA, shB);
    brep_witness_free(&wit);
    if (report_out) *report_out = rep;

    if (crc != BREP_OK || rep.status != BREP_OK) {
        if (status_out) {
            *status_out = std::string("FALLBACK (cert_fail: ") +
                          (rep.fail_reason[0] ? rep.fail_reason : "unknown") + ")";
        }
        return nullptr;
    }
    u32 nx64 = brep_x64_stats_distinct(&rep.x64_stats);
    if (status_out) {
        char buf[128];
        std::snprintf(buf, sizeof(buf), "VERIFIED (CERT OK · %u x64)", nx64);
        *status_out = buf;
    }
    return out;
}

CagShell CagMakeBox(i64 x0, i64 y0, i64 z0, i64 x1, i64 y1, i64 z1) {
    CagShell c;
    brep_make_box_i64(&c.sh, x0, y0, z0, x1, y1, z1);
    c.initialized = true;
    return c;
}

CagShell CagMakeBoxExactF64(double x0, double y0, double z0, double x1, double y1, double z1) {
    CagShell c;
    brep_make_box_f64_exact(&c.sh, x0, y0, z0, x1, y1, z1);
    c.initialized = true;
    return c;
}

CagShell CagMakeBoxRat(i64 x0n, i64 x0d, i64 y0n, i64 y0d, i64 z0n, i64 z0d,
                       i64 x1n, i64 x1d, i64 y1n, i64 y1d, i64 z1n, i64 z1d) {
    CagShell c;
    BrepBigRat rx0, ry0, rz0, rx1, ry1, rz1;
    br_init(&rx0); br_init(&ry0); br_init(&rz0);
    br_init(&rx1); br_init(&ry1); br_init(&rz1);
    br_set_i64(&rx0, x0n, x0d); br_set_i64(&ry0, y0n, y0d); br_set_i64(&rz0, z0n, z0d);
    br_set_i64(&rx1, x1n, x1d); br_set_i64(&ry1, y1n, y1d); br_set_i64(&rz1, z1n, z1d);
    brep_make_box_rat(&c.sh, rx0, ry0, rz0, rx1, ry1, rz1);
    c.initialized = true;
    br_clear(&rx0); br_clear(&ry0); br_clear(&rz0);
    br_clear(&rx1); br_clear(&ry1); br_clear(&rz1);
    return c;
}

CagShell CagMakeExtrudedPolyZ(const i64 *xs, const i64 *ys, u32 n_verts, i64 z0, i64 z1) {
    CagShell c;
    brep_make_extruded_poly_z_i64(&c.sh, xs, ys, n_verts, z0, z1);
    c.initialized = true;
    return c;
}

static u32 deg_of_nf(BrepNfKind k) {
    if (k == BREP_NF_Q) return 1;
    if (k == BREP_NF_SQRT2 || k == BREP_NF_SQRT3) return 2;
    return 4;
}

CagShell CagMakeCylinderZ(BrepNfKind nf_kind, i64 cx, i64 cy, i64 z0, i64 z1, i64 r, i32 phase_deg_mul_15) {
    CagShell c;
    u32 d = deg_of_nf(nf_kind);
    BrepNfElem ecx, ecy, ez0, ez1, er, cp, sp;
    nfe_init(&ecx, d); nfe_init(&ecy, d); nfe_init(&ez0, d); nfe_init(&ez1, d);
    nfe_init(&er, d); nfe_init(&cp, d); nfe_init(&sp, d);
    nfe_set_i64(&ecx, d, cx, 1); nfe_set_i64(&ecy, d, cy, 1);
    nfe_set_i64(&ez0, d, z0, 1); nfe_set_i64(&ez1, d, z1, 1);
    nfe_set_i64(&er, d, r, 1);
    brep_exact_angle_trig(nf_kind, phase_deg_mul_15, &cp, &sp);
    brep_make_cyl_z_nf(&c.sh, nf_kind, ecx, ecy, ez0, ez1, er, cp, sp);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er); nfe_clear(&cp); nfe_clear(&sp);
    return c;
}

CagShell CagMakeCylinderZNf(BrepNfKind nf_kind, const BrepNfElem &cx, const BrepNfElem &cy,
                            i64 z0, i64 z1, const BrepNfElem &r, i32 phase_deg_mul_15) {
    CagShell c;
    u32 d = deg_of_nf(nf_kind);
    BrepNfElem ez0, ez1, cp, sp;
    nfe_init(&ez0, d); nfe_init(&ez1, d); nfe_init(&cp, d); nfe_init(&sp, d);
    nfe_set_i64(&ez0, d, z0, 1); nfe_set_i64(&ez1, d, z1, 1);
    brep_exact_angle_trig(nf_kind, phase_deg_mul_15, &cp, &sp);
    brep_make_cyl_z_nf(&c.sh, nf_kind, cx, cy, ez0, ez1, r, cp, sp);
    c.initialized = true;
    nfe_clear(&ez0); nfe_clear(&ez1); nfe_clear(&cp); nfe_clear(&sp);
    return c;
}

CagShell CagMakeCylinderZCayley(i64 cx, i64 cy, i64 z0, i64 z1, i64 r, i64 cayley_num, i64 cayley_den) {
    CagShell c;
    BrepNfElem ecx, ecy, ez0, ez1, er, cp, sp;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ez0, 1); nfe_init(&ez1, 1);
    nfe_init(&er, 1); nfe_init(&cp, 1); nfe_init(&sp, 1);
    nfe_set_i64(&ecx, 1, cx, 1); nfe_set_i64(&ecy, 1, cy, 1);
    nfe_set_i64(&ez0, 1, z0, 1); nfe_set_i64(&ez1, 1, z1, 1);
    nfe_set_i64(&er, 1, r, 1);
    BrepBigRat t; br_init(&t); br_set_i64(&t, cayley_num, cayley_den);
    brep_cayley_angle_trig(BREP_NF_Q, &t, &cp, &sp);
    br_clear(&t);
    brep_make_cyl_z_nf(&c.sh, BREP_NF_Q, ecx, ecy, ez0, ez1, er, cp, sp);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er); nfe_clear(&cp); nfe_clear(&sp);
    return c;
}

CagShell CagMakeSphere(i64 cx, i64 cy, i64 cz, i64 r) {
    CagShell c;
    BrepNfElem ecx, ecy, ecz, er;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ecz, 1); nfe_init(&er, 1);
    nfe_set_i64(&ecx, 1, cx, 1); nfe_set_i64(&ecy, 1, cy, 1);
    nfe_set_i64(&ecz, 1, cz, 1); nfe_set_i64(&er, 1, r, 1);
    brep_make_sphere_nf(&c.sh, BREP_NF_Q, ecx, ecy, ecz, er);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ecz); nfe_clear(&er);
    return c;
}

CagShell CagMakeSphereRat(i64 cxn, i64 cxd, i64 cyn, i64 cyd, i64 czn, i64 czd, i64 rn, i64 rd) {
    CagShell c;
    BrepNfElem ecx, ecy, ecz, er;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ecz, 1); nfe_init(&er, 1);
    nfe_set_i64(&ecx, 1, cxn, cxd); nfe_set_i64(&ecy, 1, cyn, cyd);
    nfe_set_i64(&ecz, 1, czn, czd); nfe_set_i64(&er, 1, rn, rd);
    brep_make_sphere_nf(&c.sh, BREP_NF_Q, ecx, ecy, ecz, er);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ecz); nfe_clear(&er);
    return c;
}

CagShell CagMakeTorus(i64 R, i64 r) {
    CagShell c;
    BrepNfElem eR, er;
    nfe_init(&eR, 1); nfe_init(&er, 1);
    nfe_set_i64(&eR, 1, R, 1); nfe_set_i64(&er, 1, r, 1);
    brep_make_torus_nf(&c.sh, BREP_NF_Q, eR, er);
    c.initialized = true;
    nfe_clear(&eR); nfe_clear(&er);
    return c;
}

CagShell CagMakeCone(i64 cx, i64 cy, i64 z_base, i64 z_apex, i64 r_base) {
    CagShell c;
    BrepNfElem ecx, ecy, ezb, eza, er;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ezb, 1); nfe_init(&eza, 1); nfe_init(&er, 1);
    nfe_set_i64(&ecx, 1, cx, 1); nfe_set_i64(&ecy, 1, cy, 1);
    nfe_set_i64(&ezb, 1, z_base, 1); nfe_set_i64(&eza, 1, z_apex, 1);
    nfe_set_i64(&er, 1, r_base, 1);
    brep_make_cone_z_nf(&c.sh, BREP_NF_Q, ecx, ecy, ezb, eza, er);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ezb); nfe_clear(&eza); nfe_clear(&er);
    return c;
}

CagShell CagMakeHyperboloid(i64 cx, i64 cy, i64 z0, i64 z1, i64 r0,
                            i64 slope_num, i64 slope_den, i64 r_bot, i64 r_top) {
    CagShell c;
    BrepNfElem ecx, ecy, ez0, ez1, er0, esl, erb, ert;
    nfe_init(&ecx, 1); nfe_init(&ecy, 1); nfe_init(&ez0, 1); nfe_init(&ez1, 1);
    nfe_init(&er0, 1); nfe_init(&esl, 1); nfe_init(&erb, 1); nfe_init(&ert, 1);
    nfe_set_i64(&ecx, 1, cx, 1); nfe_set_i64(&ecy, 1, cy, 1);
    nfe_set_i64(&ez0, 1, z0, 1); nfe_set_i64(&ez1, 1, z1, 1);
    nfe_set_i64(&er0, 1, r0, 1); nfe_set_i64(&esl, 1, slope_num, slope_den);
    nfe_set_i64(&erb, 1, r_bot, 1); nfe_set_i64(&ert, 1, r_top, 1);
    brep_make_hyperboloid_z_nf(&c.sh, BREP_NF_Q, ecx, ecy, ez0, ez1, er0, esl, erb, ert);
    c.initialized = true;
    nfe_clear(&ecx); nfe_clear(&ecy); nfe_clear(&ez0); nfe_clear(&ez1);
    nfe_clear(&er0); nfe_clear(&esl); nfe_clear(&erb); nfe_clear(&ert);
    return c;
}

CagShell CagTransformAxisAngle(const CagShell &in, BrepNfKind dst_nf,
                               int axis_idx, i32 deg_mul_15,
                               i64 tx, i64 ty, i64 tz) {
    CagShell out;
    u32 d = deg_of_nf(dst_nf);
    BrepNfElem rot[3][3], ca, sa, nsa;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], d);
            nfe_set_i64(&rot[i][j], d, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&ca, d); nfe_init(&sa, d); nfe_init(&nsa, d);
    brep_exact_angle_trig(dst_nf, deg_mul_15, &ca, &sa);
    nfe_neg(&nsa, &sa);
    if (axis_idx == 0) {
        nfe_copy(&rot[1][1], &ca);  nfe_copy(&rot[1][2], &nsa);
        nfe_copy(&rot[2][1], &sa);  nfe_copy(&rot[2][2], &ca);
    } else if (axis_idx == 1) {
        nfe_copy(&rot[0][0], &ca);  nfe_copy(&rot[0][2], &sa);
        nfe_copy(&rot[2][0], &nsa); nfe_copy(&rot[2][2], &ca);
    } else {
        nfe_copy(&rot[0][0], &ca);  nfe_copy(&rot[0][1], &nsa);
        nfe_copy(&rot[1][0], &sa);  nfe_copy(&rot[1][1], &ca);
    }
    BrepVec3Nf tr;
    nfe_init(&tr.x, d); nfe_init(&tr.y, d); nfe_init(&tr.z, d);
    nfe_set_i64(&tr.x, d, tx, 1); nfe_set_i64(&tr.y, d, ty, 1); nfe_set_i64(&tr.z, d, tz, 1);

    brep_shell_transform_nf(&out.sh, &in.sh, dst_nf, rot, &tr);
    out.initialized = true;

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return out;
}

CagShell CagTransformCayleyZ(const CagShell &in, i64 cayley_num, i64 cayley_den) {
    CagShell out;
    BrepNfElem rot[3][3], ca, sa, nsa;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], 1);
            nfe_set_i64(&rot[i][j], 1, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&ca, 1); nfe_init(&sa, 1); nfe_init(&nsa, 1);
    BrepBigRat t; br_init(&t); br_set_i64(&t, cayley_num, cayley_den);
    brep_cayley_angle_trig(BREP_NF_Q, &t, &ca, &sa);
    br_clear(&t);
    nfe_neg(&nsa, &sa);
    nfe_copy(&rot[0][0], &ca); nfe_copy(&rot[0][1], &nsa);
    nfe_copy(&rot[1][0], &sa); nfe_copy(&rot[1][1], &ca);

    BrepVec3Nf tr;
    nfe_init(&tr.x, 1); nfe_init(&tr.y, 1); nfe_init(&tr.z, 1);
    brep_shell_transform_nf(&out.sh, &in.sh, BREP_NF_Q, rot, &tr);
    out.initialized = true;

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return out;
}

CagShell CagTransformCayleyX(const CagShell &in, i64 cayley_num, i64 cayley_den) {
    CagShell out;
    BrepNfElem rot[3][3], ca, sa, nsa;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            nfe_init(&rot[i][j], 1);
            nfe_set_i64(&rot[i][j], 1, (i == j) ? 1 : 0, 1);
        }
    nfe_init(&ca, 1); nfe_init(&sa, 1); nfe_init(&nsa, 1);
    BrepBigRat t; br_init(&t); br_set_i64(&t, cayley_num, cayley_den);
    brep_cayley_angle_trig(BREP_NF_Q, &t, &ca, &sa);
    br_clear(&t);
    nfe_neg(&nsa, &sa);
    nfe_copy(&rot[1][1], &ca); nfe_copy(&rot[1][2], &nsa);
    nfe_copy(&rot[2][1], &sa); nfe_copy(&rot[2][2], &ca);

    BrepVec3Nf tr;
    nfe_init(&tr.x, 1); nfe_init(&tr.y, 1); nfe_init(&tr.z, 1);
    brep_shell_transform_nf(&out.sh, &in.sh, BREP_NF_Q, rot, &tr);
    out.initialized = true;

    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    nfe_clear(&ca); nfe_clear(&sa); nfe_clear(&nsa);
    nfe_clear(&tr.x); nfe_clear(&tr.y); nfe_clear(&tr.z);
    return out;
}

CagShell CagAssemble(const CagShell &a, const CagShell &b) {
    CagShell out;
    brep_shell_assemble(&out.sh, &a.sh, &b.sh);
    out.initialized = true;
    return out;
}

CagShell CagMakeDisjointArray(int nx, int ny, i64 xoff) {
    CagShell acc;
    brep_shell_init(&acc.sh, BREP_NF_Q);
    acc.initialized = true;
    for (int ix = 0; ix < nx; ix++) {
        for (int iy = 0; iy < ny; iy++) {
            CagShell b = CagMakeBox(xoff + ix * 12, iy * 12, 0,
                                    xoff + ix * 12 + 10, iy * 12 + 10, 10);
            CagShell nxt;
            brep_shell_assemble(&nxt.sh, &acc.sh, &b.sh);
            nxt.initialized = true;
            acc = std::move(nxt);
        }
    }
    return acc;
}

static inline u64 f64_bits_cpp(double d) {
    u64 u = 0;
    std::memcpy(&u, &d, 8);
    return u;
}

bool CagImportFromSShell(SShell *ss, CagShell *out, int *n_recognized_quadrics, BrepCtx *ctx) {
    if (!ss || !out || ss->surface.n == 0) return false;
    if (n_recognized_quadrics) *n_recognized_quadrics = 0;
    Vector bmax = {VERY_NEGATIVE, VERY_NEGATIVE, VERY_NEGATIVE};
    Vector bmin = {VERY_POSITIVE, VERY_POSITIVE, VERY_POSITIVE};
    bool all_planes = true;
    int cyl_srfs = 0, deg22_srfs = 0;
    for (int i = 0; i < ss->surface.n; i++) {
        const SSurface *s = &ss->surface[i];
        Vector smax, smin;
        s->GetAxisAlignedBounding(&smax, &smin);
        smax.MakeMaxMin(&bmax, &bmin);
        smin.MakeMaxMin(&bmax, &bmin);
        if (s->degm != 1 || s->degn != 1) {
            all_planes = false;
            Vector ax, c, st, fn;
            double r = 0.0;
            if (s->IsCylinder(&ax, &c, &r, &st, &fn)) cyl_srfs++;
            else if (s->degm == 2 && s->degn == 2) deg22_srfs++;
        }
    }
    auto ulp2_ok = [&](double a, double b) -> bool {
        return brep_x64_f64_ulp_within_2(ctx, f64_bits_cpp(a), f64_bits_cpp(b)) == 1ULL;
    };

    if (all_planes && ss->surface.n == 6) {
        for (int i = 0; i < ss->surface.n; i++) {
            const SSurface *s = &ss->surface[i];
            for (int iu = 0; iu <= 1; iu++) {
                for (int iv = 0; iv <= 1; iv++) {
                    Vector p = s->ctrl[iu][iv];
                    bool x_ok = ulp2_ok(p.x, bmin.x) || ulp2_ok(p.x, bmax.x);
                    bool y_ok = ulp2_ok(p.y, bmin.y) || ulp2_ok(p.y, bmax.y);
                    bool z_ok = ulp2_ok(p.z, bmin.z) || ulp2_ok(p.z, bmax.z);
                    if (!x_ok || !y_ok || !z_ok) return false;
                }
            }
        }
        *out = CagMakeBoxExactF64(bmin.x, bmin.y, bmin.z, bmax.x, bmax.y, bmax.z);
        return true;
    }

    if (cyl_srfs == 4 && ss->surface.n == 6) {
        double cx = 0.5 * (bmin.x + bmax.x), cy = 0.5 * (bmin.y + bmax.y);
        double r = 0.5 * (bmax.x - bmin.x);
        double z0 = bmin.z, z1 = bmax.z;
        double r2 = r * r;
        for (int i = 0; i < ss->surface.n; i++) {
            const SSurface *s = &ss->surface[i];
            if (s->degm == 1 && s->degn == 1) continue;
            int u_ends[2] = { 0, s->degm };
            int v_ends[2] = { 0, s->degn };
            for (int iu = 0; iu < 2; iu++) {
                for (int iv = 0; iv < 2; iv++) {
                    Vector p = s->ctrl[u_ends[iu]][v_ends[iv]];
                    double rad2 = (p.x - cx)*(p.x - cx) + (p.y - cy)*(p.y - cy);
                    if (!ulp2_ok(rad2, r2)) return false;
                    if (!ulp2_ok(p.z, z0) && !ulp2_ok(p.z, z1)) return false;
                }
            }
        }
        if (n_recognized_quadrics) *n_recognized_quadrics = cyl_srfs;
        *out = CagMakeCylinderZ(BREP_NF_Q, (i64)std::llround(cx), (i64)std::llround(cy),
                                (i64)std::llround(z0), (i64)std::llround(z1),
                                (i64)std::llround(r), 0);
        return true;
    }

    if (deg22_srfs == 8 && ss->surface.n == 8) {
        double cx = 0.5 * (bmin.x + bmax.x), cy = 0.5 * (bmin.y + bmax.y), cz = 0.5 * (bmin.z + bmax.z);
        double r = 0.5 * (bmax.x - bmin.x);
        double r2 = r * r;
        for (int i = 0; i < ss->surface.n; i++) {
            const SSurface *s = &ss->surface[i];
            int ends[2] = { 0, 2 };
            for (int iu = 0; iu < 2; iu++) {
                for (int iv = 0; iv < 2; iv++) {
                    Vector p = s->ctrl[ends[iu]][ends[iv]];
                    double d2 = (p.x - cx)*(p.x - cx) + (p.y - cy)*(p.y - cy) + (p.z - cz)*(p.z - cz);
                    if (!ulp2_ok(d2, r2)) return false;
                }
            }
        }
        if (n_recognized_quadrics) *n_recognized_quadrics = deg22_srfs;
        *out = CagMakeSphere((i64)std::llround(cx), (i64)std::llround(cy),
                             (i64)std::llround(cz), (i64)std::llround(r));
        return true;
    }

    if (deg22_srfs == 16 && ss->surface.n == 16) {
        double cx = 0.5 * (bmin.x + bmax.x), cy = 0.5 * (bmin.y + bmax.y), cz = 0.5 * (bmin.z + bmax.z);
        double r_min = 0.5 * (bmax.z - bmin.z);
        double R_maj = 0.5 * (bmax.x - bmin.x) - r_min;
        if (R_maj <= r_min || r_min <= 0.0) return false;
        double r2 = r_min * r_min;
        for (int i = 0; i < ss->surface.n; i++) {
            const SSurface *s = &ss->surface[i];
            int ends[2] = { 0, 2 };
            for (int iu = 0; iu < 2; iu++) {
                for (int iv = 0; iv < 2; iv++) {
                    Vector p = s->ctrl[ends[iu]][ends[iv]];
                    double rho = std::hypot(p.x - cx, p.y - cy);
                    double dz = p.z - cz;
                    double minor_d2 = (rho - R_maj)*(rho - R_maj) + dz*dz;
                    if (!ulp2_ok(minor_d2, r2)) return false;
                }
            }
        }
        if (n_recognized_quadrics) *n_recognized_quadrics = deg22_srfs;
        CagShell tor = CagMakeTorus((i64)std::llround(R_maj), (i64)std::llround(r_min));
        i64 tx = (i64)std::llround(cx), ty = (i64)std::llround(cy), tz = (i64)std::llround(cz);
        if (tx != 0 || ty != 0 || tz != 0) {
            *out = CagTransformAxisAngle(tor, BREP_NF_Q, 2, 0, tx, ty, tz);
        } else {
            *out = std::move(tor);
        }
        return true;
    }

    return false;
}

u64 CagExportToSMesh(BrepCtx *ctx, const BrepShell *sh, SMesh *sm,
                     u32 curve_segs, double *signed_vol_out, bool *x64_watertight_out) {
    BrepMeshOut bm;
    u64 rc = brep_export_mesh(ctx, &bm, sh, curve_segs, 0);
    if (rc != BREP_OK) {
        brep_mesh_free(&bm);
        return rc;
    }
    u64 wt_rc = (bm.n_tris > 0u) ? brep_x64_verify_mesh_out_watertight(ctx, &bm) : BREP_OK;
    if (x64_watertight_out) *x64_watertight_out = (wt_rc == BREP_OK);
    if (signed_vol_out) *signed_vol_out = brep_mesh_signed_volume(&bm);
    for (u32 i = 0; i < bm.n_tris; i++) {
        const BrepTri &t = bm.tris[i];
        STriMeta meta = {};
        if (t.face_id < sh->n_faces) {
            const BrepFace &bf = sh->faces[t.face_id];
            meta.face = (uint32_t)bf.user_face_entity;
            meta.color = unpack_argb32(bf.user_color);
        } else {
            meta.face = 0u;
            meta.color = RGBi(180, 180, 180);
        }
        STriangle st = {};
        st.meta = meta;
        st.a = Vector::From(t.a[0], t.a[1], t.a[2]);
        st.b = Vector::From(t.b[0], t.b[1], t.b[2]);
        st.c = Vector::From(t.c[0], t.c[1], t.c[2]);
        st.an = Vector::From(t.n[0], t.n[1], t.n[2]);
        st.bn = st.an;
        st.cn = st.an;
        sm->AddTriangle(&st);
    }
    brep_mesh_free(&bm);
    return BREP_OK;
}

bool CagExportToSShell(const BrepShell *sh, SShell *out, int *n_closed_loops_split, BrepCtx *ctx) {
    out->Clear();
    if (n_closed_loops_split) *n_closed_loops_split = 0;
    if (sh->n_faces == 0) return true;
    std::vector<BrepX64ExportLoop> x64_loops;

    // 1. Add all SSurfaces first so every SCurve receives valid incident (surfA, surfB) handles!
    std::vector<hSSurface> face_to_hss(sh->n_faces);
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepFace &f = sh->faces[fi];
        const BrepSurf &s = sh->surfs[f.surf_id];
        SSurface ss = {};

        Vector O = Vector::From(nfe_to_double(&sh->nf, &s.origin.x),
                                nfe_to_double(&sh->nf, &s.origin.y),
                                nfe_to_double(&sh->nf, &s.origin.z));
        Vector E1 = Vector::From(nfe_to_double(&sh->nf, &s.e1.x),
                                 nfe_to_double(&sh->nf, &s.e1.y),
                                 nfe_to_double(&sh->nf, &s.e1.z));
        Vector E2 = Vector::From(nfe_to_double(&sh->nf, &s.e2.x),
                                 nfe_to_double(&sh->nf, &s.e2.y),
                                 nfe_to_double(&sh->nf, &s.e2.z));
        Vector Ax = Vector::From(nfe_to_double(&sh->nf, &s.axis.x),
                                 nfe_to_double(&sh->nf, &s.axis.y),
                                 nfe_to_double(&sh->nf, &s.axis.z));

        if (s.kind == BREP_SURF_PLANE) {
            // SolveSpace SSurface::FromPlane(pt, u, v) puts ctrl[1][0]=pt+v, ctrl[0][1]=pt+u,
            // so NormalAt() = tu x tv = v x u; pass (E2, E1) so NormalAt() == E1 x E2 (outward)!
            ss = SSurface::FromPlane(O, E2, E1);
        } else if (s.kind == BREP_SURF_CYLINDER) {
            double R = nfe_to_double(&sh->nf, &s.r_major);
            double z0 = nfe_to_double(&sh->nf, &s.z0), z1 = nfe_to_double(&sh->nf, &s.z1);
            ss.degm = 2; ss.degn = 1;
            Vector cu[3] = { O.Plus(E1.ScaledBy(R)), O.Plus(E1.Plus(E2).ScaledBy(R)), O.Plus(E2.ScaledBy(R)) };
            double w[3] = { 1.0, 1.0, 2.0 };
            for (int i = 0; i < 3; i++) {
                ss.ctrl[i][0] = cu[i].Plus(Ax.ScaledBy(z0)); ss.weight[i][0] = w[i];
                ss.ctrl[i][1] = cu[i].Plus(Ax.ScaledBy(z1)); ss.weight[i][1] = w[i];
            }
        } else if (s.kind == BREP_SURF_SPHERE) {
            double R = nfe_to_double(&sh->nf, &s.r_major);
            ss.degm = 2; ss.degn = 2;
            double wu[3] = { 1.0, 1.0, 2.0 }, wv[3] = { 1.0, 1.0, 2.0 };
            double cu_p[3] = {1, 1, 0}, su_p[3] = {0, 1, 1};
            double rv_p[3] = {0, 1, 1}, av_p[3] = {-1, -1, 0};
            if (s.hemi == 1) { rv_p[0]=1; rv_p[1]=1; rv_p[2]=0; av_p[0]=0; av_p[1]=1; av_p[2]=1; }
            for (int i = 0; i < 3; i++) {
                for (int j = 0; j < 3; j++) {
                    ss.ctrl[i][j] = O.Plus(E1.ScaledBy(R*rv_p[j]*cu_p[i]))
                                     .Plus(E2.ScaledBy(R*rv_p[j]*su_p[i]))
                                     .Plus(Ax.ScaledBy(R*av_p[j]));
                    ss.weight[i][j] = wu[i] * wv[j];
                }
            }
        } else if (s.kind == BREP_SURF_CONE) {
            double k = nfe_to_double(&sh->nf, &s.r_major);
            double z0 = nfe_to_double(&sh->nf, &s.z0), z1 = nfe_to_double(&sh->nf, &s.z1);
            double r0 = k * z0, r1 = k * z1;
            ss.degm = 2; ss.degn = 1;
            double cu_p[3] = {1, 1, 0}, su_p[3] = {0, 1, 1};
            double w[3] = { 1.0, 1.0, 2.0 };
            for (int i = 0; i < 3; i++) {
                Vector dir = E1.ScaledBy(cu_p[i]).Plus(E2.ScaledBy(su_p[i]));
                ss.ctrl[i][0] = O.Plus(dir.ScaledBy(r0)).Plus(Ax.ScaledBy(z0)); ss.weight[i][0] = w[i];
                ss.ctrl[i][1] = O.Plus(dir.ScaledBy(r1)).Plus(Ax.ScaledBy(z1)); ss.weight[i][1] = w[i];
            }
        } else if (s.kind == BREP_SURF_HYPERBOLOID) {
            double R0 = nfe_to_double(&sh->nf, &s.r_major);
            double sl = nfe_to_double(&sh->nf, &s.r_minor);
            double zv[2] = { nfe_to_double(&sh->nf, &s.z0), nfe_to_double(&sh->nf, &s.z1) };
            ss.degm = 2; ss.degn = 1;
            double cu_p[3] = {1, 1, 0}, su_p[3] = {0, 1, 1};
            double w[3] = { 1.0, 1.0, 2.0 };
            for (int i = 0; i < 3; i++) {
                for (int j = 0; j < 2; j++) {
                    double sz = sl * zv[j];
                    double c1 = R0 * cu_p[i] - sz * su_p[i];
                    double c2 = R0 * su_p[i] + sz * cu_p[i];
                    ss.ctrl[i][j] = O.Plus(E1.ScaledBy(c1)).Plus(E2.ScaledBy(c2)).Plus(Ax.ScaledBy(zv[j]));
                    ss.weight[i][j] = w[i];
                }
            }
        } else if (s.kind == BREP_SURF_TORUS) {
            double R = nfe_to_double(&sh->nf, &s.r_major), r = nfe_to_double(&sh->nf, &s.r_minor);
            ss.degm = 2; ss.degn = 2;
            double wu[3] = { 1.0, 1.0, 2.0 }, wv[3] = { 1.0, 1.0, 2.0 };
            double cu_p[3] = {1, 1, 0}, su_p[3] = {0, 1, 1};
            double cv_p[3] = {1, 1, 0}, sv_p[3] = {0, 1, 1};
            int qv = s.minor_quad & 3;
            for (int i = 0; i < 3; i++) {
                for (int j = 0; j < 3; j++) {
                    double rho = (qv==0)?cv_p[j] : (qv==1)?-sv_p[j] : (qv==2)?-cv_p[j] : sv_p[j];
                    double zeta = (qv==0)?sv_p[j] : (qv==1)?cv_p[j] : (qv==2)?-sv_p[j] : -cv_p[j];
                    double rad = R + r * rho;
                    ss.ctrl[i][j] = O.Plus(E1.ScaledBy(rad*cu_p[i]))
                                     .Plus(E2.ScaledBy(rad*su_p[i]))
                                     .Plus(Ax.ScaledBy(r*zeta));
                    ss.weight[i][j] = wu[i] * wv[j];
                }
            }
        }
        // Set face provenance metadata AFTER SSurface::FromPlane so it is never overwritten!
        ss.color = unpack_argb32(f.user_color);
        ss.face  = (uint32_t)f.user_face_entity;
        if (f.orient < 0) ss.Reverse();
        face_to_hss[fi] = out->surface.AddAndAssignId(&ss);
    }

    // Map each GeomCurve -> its two incident SSurface handles (required by upstream SShell::MakeFromBoolean!)
    std::vector<u32> gc_faceA(sh->n_gcurves, UINT32_MAX);
    std::vector<u32> gc_faceB(sh->n_gcurves, UINT32_MAX);
    for (u32 h = 0; h < sh->n_hes; h++) {
        u32 gcid = sh->hes[h].geom_curve_id;
        u32 fid = sh->hes[h].face_id;
        if (gcid >= sh->n_gcurves || fid >= sh->n_faces) continue;
        if (gc_faceA[gcid] == UINT32_MAX) {
            gc_faceA[gcid] = fid;
        } else if (gc_faceB[gcid] == UINT32_MAX && fid != gc_faceA[gcid]) {
            gc_faceB[gcid] = fid;
        }
    }

    // 2. Export every canonical GeomCurve into out->curve with valid surfA/surfB!
    std::vector<std::vector<hSCurve>> gc_to_hsc(sh->n_gcurves);
    for (u32 i = 0; i < sh->n_gcurves; i++) {
        const BrepGeomCurve &gc = sh->gcurves[i];
        if (gc.is_pole || gc.n_pts < 2) continue;
        hSSurface hsA = (gc_faceA[i] < sh->n_faces) ? face_to_hss[gc_faceA[i]] : face_to_hss[0];
        hSSurface hsB = (gc_faceB[i] < sh->n_faces) ? face_to_hss[gc_faceB[i]] : hsA;
        bool is_closed_single = (gc.v_start == gc.v_end && gc.n_pts >= 3);
        if (is_closed_single) {
            if (n_closed_loops_split) (*n_closed_loops_split)++;
            u32 mid = gc.n_pts / 2u;
            for (int half = 0; half < 2; half++) {
                u32 s0 = (half == 0) ? 0u : mid;
                u32 s1 = (half == 0) ? mid : (gc.n_pts - 1u);
                SCurve sc = {};
                sc.isExact = false;
                sc.surfA = hsA;
                sc.surfB = hsB;
                for (u32 k = s0; k <= s1; k++) {
                    SCurvePt pt = {};
                    pt.p = Vector::From(gc.pts_xyz[k*3+0], gc.pts_xyz[k*3+1], gc.pts_xyz[k*3+2]);
                    pt.vertex = (k == s0 || k == s1);
                    sc.pts.Add(&pt);
                }
                gc_to_hsc[i].push_back(out->curve.AddAndAssignId(&sc));
            }
        } else {
            SCurve sc = {};
            sc.surfA = hsA;
            sc.surfB = hsB;
            sc.isExact = (gc.n_pts == 2);
            if (sc.isExact) {
                sc.exact = SBezier::From(
                    Vector::From(gc.pts_xyz[0], gc.pts_xyz[1], gc.pts_xyz[2]),
                    Vector::From(gc.pts_xyz[3], gc.pts_xyz[4], gc.pts_xyz[5]));
            }
            for (u32 k = 0; k < gc.n_pts; k++) {
                SCurvePt pt = {};
                pt.p = Vector::From(gc.pts_xyz[k*3+0], gc.pts_xyz[k*3+1], gc.pts_xyz[k*3+2]);
                pt.vertex = (k == 0 || k == gc.n_pts - 1u);
                sc.pts.Add(&pt);
            }
            gc_to_hsc[i].push_back(out->curve.AddAndAssignId(&sc));
        }
    }

    // 3. Attach STrimBys to each SSurface & certify all trimming loops live via verified x86-64!
    // NOTE: SolveSpace SSurface::EdgeNormalsWithinSurface defines enout = (a - b) x surfn = surfn x T,
    // enin = T x surfn -> outer trim loops must run CW (and holes CCW) when viewed from outward surfn!
    // BrepShell UV loops are CCW outer / CW hole (after f.orient), so we reverse traversal here.
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepFace &f = sh->faces[fi];
        const BrepSurf &s = sh->surfs[f.surf_id];
        SSurface *ss = out->surface.FindById(face_to_hss[fi]);
        bool rev_face = (f.orient < 0);
        bool ss_rev = !rev_face; // flip BrepShell CCW-outer -> SolveSpace CW-outer
        for (u32 li = 0; li < f.n_loops; li++) {
            const BrepUvLoop &lp = f.loops[li];
            u32 loop_trims = 0u;
            u32 loop_flags = 0u;
            bool loop_has_curved = false;
            for (u32 step = 0; step < lp.n_segs; step++) {
                u32 si = ss_rev ? (lp.n_segs - 1u - step) : step;
                const BrepUvSeg &seg = lp.segs[si];
                if (seg.kind == BREP_UV_SEG_ALG) loop_has_curved = true;
                if (seg.kind == BREP_UV_SEG_POLE || seg.geom_curve_id == UINT32_MAX) {
                    loop_flags |= 1u;
                    continue;
                }
                const auto &hlist = gc_to_hsc[seg.geom_curve_id];
                bool back = seg.curve_reversed ^ ss_rev;
                if (!back) {
                    for (size_t k = 0; k < hlist.size(); k++) {
                        STrimBy stb = STrimBy::EntireCurve(out, hlist[k], false);
                        if (stb.start.EqualsExactly(stb.finish)) return false;
                        ss->trim.Add(&stb);
                        loop_trims++;
                    }
                } else {
                    for (size_t k = hlist.size(); k > 0; k--) {
                        STrimBy stb = STrimBy::EntireCurve(out, hlist[k - 1], true);
                        if (stb.start.EqualsExactly(stb.finish)) return false;
                        ss->trim.Add(&stb);
                        loop_trims++;
                    }
                }
            }
            u32 x64_sk = (s.kind == BREP_SURF_PLANE && loop_has_curved) ? 2u : (u32)s.kind;
            BrepX64ExportLoop xl = { x64_sk, loop_trims, (li == 0u) ? 1u : 0u, loop_flags };
            x64_loops.push_back(xl);
        }
    }
    if (!x64_loops.empty()) {
        if (brep_x64_check_export_loops(ctx, x64_loops.data(), (u64)x64_loops.size()) != BREP_OK) {
            return false;
        }
    }
    return true;
}

bool CagExportToStep(const BrepShell *sh, const char *path) {
    if (!sh || !path) return false;
    return brep_export_step_verified_v2(
        &CagThreadLocalCtx(), sh, path, "SolveSpace_VerifiedBRep", BREP_STEP_FLAG_AP214) == BREP_OK;
}

bool CagExportToStepAp242(const BrepShell *sh, const char *path) {
    if (!sh || !path) return false;
    return brep_export_step_verified_v2(
        &CagThreadLocalCtx(), sh, path, "SolveSpace_VerifiedBRep", BREP_STEP_FLAG_AP242) == BREP_OK;
}

bool CagVerifyStepWatertight(const char *path, const BrepShell *ref_sh, BrepStepVerifyReport *rep) {
    return brep_verify_step_watertight(path, ref_sh, rep) == BREP_OK;
}

bool CagVerifyStepFileX64(const char *path, BrepStepVerifyReport *rep, bool strict) {
    return brep_verify_step_file_x64(
        &CagThreadLocalCtx(), path,
        strict ? BREP_STEPV_FLAG_STRICT : BREP_STEPV_FLAG_COMPAT, rep) == BREP_OK;
}

bool CagVerifyShellSheetsX64(BrepCtx *ctx, const BrepShell *sh) {
    if (!sh || sh->n_sheets == 0u || sh->n_faces == 0u || sh->n_hes == 0u) {
        return false;
    }
#ifdef BREP_LINK_VERIFIED_X64
    for (u32 s = 0u; s < sh->n_sheets; s++) {
        std::vector<u32> he_loc(sh->n_hes, UINT32_MAX);
        std::vector<u32> tv_loc(sh->n_tverts ? sh->n_tverts : 1u, UINT32_MAX);
        std::vector<u32> te_loc(sh->n_tedges ? sh->n_tedges : 1u, UINT32_MAX);
        std::vector<u32> fa_loc(sh->n_faces ? sh->n_faces : 1u, UINT32_MAX);
        u32 n_he_s = 0u, l_tv = 0u, l_te = 0u, l_fa = 0u;
        for (u32 h = 0u; h < sh->n_hes; h++) {
            u32 fi = sh->hes[h].face_id;
            if (fi >= sh->n_faces || sh->faces[fi].sheet_id != s) continue;
            he_loc[h] = n_he_s++;
            if (fa_loc[fi] == UINT32_MAX) fa_loc[fi] = l_fa++;
            u32 stv = sh->hes[h].src_topo_vert;
            if (stv < sh->n_tverts && tv_loc[stv] == UINT32_MAX) tv_loc[stv] = l_tv++;
            u32 dtv = sh->hes[h].dst_topo_vert;
            if (dtv < sh->n_tverts && tv_loc[dtv] == UINT32_MAX) tv_loc[dtv] = l_tv++;
            u32 te = sh->hes[h].topo_edge_id;
            if (te < sh->n_tedges && te_loc[te] == UINT32_MAX) te_loc[te] = l_te++;
        }
        if (n_he_s == 0u) return false;
        std::vector<BrepX64HalfEdge> shes(n_he_s);
        for (u32 h = 0u; h < sh->n_hes; h++) {
            u32 lh = he_loc[h];
            if (lh == UINT32_MAX) continue;
            const BrepHalfEdge &src = sh->hes[h];
            shes[lh] = BrepX64HalfEdge{
                (src.src_topo_vert < sh->n_tverts) ? tv_loc[src.src_topo_vert] : UINT32_MAX,
                (src.dst_topo_vert < sh->n_tverts) ? tv_loc[src.dst_topo_vert] : UINT32_MAX,
                src.src_geom_vert,
                src.dst_geom_vert,
                (src.topo_edge_id < sh->n_tedges) ? te_loc[src.topo_edge_id] : UINT32_MAX,
                src.geom_curve_id,
                (src.face_id < sh->n_faces) ? fa_loc[src.face_id] : UINT32_MAX,
                (src.twin_he < sh->n_hes) ? he_loc[src.twin_he] : UINT32_MAX,
                (src.next_he < sh->n_hes) ? he_loc[src.next_he] : UINT32_MAX,
                (src.prev_he < sh->n_hes) ? he_loc[src.prev_he] : UINT32_MAX,
                src.is_pole ? 1u : 0u,
                0u,
            };
        }
        u64 rc = leanqbe_brep_check_sheet_topo(
            shes.data(), (u64)n_he_s, (u64)l_tv, (u64)l_te, (u64)l_fa,
            (u64)sh->sheets[s].n_hole_rings);
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        if (rc != BREP_OK) return false;
    }
    return true;
#else
    (void)ctx;
    return true;
#endif
}

} // namespace SolveSpace
