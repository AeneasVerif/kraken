// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// R08: Coincident Cubic-Bezier Union, Hourglass r=0 Pinch Lathes & STEP AP214 Export.

// ============================================================================
// R08a: Coincident Cubic-Bezier Extrude Union
// ============================================================================

namespace {

static RatPatch make_cubic_wall_patch(const BrepNumField *nf,
                                      const CubicCurve2D &crv, bool rev_u,
                                      const Rat &z0, const Rat &z1) {
    u32 d = nf->deg;
    RatPatch p;
    p.init(d, RatPatchKind::BEZIER);
    p.deg_u = 3;
    p.deg_v = 1;
    p.is_rational = false;
    for (int i = 0; i <= 3; i++) {
        int idx = rev_u ? (3 - i) : i;
        p.ctrl[i][0] = Vec3Nf(d, crv.p[idx].x, crv.p[idx].y, z0);
        p.ctrl[i][1] = Vec3Nf(d, crv.p[idx].x, crv.p[idx].y, z1);
    }
    return p;
}

static RatCurve3D make_cubic_curve_3d(const BrepNumField *nf,
                                      const CubicCurve2D &crv, bool rev_u, const Rat &z) {
    u32 d = nf->deg;
    RatCurve3D c;
    c.init(d, 3);
    c.is_rational = false;
    for (int i = 0; i <= 3; i++) {
        int idx = rev_u ? (3 - i) : i;
        c.ctrl[i] = Vec3Nf(d, crv.p[idx].x, crv.p[idx].y, z);
    }
    return c;
}

// Exact analytical 2D area enclosed by cubic C(u) + closing polygonal chain via Green's theorem!
static double cubic_extrude_profile_area(const CubicExtrudeSpec &spec) {
    auto eval_c = [&](double u, double &x, double &y, double &dx, double &dy) {
        double B[4], dB[4];
        bernstein_eval(3, u, B, dB);
        x = y = dx = dy = 0.0;
        for (int i = 0; i < 4; i++) {
            int idx = spec.curve_reversed_in_loop ? (3 - i) : i;
            double px = spec.curve.p[idx].x.toDouble(), py = spec.curve.p[idx].y.toDouble();
            x += B[i] * px; y += B[i] * py;
            dx += dB[i] * px; dy += dB[i] * py;
        }
    };
    double area2 = integrate_01([&](double u) {
        double x, y, dx, dy;
        eval_c(u, x, y, dx, dy);
        return x * dy - y * dx;
    });
    const RatPt2 &c_start = spec.curve_reversed_in_loop ? spec.curve.p[3] : spec.curve.p[0];
    const RatPt2 &c_end   = spec.curve_reversed_in_loop ? spec.curve.p[0] : spec.curve.p[3];
    std::vector<RatPt2> chain;
    chain.push_back(c_end);
    for (const auto &pt : spec.poly_chain) chain.push_back(pt);
    chain.push_back(c_start);
    for (size_t i = 0; i + 1u < chain.size(); i++) {
        area2 += chain[i].x.toDouble() * chain[i + 1u].y.toDouble()
               - chain[i + 1u].x.toDouble() * chain[i].y.toDouble();
    }
    return 0.5 * area2;
}

struct ExactPlaneEq {
    Rat nx, ny, nz, d; // exact plane nx*x + ny*y + nz*z = d with outward normal (nx, ny, nz)
};

// Canonicalize a non-zero rational plane equation to check algebraic coplanarity and relative orientation:
// returns true iff planeA and planeB lie on the EXACT same geometric plane, setting orient_a and orient_b
// in {0, 1} relative to the canonical (first non-zero component > 0) plane normal.
static bool planes_coplanar_exact(const ExactPlaneEq &a, const ExactPlaneEq &b,
                                  u32 *orient_a_out, u32 *orient_b_out) {
    auto first_nonzero_sign = [](const ExactPlaneEq &p) -> int {
        if (!p.nx.isZero()) return p.nx.sign();
        if (!p.ny.isZero()) return p.ny.sign();
        if (!p.nz.isZero()) return p.nz.sign();
        return 0;
    };
    int sa = first_nonzero_sign(a);
    int sb = first_nonzero_sign(b);
    if (sa == 0 || sb == 0) return false;

    auto first_nonzero_val = [](const ExactPlaneEq &p) -> Rat {
        if (!p.nx.isZero()) return r_abs(p.nx);
        if (!p.ny.isZero()) return r_abs(p.ny);
        return r_abs(p.nz);
    };
    Rat mag_a = first_nonzero_val(a);
    Rat mag_b = first_nonzero_val(b);
    Rat sign_a(sa), sign_b(sb);

    // Canonical plane coefficients = (sign / mag) * (nx, ny, nz, d) -> first non-zero component == +1
    Rat ca[4] = {
        r_div(r_mul(sign_a, a.nx), mag_a), r_div(r_mul(sign_a, a.ny), mag_a),
        r_div(r_mul(sign_a, a.nz), mag_a), r_div(r_mul(sign_a, a.d),  mag_a)
    };
    Rat cb[4] = {
        r_div(r_mul(sign_b, b.nx), mag_b), r_div(r_mul(sign_b, b.ny), mag_b),
        r_div(r_mul(sign_b, b.nz), mag_b), r_div(r_mul(sign_b, b.d),  mag_b)
    };
    for (int k = 0; k < 4; k++) {
        if (!r_eq(ca[k], cb[k])) return false;
    }
    if (orient_a_out) *orient_a_out = (sa > 0) ? 1u : 0u;
    if (orient_b_out) *orient_b_out = (sb > 0) ? 1u : 0u;
    return true;
}

// Certify mergeability of TWO genuinely planar coplanar faces (`loop_a` and `loop_b`) meeting along
// a real shared opposite seam edge (`seam_idx_a` in `loop_a`, `seam_idx_b` in `loop_b`) by building
// the full 2-face UV half-edge array and invoking LIVE x86-64 leanqbe_brep_coplanar_faces_mergeable!
static bool verify_planar_coplanar_merge_x64(BrepCtx *ctx,
                                             const ExactPlaneEq &plane_a,
                                             const ExactPlaneEq &plane_b,
                                             const std::vector<u32> &loop_a_verts,
                                             const std::vector<u32> &loop_b_verts,
                                             u32 seam_idx_a,
                                             u32 seam_idx_b,
                                             bool seam_is_line) {
    u32 na = (u32)loop_a_verts.size();
    u32 nb = (u32)loop_b_verts.size();
    if (na < 3u || nb < 3u || seam_idx_a >= na || seam_idx_b >= nb) return false;

    u32 orient_a = 0u, orient_b = 1u;
    bool same_plane = planes_coplanar_exact(plane_a, plane_b, &orient_a, &orient_b);
    u32 surf_id_a = 1u;
    u32 surf_id_b = same_plane ? 1u : 2u;

    u32 n_he = na + nb;
    std::vector<BrepX64UvHalfEdge> hes(n_he);
    u32 base_fl = BREP_X64_UV_HE_LINE | BREP_X64_UV_HE_ACTIVE;
    u32 seam_fl = (seam_is_line ? BREP_X64_UV_HE_LINE : 0u) | BREP_X64_UV_HE_ACTIVE;

    for (u32 k = 0; k < na; k++) {
        u32 vf = loop_a_verts[k];
        u32 vt = loop_a_verts[(k + 1u) % na];
        hes[k] = BrepX64UvHalfEdge{
            vf, vt, UINT32_MAX,
            (k + 1u) % na, (k + na - 1u) % na,
            0u, (k == seam_idx_a) ? seam_fl : base_fl, 0u
        };
    }
    for (u32 k = 0; k < nb; k++) {
        u32 vf = loop_b_verts[k];
        u32 vt = loop_b_verts[(k + 1u) % nb];
        hes[na + k] = BrepX64UvHalfEdge{
            vf, vt, UINT32_MAX,
            na + ((k + 1u) % nb), na + ((k + nb - 1u) % nb),
            1u, (k == seam_idx_b) ? seam_fl : base_fl, 0u
        };
    }
    u32 e1 = seam_idx_a;
    u32 e2 = na + seam_idx_b;
    // Link twin seam ONLY when actual vertex IDs are exact opposites!
    if (hes[e1].v_from == hes[e2].v_to && hes[e1].v_to == hes[e2].v_from) {
        hes[e1].twin = e2;
        hes[e2].twin = e1;
    }

    BrepX64CoplanarFaceDesc fd1 = { surf_id_a, 1u /* BREP_SURF_PLANE */, orient_a, 0u, 0u, 1u, 0u, na };
    BrepX64CoplanarFaceDesc fd2 = { surf_id_b, 1u /* BREP_SURF_PLANE */, orient_b, 0u, 0u, 1u, na, nb };
#ifdef BREP_LINK_VERIFIED_X64
    u64 rc = leanqbe_brep_coplanar_faces_mergeable(&fd1, &fd2, hes.data(), (u64)n_he, (u64)e1);
    if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_COPLANAR_FACES_MERGEABLE, BREP_X64_MOD_UV_ARRANGE);
    return (rc == 1ULL);
#else
    (void)ctx;
    return same_plane && (orient_a == orient_b) &&
           (hes[e1].twin == e2) && (hes[e2].twin == e1) &&
           (fd1.surf_kind == 1u) && (fd2.surf_kind == 1u);
#endif
}

} // namespace

bool DetectCubicExtrudeCoincidence(const BrepNumField *nf,
                                   const RatPatch &wallA,
                                   const RatPatch &wallB,
                                   i32 *normal_dot_out) {
    if (!nf || wallA.kind != RatPatchKind::BEZIER || wallB.kind != RatPatchKind::BEZIER) return false;
    if (wallA.deg_u != 3 || wallA.deg_v != 1 || wallB.deg_u != 3 || wallB.deg_v != 1) return false;
    bool fwd = true, rev = true;
    for (int i = 0; i <= 3; i++) {
        if (!nf_eq(nf, wallA.ctrl[i][0].x, wallB.ctrl[i][0].x) ||
            !nf_eq(nf, wallA.ctrl[i][0].y, wallB.ctrl[i][0].y)) fwd = false;
        if (!nf_eq(nf, wallA.ctrl[i][0].x, wallB.ctrl[3 - i][0].x) ||
            !nf_eq(nf, wallA.ctrl[i][0].y, wallB.ctrl[3 - i][0].y)) rev = false;
    }
    if (!fwd && !rev) return false;
    // Check z-intervals overlap or abut: max(zA0, zB0) <= min(zA1, zB1)
    Nf zA0 = wallA.ctrl[0][0].z, zA1 = wallA.ctrl[0][1].z;
    Nf zB0 = wallB.ctrl[0][0].z, zB1 = wallB.ctrl[0][1].z;
    if (nf_sgn(nf, nf_sub(nf, zA1, zB0)) < 0 || nf_sgn(nf, nf_sub(nf, zB1, zA0)) < 0) return false;
    if (normal_dot_out) *normal_dot_out = fwd ? 1 : -1;
    return true;
}

bool UnionCoincidentCubicExtrudes(BrepCtx *ctx,
                                  const CubicExtrudeSpec &extA,
                                  const CubicExtrudeSpec &extB,
                                  RatBrep *out,
                                  CoincidentCubicUnionReport *rep,
                                  u32 nu, u32 nv) {
    if (!out) return false;
    CoincidentCubicUnionReport r;
    u64 calls_before = ctx ? brep_x64_stats_total(&ctx->x64_stats) : 0ULL;

    out->reset(BREP_NF_Q);
    const BrepNumField *nf = &out->nf;
    const u32 d = nf->deg;

    RatPatch wallA = make_cubic_wall_patch(nf, extA.curve, extA.curve_reversed_in_loop, extA.z0, extA.z1);
    RatPatch wallB = make_cubic_wall_patch(nf, extB.curve, extB.curve_reversed_in_loop, extB.z0, extB.z1);

    i32 ndot = 0;
    if (!DetectCubicExtrudeCoincidence(nf, wallA, wallB, &ndot)) {
        r.diag.setError(CagStatus::ERR_BOOLEAN_FAIL, "R08A_NOT_COINCIDENT",
                        "Cubic-Bezier extruded walls are not algebraically coincident");
        if (rep) *rep = r;
        return false;
    }
    r.coincident_detected = true;
    r.normal_dot = ndot;

    if (ndot == 1) {
        // R08a-1: Same-normal overlapping/flush-stacked coincident cubic wall merge!
        // Verify identical closing polygon chain
        if (extA.poly_chain.size() != extB.poly_chain.size()) {
            r.diag.setError(CagStatus::ERR_BOOLEAN_FAIL, "R08A1_PROFILE_MISMATCH",
                            "Stacked extrusions must share identical 2D profile");
            if (rep) *rep = r;
            return false;
        }
        for (size_t i = 0; i < extA.poly_chain.size(); i++) {
            if (!rat_pt_eq(extA.poly_chain[i], extB.poly_chain[i])) {
                r.diag.setError(CagStatus::ERR_BOOLEAN_FAIL, "R08A1_PROFILE_MISMATCH",
                                "Stacked extrusions differ in polygon chain");
                if (rep) *rep = r;
                return false;
            }
        }
        Rat z_lo = (r_cmp(extA.z0, extB.z0) <= 0) ? extA.z0 : extB.z0;
        Rat z_hi = (r_cmp(extA.z1, extB.z1) >= 0) ? extA.z1 : extB.z1;

        const RatPt2 &c_start = extA.curve_reversed_in_loop ? extA.curve.p[3] : extA.curve.p[0];
        const RatPt2 &c_end   = extA.curve_reversed_in_loop ? extA.curve.p[0] : extA.curve.p[3];
        std::vector<RatPt2> verts2d;
        verts2d.push_back(c_start);
        verts2d.push_back(c_end);
        for (const auto &pt : extA.poly_chain) verts2d.push_back(pt);
        size_t nv2 = verts2d.size();
        if (nv2 < 3u) {
            r.diag.setError(CagStatus::ERR_BOOLEAN_FAIL, "R08A1_DEGEN_PROFILE",
                            "Stacked extrusion profile has fewer than 3 vertices");
            if (rep) *rep = r;
            return false;
        }

        // Curved deg-(3,1) cubic-Bezier wall coincidence was certified algebraically by
        // DetectCubicExtrudeCoincidence above; now certify EVERY genuinely planar coplanar
        // side wall merge (extA quad + extB quad sharing the horizontal seam edge at z_seam)
        // LIVE via verified x86-64 leanqbe_brep_coplanar_faces_mergeable!
        bool all_planar_walls_ok = true;
        for (size_t i = 1u; i < nv2; i++) {
            size_t ni = (i + 1u) % nv2;
            Rat dx = r_sub(verts2d[ni].x, verts2d[i].x);
            Rat dy = r_sub(verts2d[ni].y, verts2d[i].y);
            Rat nx = dy, ny = r_neg(dx), nz(0);
            Rat d_a = r_add(r_mul(nx, verts2d[i].x), r_mul(ny, verts2d[i].y));
            // Same edge on extB (checked identical above, computed independently from extB)
            const RatPt2 &b_p0 = (i == 1u)
                ? (extB.curve_reversed_in_loop ? extB.curve.p[0] : extB.curve.p[3])
                : extB.poly_chain[i - 2u];
            const RatPt2 &b_p1 = (ni == 0u)
                ? (extB.curve_reversed_in_loop ? extB.curve.p[3] : extB.curve.p[0])
                : extB.poly_chain[ni - 2u];
            Rat bdx = r_sub(b_p1.x, b_p0.x), bdy = r_sub(b_p1.y, b_p0.y);
            Rat bnx = bdy, bny = r_neg(bdx);
            Rat d_b = r_add(r_mul(bnx, b_p0.x), r_mul(bny, b_p0.y));
            ExactPlaneEq plA = { nx, ny, nz, d_a };
            ExactPlaneEq plB = { bnx, bny, Rat(0), d_b };
            // Real 4-edge planar quads meeting along horizontal seam (v2 -> v3 in A, v3 -> v2 in B):
            // Quad A: v0(p0,zA0) -> v1(p1,zA0) -> v2(p1,z_seam) -> v3(p0,z_seam)  (seam = edge 2: v2->v3)
            // Quad B: v3(p0,z_seam) -> v2(p1,z_seam) -> v4(p1,zB1) -> v5(p0,zB1) (seam = edge 0: v3->v2)
            std::vector<u32> loopA = { 0u, 1u, 2u, 3u };
            std::vector<u32> loopB = { 3u, 2u, 4u, 5u };
            if (!verify_planar_coplanar_merge_x64(ctx, plA, plB, loopA, loopB, 2u, 0u, true)) {
                all_planar_walls_ok = false;
                break;
            }
        }
        r.x64_coplanar_mergeable_ok = all_planar_walls_ok;
        if (!r.x64_coplanar_mergeable_ok) {
            r.diag.setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "R08A1_PLANAR_WALL_MERGE_FAIL",
                            "x64 coplanar_faces_mergeable rejected stacked planar side-wall merge");
            if (rep) *rep = r;
            return false;
        }

        std::vector<u32> vb(nv2), vt(nv2), cv_vert(nv2);
        for (size_t i = 0; i < nv2; i++) {
            vb[i] = out->addOrFindVert(Vec3Nf(d, verts2d[i].x, verts2d[i].y, z_lo));
            vt[i] = out->addOrFindVert(Vec3Nf(d, verts2d[i].x, verts2d[i].y, z_hi));
            // Use nv segments along vertical edges adjoining the cubic wall for bit-exact seam vertices!
            if (i == 0u || i == 1u) {
                cv_vert[i] = out->addRatCurve(vb[i], vt[i],
                    make_line_curve_3d(nf, out->gverts[vb[i]].pt, out->gverts[vt[i]].pt), nv);
            } else {
                cv_vert[i] = out->addLineCurve(vb[i], vt[i]);
            }
        }
        // Bottom & top boundary curves (edge 0 is the merged cubic Bezier curve; edges 1..nv2-1 are straight lines)
        std::vector<u32> cb(nv2), ct(nv2);
        cb[0] = out->addRatCurve(vb[0], vb[1],
            make_cubic_curve_3d(nf, extA.curve, extA.curve_reversed_in_loop, z_lo), nu);
        ct[0] = out->addRatCurve(vt[0], vt[1],
            make_cubic_curve_3d(nf, extA.curve, extA.curve_reversed_in_loop, z_hi), nu);
        for (size_t i = 1u; i < nv2; i++) {
            size_t ni = (i + 1u) % nv2;
            cb[i] = out->addLineCurve(vb[i], vb[ni]);
            ct[i] = out->addLineCurve(vt[i], vt[ni]);
        }

        // Single merged seamless degree-(3,1) cubic Bezier wall spanning [z_lo, z_hi]!
        {
            u32 pid = (u32)out->patches.size();
            out->patches.push_back(make_cubic_wall_patch(nf, extA.curve, extA.curve_reversed_in_loop, z_lo, z_hi));
            RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
            RatFaceLoop lp;
            lp.curve_ids = { cb[0], cv_vert[1], ct[0], cv_vert[0] };
            lp.reversed  = { false, false, true, true };
            f.loops.push_back(std::move(lp));
            u32 fid = (u32)out->faces.size();
            out->faces.push_back(std::move(f));
            out->triangulateRectPatchFace(fid, nu, nv);
        }
        // Merged planar side walls
        for (size_t i = 1u; i < nv2; i++) {
            size_t ni = (i + 1u) % nv2;
            Rat dx = r_sub(verts2d[ni].x, verts2d[i].x);
            Rat dy = r_sub(verts2d[ni].y, verts2d[i].y);
            // Outward normal for CCW loop edge (dx, dy) extruded +Z is (dy, -dx, 0)
            RatFaceLoop lp;
            lp.curve_ids = { cb[i], cv_vert[ni], ct[i], cv_vert[i] };
            lp.reversed  = { false, false, true, true };
            add_planar_face_to_brep(*out, 0, out->gverts[vb[i]].pt,
                                    Vec3Nf(d, dx, dy, Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(0), Rat(1)),
                                    Vec3Nf(d, dy, r_neg(dx), Rat(0)), lp);
        }
        // Bottom cap (normal -Z)
        {
            RatFaceLoop lp;
            for (size_t k = 0; k < nv2; k++) {
                size_t ei = nv2 - 1u - k;
                lp.curve_ids.push_back(cb[ei]);
                lp.reversed.push_back(true);
            }
            add_planar_face_to_brep(*out, 0, Vec3Nf(d, Rat(0), Rat(0), z_lo),
                                    Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(-1), Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(0), Rat(-1)), lp);
        }
        // Top cap (normal +Z)
        {
            RatFaceLoop lp;
            for (size_t i = 0; i < nv2; i++) {
                lp.curve_ids.push_back(ct[i]);
                lp.reversed.push_back(false);
            }
            add_planar_face_to_brep(*out, 0, Vec3Nf(d, Rat(0), Rat(0), z_hi),
                                    Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(1), Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(0), Rat(1)), lp);
        }

        r.n_cubic_faces_out = 1u;
        r.n_total_faces_out = (u32)out->faces.size();
        r.expected_volume = cubic_extrude_profile_area(extA) * r_sub(z_hi, z_lo).toDouble();
    } else {
        // R08a-2: Opposite-normal side-by-side coincident cubic wall cancellation + coplanar cap merge!
        if (!r_eq(extA.z0, extB.z0) || !r_eq(extA.z1, extB.z1)) {
            r.diag.setError(CagStatus::ERR_BOOLEAN_FAIL, "R08A2_Z_MISMATCH",
                            "Opposite-normal side-by-side cancellation expects matching z bounds");
            if (rep) *rep = r;
            return false;
        }
        // Build real full planar cap UV loops for extA and extB sharing the opposite cubic seam
        // between v_cs = 0 (cA_start = cB_end) and v_ce = 1 (cA_end = cB_start), and certify BOTH
        // coplanar bottom caps (z = z0, normal -Z) and top caps (z = z1, normal +Z) LIVE via
        // verified x86-64 leanqbe_brep_coplanar_faces_mergeable!
        std::vector<u32> top_loop_a, top_loop_b;
        u32 next_vid = 2u;
        top_loop_a.push_back(0u); // edge 0: 0 -> 1 (cubic seam C_A)
        top_loop_a.push_back(1u);
        for (size_t k = 0; k < extA.poly_chain.size(); k++) top_loop_a.push_back(next_vid++);
        top_loop_b.push_back(1u); // edge 0: 1 -> 0 (opposite cubic seam C_B)
        top_loop_b.push_back(0u);
        for (size_t k = 0; k < extB.poly_chain.size(); k++) top_loop_b.push_back(next_vid++);

        // Bottom cap (-Z) reverses each loop so seam edge runs 1->0 in A and 0->1 in B
        std::vector<u32> bot_loop_a(top_loop_a.rbegin(), top_loop_a.rend());
        std::vector<u32> bot_loop_b(top_loop_b.rbegin(), top_loop_b.rend());
        // In reversed top_loop_a = [..., 1, 0], edge from 1->0 is at index (na - 2)
        u32 bot_seam_a = (u32)(bot_loop_a.size() - 2u);
        u32 bot_seam_b = (u32)(bot_loop_b.size() - 2u);

        ExactPlaneEq botA = { Rat(0), Rat(0), Rat(-1), r_neg(extA.z0) };
        ExactPlaneEq botB = { Rat(0), Rat(0), Rat(-1), r_neg(extB.z0) };
        ExactPlaneEq topA = { Rat(0), Rat(0), Rat(1),  extA.z1 };
        ExactPlaneEq topB = { Rat(0), Rat(0), Rat(1),  extB.z1 };
        bool bot_ok = verify_planar_coplanar_merge_x64(ctx, botA, botB, bot_loop_a, bot_loop_b,
                                                       bot_seam_a, bot_seam_b, /*seam_is_line=*/false);
        bool top_ok = verify_planar_coplanar_merge_x64(ctx, topA, topB, top_loop_a, top_loop_b,
                                                       0u, 0u, /*seam_is_line=*/false);
        r.x64_coplanar_mergeable_ok = bot_ok && top_ok;
        if (!r.x64_coplanar_mergeable_ok) {
            r.diag.setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "R08A2_CAP_MERGE_FAIL",
                            "x64 coplanar_faces_mergeable rejected coplanar cap merge");
            if (rep) *rep = r;
            return false;
        }

        // Assemble merged outer CCW polygon after cancelling BOTH internal cubic walls:
        // Chain A goes from cA_end -> extA.poly_chain -> cA_start (= cB_end)
        // Chain B goes from cB_end -> extB.poly_chain -> cB_start (= cA_end)
        const RatPt2 &cA_end = extA.curve_reversed_in_loop ? extA.curve.p[0] : extA.curve.p[3];
        const RatPt2 &cB_end = extB.curve_reversed_in_loop ? extB.curve.p[0] : extB.curve.p[3];
        std::vector<RatPt2> merged_poly;
        merged_poly.push_back(cA_end);
        for (const auto &pt : extA.poly_chain) merged_poly.push_back(pt);
        merged_poly.push_back(cB_end);
        for (const auto &pt : extB.poly_chain) merged_poly.push_back(pt);

        // Merge collinear coplanar side walls ONLY when BOTH live x64 uv_can_merge_collinear AND
        // live x64 coplanar_faces_mergeable (on the two real 4-edge planar walls sharing vertical
        // seam (pb, z0)->(pb, z1)) return true!
        bool changed = true;
        while (changed && merged_poly.size() >= 3u) {
            changed = false;
            size_t m = merged_poly.size();
            for (size_t i = 0; i < m; i++) {
                const RatPt2 &pa = merged_poly[(i + m - 1u) % m];
                const RatPt2 &pb = merged_poly[i];
                const RatPt2 &pc = merged_poly[(i + 1u) % m];
                if (can_merge_collinear_pts(ctx, pa, pb, pc)) {
                    Rat dx1 = r_sub(pb.x, pa.x), dy1 = r_sub(pb.y, pa.y);
                    Rat dx2 = r_sub(pc.x, pb.x), dy2 = r_sub(pc.y, pb.y);
                    ExactPlaneEq w1 = { dy1, r_neg(dx1), Rat(0),
                                        r_add(r_mul(dy1, pa.x), r_mul(r_neg(dx1), pa.y)) };
                    ExactPlaneEq w2 = { dy2, r_neg(dx2), Rat(0),
                                        r_add(r_mul(dy2, pb.x), r_mul(r_neg(dx2), pb.y)) };
                    // Wall 1: v0(pa,z0)->v1(pb,z0)->v2(pb,z1)->v3(pa,z1) (seam = edge 1: v1->v2)
                    // Wall 2: v1(pb,z0)->v4(pc,z0)->v5(pc,z1)->v2(pb,z1) (seam = edge 3: v2->v1)
                    std::vector<u32> wl1 = { 0u, 1u, 2u, 3u };
                    std::vector<u32> wl2 = { 1u, 4u, 5u, 2u };
                    if (verify_planar_coplanar_merge_x64(ctx, w1, w2, wl1, wl2, 1u, 3u, true)) {
                        merged_poly.erase(merged_poly.begin() + (ptrdiff_t)i);
                        changed = true;
                        break;
                    }
                }
            }
        }

        size_t nv2 = merged_poly.size();
        std::vector<u32> vb(nv2), vt(nv2), cv_vert(nv2), cb(nv2), ct(nv2);
        for (size_t i = 0; i < nv2; i++) {
            vb[i] = out->addOrFindVert(Vec3Nf(d, merged_poly[i].x, merged_poly[i].y, extA.z0));
            vt[i] = out->addOrFindVert(Vec3Nf(d, merged_poly[i].x, merged_poly[i].y, extA.z1));
            cv_vert[i] = out->addLineCurve(vb[i], vt[i]);
        }
        for (size_t i = 0; i < nv2; i++) {
            size_t ni = (i + 1u) % nv2;
            cb[i] = out->addLineCurve(vb[i], vb[ni]);
            ct[i] = out->addLineCurve(vt[i], vt[ni]);
        }
        for (size_t i = 0; i < nv2; i++) {
            size_t ni = (i + 1u) % nv2;
            Rat dx = r_sub(merged_poly[ni].x, merged_poly[i].x);
            Rat dy = r_sub(merged_poly[ni].y, merged_poly[i].y);
            RatFaceLoop lp;
            lp.curve_ids = { cb[i], cv_vert[ni], ct[i], cv_vert[i] };
            lp.reversed  = { false, false, true, true };
            add_planar_face_to_brep(*out, 0, out->gverts[vb[i]].pt,
                                    Vec3Nf(d, dx, dy, Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(0), Rat(1)),
                                    Vec3Nf(d, dy, r_neg(dx), Rat(0)), lp);
        }
        {
            RatFaceLoop lp;
            for (size_t k = 0; k < nv2; k++) {
                lp.curve_ids.push_back(cb[nv2 - 1u - k]);
                lp.reversed.push_back(true);
            }
            add_planar_face_to_brep(*out, 0, Vec3Nf(d, Rat(0), Rat(0), extA.z0),
                                    Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(-1), Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(0), Rat(-1)), lp);
        }
        {
            RatFaceLoop lp;
            for (size_t i = 0; i < nv2; i++) {
                lp.curve_ids.push_back(ct[i]);
                lp.reversed.push_back(false);
            }
            add_planar_face_to_brep(*out, 0, Vec3Nf(d, Rat(0), Rat(0), extA.z1),
                                    Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(1), Rat(0)),
                                    Vec3Nf(d, Rat(0), Rat(0), Rat(1)), lp);
        }

        r.n_cubic_faces_out = 0u; // BOTH internal cubic walls completely cancelled!
        r.n_total_faces_out = (u32)out->faces.size();
        double h = r_sub(extA.z1, extA.z0).toDouble();
        r.expected_volume = (cubic_extrude_profile_area(extA) + cubic_extrude_profile_area(extB)) * h;
    }

    u64 calls_after = ctx ? brep_x64_stats_total(&ctx->x64_stats) : 0ULL;
    r.x64_calls_delta = calls_after - calls_before;
    r.ok = true;
    r.diag.setOk();
    if (rep) *rep = r;
    return true;
}

// ============================================================================
// R08b: Hourglass Lathe with r = 0 Pinch Point (Cone BrepShell & Cubic RatBrep)
// ============================================================================

bool BuildHourglassConeShell(BrepCtx *ctx,
                             const Rat &r_bot, const Rat &z_bot,
                             const Rat &z_pinch,
                             const Rat &r_top, const Rat &z_top,
                             BrepShell *out_shell,
                             HourglassConeReport *rep) {
    if (!out_shell) return false;
    std::memset(out_shell, 0, sizeof(*out_shell));
    HourglassConeReport r;
    if (r_bot.sign() <= 0 || r_top.sign() <= 0 ||
        r_cmp(z_bot, z_pinch) >= 0 || r_cmp(z_pinch, z_top) >= 0) {
        r.diag.setError(CagStatus::ERR_DEGENERATE_PINCH, "R08B_CONE_ARGS",
                        "Expected z_bot < z_pinch < z_top and positive radii");
        if (rep) *rep = r;
        return false;
    }
    r.pinch_detected = true;

    Nf zero(1u, 0, 1);
    Nf nrb(1u, r_bot), nzb(1u, z_bot), nzp(1u, z_pinch), nrt(1u, r_top), nzt(1u, z_top);
    BrepShell lower{}, upper{};
    u64 rc1 = brep_make_cone_z_nf(&lower, BREP_NF_Q, zero.e, zero.e, nzb.e, nzp.e, nrb.e);
    u64 rc2 = brep_make_cone_z_nf(&upper, BREP_NF_Q, zero.e, zero.e, nzt.e, nzp.e, nrt.e);
    if (rc1 != BREP_OK || rc2 != BREP_OK) {
        brep_shell_free(&lower);
        brep_shell_free(&upper);
        r.diag.setError(CagStatus::ERR_DEGENERATE_PINCH, "R08B_CONE_BUILD_FAIL",
                        "Failed to build lower/upper cone sheets");
        if (rep) *rep = r;
        return false;
    }

    u64 arc = brep_shell_assemble(out_shell, &lower, &upper);
    brep_shell_free(&lower);
    brep_shell_free(&upper);
    if (arc != BREP_OK) {
        brep_shell_free(out_shell);
        std::memset(out_shell, 0, sizeof(*out_shell));
        r.diag.setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "R08B_ASSEMBLE_FAIL",
                        "brep_shell_assemble failed for conical hourglass");
        if (rep) *rep = r;
        return false;
    }

    r.n_sheets = out_shell->n_sheets;
    bool sheets_ok = (out_shell->n_sheets == 2u);
    for (u32 s = 0; s < out_shell->n_sheets; s++) {
        if (out_shell->sheets[s].euler_chi != 2) sheets_ok = false;
    }
    // Verify BOTH sheets via LIVE leanqbe_brep_check_sheet_topo!
#ifdef BREP_LINK_VERIFIED_X64
    for (u32 s = 0; s < out_shell->n_sheets && sheets_ok; s++) {
        std::vector<BrepX64HalfEdge> hes;
        std::map<u32, u32> tv_map, te_map, fa_map, he_map;
        for (u32 h = 0; h < out_shell->n_hes; h++) {
            const BrepHalfEdge &bh = out_shell->hes[h];
            if (bh.face_id >= out_shell->n_faces || out_shell->faces[bh.face_id].sheet_id != s) continue;
            he_map[h] = (u32)hes.size();
            if (fa_map.find(bh.face_id) == fa_map.end()) fa_map[bh.face_id] = (u32)fa_map.size();
            if (tv_map.find(bh.src_topo_vert) == tv_map.end()) tv_map[bh.src_topo_vert] = (u32)tv_map.size();
            if (tv_map.find(bh.dst_topo_vert) == tv_map.end()) tv_map[bh.dst_topo_vert] = (u32)tv_map.size();
            if (!bh.is_pole && bh.topo_edge_id != UINT32_MAX && te_map.find(bh.topo_edge_id) == te_map.end()) {
                te_map[bh.topo_edge_id] = (u32)te_map.size();
            }
            hes.push_back(BrepX64HalfEdge{});
        }
        auto lookup_or_fail = [&](const std::map<u32, u32> &mp, u32 key, u32 *val_out) -> bool {
            auto it = mp.find(key);
            if (it == mp.end()) return false;
            *val_out = it->second;
            return true;
        };
        for (const auto &kv : he_map) {
            const BrepHalfEdge &bh = out_shell->hes[kv.first];
            BrepX64HalfEdge &xh = hes[kv.second];
            u32 stv = 0u, dtv = 0u, fidx = 0u, nx = 0u, pr = 0u;
            if (!lookup_or_fail(tv_map, bh.src_topo_vert, &stv) ||
                !lookup_or_fail(tv_map, bh.dst_topo_vert, &dtv) ||
                !lookup_or_fail(fa_map, bh.face_id, &fidx) ||
                !lookup_or_fail(he_map, bh.next_he, &nx) ||
                !lookup_or_fail(he_map, bh.prev_he, &pr)) {
                sheets_ok = false;
                break;
            }
            xh.src_tv = stv;
            xh.dst_tv = dtv;
            xh.src_gv = bh.src_geom_vert;
            xh.dst_gv = bh.dst_geom_vert;
            xh.topo_edge = UINT32_MAX;
            if (!bh.is_pole && bh.topo_edge_id != UINT32_MAX) {
                if (!lookup_or_fail(te_map, bh.topo_edge_id, &xh.topo_edge)) {
                    sheets_ok = false;
                    break;
                }
            }
            xh.geom_curve = bh.geom_curve_id;
            xh.face_idx = fidx;
            xh.twin = UINT32_MAX;
            if (!bh.is_pole && bh.twin_he != UINT32_MAX) {
                if (!lookup_or_fail(he_map, bh.twin_he, &xh.twin)) {
                    sheets_ok = false;
                    break;
                }
            }
            xh.next = nx;
            xh.prev = pr;
            xh.is_pole = bh.is_pole ? 1u : 0u;
        }
        if (!sheets_ok) break;
        u64 sc = leanqbe_brep_check_sheet_topo(hes.data(), (u64)hes.size(),
                                               (u64)tv_map.size(), (u64)te_map.size(),
                                               (u64)fa_map.size(), (u64)out_shell->sheets[s].n_hole_rings);
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_CHECK_SHEET_TOPO, BREP_X64_MOD_CERT_COND1);
        if (sc != BREP_OK) sheets_ok = false;
    }
#endif
    r.x64_sheets_ok = sheets_ok;

    BrepMeshOut m{};
    brep_mesh_init(&m);
    if (brep_export_mesh(ctx, &m, out_shell, 32u, 0ULL) == BREP_OK) {
        r.mesh_volume = brep_mesh_signed_volume(&m);
        r.x64_watertight_ok = (brep_x64_verify_mesh_out_watertight(ctx, &m) == BREP_OK);
    }
    brep_mesh_free(&m);

    double rb = r_bot.toDouble(), rt = r_top.toDouble();
    double h1 = r_sub(z_pinch, z_bot).toDouble(), h2 = r_sub(z_top, z_pinch).toDouble();
    r.analytical_volume = (kPi / 3.0) * (rb * rb * h1 + rt * rt * h2);
    r.exact_shell_volume = brep_shell_exact_volume(out_shell);
    r.ok = r.pinch_detected && r.x64_sheets_ok && r.x64_watertight_ok && (r.n_sheets == 2u);
    if (r.ok) {
        r.diag.setOk();
    } else {
        brep_shell_free(out_shell);
        std::memset(out_shell, 0, sizeof(*out_shell));
        r.diag.setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "R08B_CONE_CERT_FAIL",
                        "Hourglass cone failed 2-sheet topology or watertight check");
    }
    if (rep) *rep = r;
    return r.ok;
}

bool BuildHourglassCubicRatBrep(const CubicMeridianProfile &lower_prof,
                                const CubicMeridianProfile &upper_prof,
                                RatBrep *out,
                                bool *pinch_detected_out,
                                double *analytical_vol_out,
                                CagDiagnostic *diag,
                                u32 nu, u32 nv) {
    if (!out || nu < 1u || nv < 1u) return false;
    // Detect exact interior r = 0 pinch point where lower_prof ends and upper_prof begins
    bool pinch = lower_prof.r[3].isZero() && upper_prof.r[0].isZero() &&
                 r_eq(lower_prof.z[3], upper_prof.z[0]) &&
                 lower_prof.r[0].sign() > 0 && upper_prof.r[3].sign() > 0;
    if (pinch_detected_out) *pinch_detected_out = pinch;
    if (!pinch) {
        if (diag) diag->setError(CagStatus::ERR_DEGENERATE_PINCH, "R08B_NO_PINCH",
                                 "Expected exact interior r = 0 pinch between lower and upper cubic profiles");
        return false;
    }

    out->reset(BREP_NF_Q);
    const BrepNumField *nf = &out->nf;
    const u32 d = nf->deg;
    const int dirs[4][2] = { {1, 0}, {0, 1}, {-1, 0}, {0, -1} };

    // Shared exact geometric pinch vertex GeomVert(0, 0, z_pinch)
    u32 v_pinch = out->addOrFindVert(Vec3Nf(d, Rat(0), Rat(0), lower_prof.z[3]));

    // Helper to triangulate a degree-(2,3) lathe patch with a collapsed pole at v=1 (pole_top)
    // or v=0 (pole_bot), sharing bit-exact boundary vertices from its 3 non-pole bounding curves.
    auto triangulate_pole_patch = [&](u32 face_idx, u32 cid_arc, bool arc_rev,
                                      u32 cid_mer_right, u32 cid_mer_left,
                                      u32 v_pole_id, bool pole_at_top) {
        RatFace &f = out->faces[face_idx];
        const RatPatch &p = out->patches[f.patch_id];
        f.tris.clear();
        auto sample_pts = [&](u32 cid, bool rev, u32 nsegs) {
            std::vector<std::array<double, 3>> pts(nsegs + 1u, { 0.0, 0.0, 0.0 });
            if (cid >= out->gcurves.size()) return pts;
            const RatGeomCurve &gc = out->gcurves[cid];
            if (gc.pts_xyz.size() < (size_t)(nsegs + 1u) * 3u) return pts;
            for (u32 k = 0; k <= nsegs; k++) {
                u32 idx = rev ? (nsegs - k) : k;
                pts[k] = { gc.pts_xyz[3u * idx], gc.pts_xyz[3u * idx + 1u], gc.pts_xyz[3u * idx + 2u] };
            }
            return pts;
        };
        std::array<double, 3> pole_pt = {
            out->gverts[v_pole_id].x, out->gverts[v_pole_id].y, out->gverts[v_pole_id].z
        };
        auto e_arc = sample_pts(cid_arc, arc_rev, nu);
        auto e_r   = sample_pts(cid_mer_right, false, nv);
        auto e_l   = sample_pts(cid_mer_left, false, nv);

        std::vector<std::array<double, 3>> grid((size_t)(nu + 1u) * (size_t)(nv + 1u));
        auto at = [&](u32 i, u32 j) -> std::array<double, 3> & { return grid[(size_t)j * (nu + 1u) + i]; };
        for (u32 j = 0; j <= nv; j++) {
            for (u32 i = 0; i <= nu; i++) {
                if (pole_at_top && j == nv)       at(i, j) = pole_pt;
                else if (!pole_at_top && j == 0u) at(i, j) = pole_pt;
                else if (pole_at_top && j == 0u)  at(i, j) = e_arc[i];
                else if (!pole_at_top && j == nv) at(i, j) = e_arc[i];
                else if (i == 0u)                 at(i, j) = e_l[j];
                else if (i == nu)                 at(i, j) = e_r[j];
                else {
                    double pos[3];
                    p.evalBezierDouble(nf, (double)i / (double)nu, (double)j / (double)nv, pos, nullptr);
                    at(i, j) = { pos[0], pos[1], pos[2] };
                }
            }
        }
        f.uv_want_sign = 1LL;
        auto push_tri = [&](const std::array<double, 3> &p0, double u0, double v0,
                            const std::array<double, 3> &p1, double u1, double v1,
                            const std::array<double, 3> &p2, double u2, double v2) {
            if (p0 == p1 || p1 == p2 || p2 == p0) return;
            RatTri t;
            for (int c = 0; c < 3; c++) { t.a[c] = p0[c]; t.b[c] = p1[c]; t.c[c] = p2[c]; }
            t.ua = u0; t.va = v0; t.ub = u1; t.vb = v1; t.uc = u2; t.vc = v2;
            t.has_uv = true;
            double ux = t.b[0] - t.a[0], uy = t.b[1] - t.a[1], uz = t.b[2] - t.a[2];
            double vx = t.c[0] - t.a[0], vy = t.c[1] - t.a[1], vz = t.c[2] - t.a[2];
            double nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
            double len = std::sqrt(nx * nx + ny * ny + nz * nz);
            if (len < 1e-30) return;
            t.n[0] = nx / len; t.n[1] = ny / len; t.n[2] = nz / len;
            f.tris.push_back(t);
        };
        for (u32 j = 0; j < nv; j++) {
            double v0 = (double)j / (double)nv;
            double v1 = (double)(j + 1u) / (double)nv;
            for (u32 i = 0; i < nu; i++) {
                double u0 = (double)i / (double)nu;
                double u1 = (double)(i + 1u) / (double)nu;
                const auto &p00 = at(i, j), &p10 = at(i + 1u, j);
                const auto &p11 = at(i + 1u, j + 1u), &p01 = at(i, j + 1u);
                if (!pole_at_top && j == 0u)          push_tri(p00, u0, v0, p11, u1, v1, p01, u0, v1);
                else if (pole_at_top && j + 1u == nv) push_tri(p00, u0, v0, p10, u1, v0, p11, u1, v1);
                else {
                    push_tri(p00, u0, v0, p10, u1, v0, p11, u1, v1);
                    push_tri(p00, u0, v0, p11, u1, v1, p01, u0, v1);
                }
            }
        }
    };

    // Sheet 0: Lower curved cubic-Bezier cone-like vase (base at lower_prof.z[0], pole at v_pinch)
    {
        u32 vb[4], c_bot[4], c_mer[4];
        for (int q = 0; q < 4; q++) {
            vb[q] = out->addOrFindVert(Vec3Nf(d, r_mul(lower_prof.r[0], Rat(dirs[q][0])),
                                              r_mul(lower_prof.r[0], Rat(dirs[q][1])), lower_prof.z[0]));
        }
        for (int q = 0; q < 4; q++) {
            int qn = (q + 1) & 3;
            c_bot[q] = out->addRatCurve(vb[q], vb[qn],
                make_quad_arc_curve(nf, Rat(0), Rat(0), lower_prof.r[0], lower_prof.z[0],
                                    dirs[q][0], dirs[q][1], dirs[qn][0], dirs[qn][1]), nu);
            c_mer[q] = out->addRatCurve(vb[q], v_pinch,
                make_meridian_curve(nf, lower_prof, dirs[q][0], dirs[q][1]), nv);
        }
        (void)out->addPoleCurve(v_pinch); // record collapsed pinch pole curve in gcurves
        for (int q = 0; q < 4; q++) {
            int qn = (q + 1) & 3;
            u32 pid = (u32)out->patches.size();
            out->patches.push_back(make_lathe_quad_patch(nf, lower_prof,
                                                         dirs[q][0], dirs[q][1], dirs[qn][0], dirs[qn][1]));
            RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 0;
            RatFaceLoop lp;
            lp.curve_ids = { c_bot[q], c_mer[qn], c_mer[q] };
            lp.reversed  = { false, false, true };
            f.loops.push_back(std::move(lp));
            u32 fid = (u32)out->faces.size();
            out->faces.push_back(std::move(f));
            triangulate_pole_patch(fid, c_bot[q], false, c_mer[qn], c_mer[q], v_pinch, true);
        }
        RatFaceLoop bot_lp;
        bot_lp.curve_ids = { c_bot[3], c_bot[2], c_bot[1], c_bot[0] };
        bot_lp.reversed  = { true, true, true, true };
        add_planar_face_to_brep(*out, 0, Vec3Nf(d, Rat(0), Rat(0), lower_prof.z[0]),
                                Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(-1), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(-1)), bot_lp);
    }

    // Sheet 1: Upper curved cubic-Bezier cone-like vase (pole at v_pinch, top cap at upper_prof.z[3])
    {
        u32 vt[4], c_top[4], c_mer[4];
        for (int q = 0; q < 4; q++) {
            vt[q] = out->addOrFindVert(Vec3Nf(d, r_mul(upper_prof.r[3], Rat(dirs[q][0])),
                                              r_mul(upper_prof.r[3], Rat(dirs[q][1])), upper_prof.z[3]));
        }
        for (int q = 0; q < 4; q++) {
            int qn = (q + 1) & 3;
            c_top[q] = out->addRatCurve(vt[q], vt[qn],
                make_quad_arc_curve(nf, Rat(0), Rat(0), upper_prof.r[3], upper_prof.z[3],
                                    dirs[q][0], dirs[q][1], dirs[qn][0], dirs[qn][1]), nu);
            c_mer[q] = out->addRatCurve(v_pinch, vt[q],
                make_meridian_curve(nf, upper_prof, dirs[q][0], dirs[q][1]), nv);
        }
        (void)out->addPoleCurve(v_pinch); // record collapsed pinch pole curve in gcurves
        for (int q = 0; q < 4; q++) {
            int qn = (q + 1) & 3;
            u32 pid = (u32)out->patches.size();
            out->patches.push_back(make_lathe_quad_patch(nf, upper_prof,
                                                         dirs[q][0], dirs[q][1], dirs[qn][0], dirs[qn][1]));
            RatFace f; f.patch_id = pid; f.orient = 1; f.sheet_id = 1;
            RatFaceLoop lp;
            lp.curve_ids = { c_mer[qn], c_top[q], c_mer[q] };
            lp.reversed  = { false, true, true };
            f.loops.push_back(std::move(lp));
            u32 fid = (u32)out->faces.size();
            out->faces.push_back(std::move(f));
            triangulate_pole_patch(fid, c_top[q], false, c_mer[qn], c_mer[q], v_pinch, false);
        }
        RatFaceLoop top_lp;
        top_lp.curve_ids = { c_top[0], c_top[1], c_top[2], c_top[3] };
        top_lp.reversed  = { false, false, false, false };
        add_planar_face_to_brep(*out, 1, Vec3Nf(d, Rat(0), Rat(0), upper_prof.z[3]),
                                Vec3Nf(d, Rat(1), Rat(0), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(1), Rat(0)),
                                Vec3Nf(d, Rat(0), Rat(0), Rat(1)), top_lp);
    }

    if (analytical_vol_out) {
        *analytical_vol_out = lower_prof.exactFullLatheVolume() + upper_prof.exactFullLatheVolume();
    }
    if (diag) diag->setOk();
    return true;
}

bool ExportBrepShellToStepAP214(const BrepShell *sh, const char *path) {
    if (!sh || !path || sh->n_faces == 0u) return false;
    FILE *fp = std::fopen(path, "w");
    if (!fp) return false;

    std::fprintf(fp, "ISO-10303-21;\nHEADER;\n");
    std::fprintf(fp, "FILE_DESCRIPTION(('LeanQbe Verified Exact B-Rep STEP AP214'),'2;1');\n");
    std::fprintf(fp, "FILE_NAME('%s','2026-12-14T00:00:00',('leanqbe'),(''),'','','');\n", path);
    std::fprintf(fp, "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }'));\n");
    std::fprintf(fp, "ENDSEC;\nDATA;\n");

    std::fprintf(fp, "#1=APPLICATION_CONTEXT('automotive design');\n");
    std::fprintf(fp, "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,#1);\n");
    std::fprintf(fp, "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n");
    std::fprintf(fp, "#4=PRODUCT('VerifiedBrepShell','VerifiedBrepShell','',(#3));\n");
    std::fprintf(fp, "#5=PRODUCT_DEFINITION_FORMATION('','',#4);\n");
    std::fprintf(fp, "#6=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n");
    std::fprintf(fp, "#7=PRODUCT_DEFINITION('design','',#5,#6);\n");
    std::fprintf(fp, "#8=PRODUCT_DEFINITION_SHAPE('','',#7);\n");
    std::fprintf(fp, "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n");
    std::fprintf(fp, "#10=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n");
    std::fprintf(fp, "#11=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n");
    std::fprintf(fp, "#12=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#9,'distance_accuracy_value','confusion accuracy');\n");
    std::fprintf(fp, "#13=(GEOMETRIC_REPRESENTATION_CONTEXT(3)GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#12))GLOBAL_UNIT_ASSIGNED_CONTEXT((#9,#10,#11))REPRESENTATION_CONTEXT('Context #1','3D Context'));\n");
    std::fprintf(fp, "#14=CARTESIAN_POINT('',(0.,0.,0.));\n");
    std::fprintf(fp, "#15=DIRECTION('',(0.,0.,1.));\n");
    std::fprintf(fp, "#16=DIRECTION('',(1.,0.,0.));\n");
    std::fprintf(fp, "#17=AXIS2_PLACEMENT_3D('',#14,#15,#16);\n");

    u32 next_id = 20u;
    std::vector<u32> gv_cp(sh->n_gverts, 0u), gv_vp(sh->n_gverts, 0u);
    for (u32 i = 0; i < sh->n_gverts; i++) {
        gv_cp[i] = next_id++;
        gv_vp[i] = next_id++;
        std::fprintf(fp, "#%u=CARTESIAN_POINT('gv_%u',(%.17g,%.17g,%.17g));\n",
                     gv_cp[i], i, sh->gverts[i].dx, sh->gverts[i].dy, sh->gverts[i].dz);
        std::fprintf(fp, "#%u=VERTEX_POINT('vp_%u',#%u);\n", gv_vp[i], i, gv_cp[i]);
    }

    // Fit exact 3D CIRCLE through (p0, pm, p1) if all sampled polyline points lie on that circle within 1e-7
    auto try_fit_circle = [&](const BrepGeomCurve &gc, double c_out[3], double ax_out[3],
                              double rdir_out[3], double *rad_out) -> bool {
        if (gc.n_pts < 3u || !gc.pts_xyz) return false;
        const double *p0 = &gc.pts_xyz[0];
        const double *pm = &gc.pts_xyz[3u * (gc.n_pts / 2u)];
        const double *p1 = &gc.pts_xyz[3u * (gc.n_pts - 1u)];
        double a[3] = { pm[0] - p0[0], pm[1] - p0[1], pm[2] - p0[2] };
        double b[3] = { p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2] };
        double n[3] = { a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0] };
        double n2 = n[0]*n[0] + n[1]*n[1] + n[2]*n[2];
        if (n2 < 1e-20) return false;
        double a2 = a[0]*a[0] + a[1]*a[1] + a[2]*a[2];
        double b2 = b[0]*b[0] + b[1]*b[1] + b[2]*b[2];
        double bn[3] = { b[1]*n[2] - b[2]*n[1], b[2]*n[0] - b[0]*n[2], b[0]*n[1] - b[1]*n[0] };
        double na[3] = { n[1]*a[2] - n[2]*a[1], n[2]*a[0] - n[0]*a[2], n[0]*a[1] - n[1]*a[0] };
        double inv = 0.5 / n2;
        for (int k = 0; k < 3; k++) c_out[k] = p0[k] + (a2 * bn[k] + b2 * na[k]) * inv;
        double r = std::sqrt((p0[0]-c_out[0])*(p0[0]-c_out[0]) +
                             (p0[1]-c_out[1])*(p0[1]-c_out[1]) +
                             (p0[2]-c_out[2])*(p0[2]-c_out[2]));
        if (r < 1e-12) return false;
        double nlen = std::sqrt(n2);
        for (int k = 0; k < 3; k++) ax_out[k] = n[k] / nlen;
        for (u32 k = 0; k < gc.n_pts; k++) {
            double dx = gc.pts_xyz[3u*k] - c_out[0];
            double dy = gc.pts_xyz[3u*k+1u] - c_out[1];
            double dz = gc.pts_xyz[3u*k+2u] - c_out[2];
            double pl = std::fabs(dx*ax_out[0] + dy*ax_out[1] + dz*ax_out[2]);
            double rk = std::sqrt(dx*dx + dy*dy + dz*dz);
            if (pl > 1e-6 || std::fabs(rk - r) > 1e-6) return false;
        }
        // Ensure ax_out makes p0 -> pm -> p1 go CCW around ax_out
        double v0[3] = { p0[0]-c_out[0], p0[1]-c_out[1], p0[2]-c_out[2] };
        double vm[3] = { pm[0]-c_out[0], pm[1]-c_out[1], pm[2]-c_out[2] };
        double cr[3] = { v0[1]*vm[2]-v0[2]*vm[1], v0[2]*vm[0]-v0[0]*vm[2], v0[0]*vm[1]-v0[1]*vm[0] };
        if (cr[0]*ax_out[0] + cr[1]*ax_out[1] + cr[2]*ax_out[2] < 0.0) {
            for (int k = 0; k < 3; k++) ax_out[k] = -ax_out[k];
        }
        for (int k = 0; k < 3; k++) rdir_out[k] = v0[k] / r;
        *rad_out = r;
        return true;
    };

    std::vector<u32> gc_ec(sh->n_gcurves, 0u);
    for (u32 i = 0; i < sh->n_gcurves; i++) {
        const BrepGeomCurve &gc = sh->gcurves[i];
        if (gc.is_pole || gc.v_start >= sh->n_gverts || gc.v_end >= sh->n_gverts) continue;
        u32 crv_id = 0u;
        double cc[3], cax[3], crd[3], crad = 0.0;
        if (gc.n_pts <= 2u) {
            double dx = sh->gverts[gc.v_end].dx - sh->gverts[gc.v_start].dx;
            double dy = sh->gverts[gc.v_end].dy - sh->gverts[gc.v_start].dy;
            double dz = sh->gverts[gc.v_end].dz - sh->gverts[gc.v_start].dz;
            double len = std::sqrt(dx*dx + dy*dy + dz*dz);
            double inv = (len > 1e-30) ? (1.0 / len) : 1.0;
            u32 dir_id = next_id++, vec_id = next_id++;
            crv_id = next_id++;
            std::fprintf(fp, "#%u=DIRECTION('',(%.17g,%.17g,%.17g));\n", dir_id, dx*inv, dy*inv, dz*inv);
            std::fprintf(fp, "#%u=VECTOR('',#%u,%.17g);\n", vec_id, dir_id, len);
            std::fprintf(fp, "#%u=LINE('gc_%u',#%u,#%u);\n", crv_id, i, gv_cp[gc.v_start], vec_id);
        } else if (try_fit_circle(gc, cc, cax, crd, &crad)) {
            u32 cp = next_id++, da = next_id++, dr = next_id++, a2 = next_id++;
            crv_id = next_id++;
            std::fprintf(fp, "#%u=CARTESIAN_POINT('',(%.17g,%.17g,%.17g));\n", cp, cc[0], cc[1], cc[2]);
            std::fprintf(fp, "#%u=DIRECTION('',(%.17g,%.17g,%.17g));\n", da, cax[0], cax[1], cax[2]);
            std::fprintf(fp, "#%u=DIRECTION('',(%.17g,%.17g,%.17g));\n", dr, crd[0], crd[1], crd[2]);
            std::fprintf(fp, "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n", a2, cp, da, dr);
            std::fprintf(fp, "#%u=CIRCLE('gc_%u',#%u,%.17g);\n", crv_id, i, a2, crad);
        } else {
            u32 np = gc.n_pts;
            if (np < 2u || !gc.pts_xyz) continue;
            std::vector<u32> cp_ids(np);
            cp_ids[0] = gv_cp[gc.v_start];
            cp_ids[np - 1u] = gv_cp[gc.v_end];
            for (u32 k = 1u; k + 1u < np; k++) {
                cp_ids[k] = next_id++;
                std::fprintf(fp, "#%u=CARTESIAN_POINT('',(%.17g,%.17g,%.17g));\n",
                             cp_ids[k], gc.pts_xyz[3u*k], gc.pts_xyz[3u*k+1u], gc.pts_xyz[3u*k+2u]);
            }
            crv_id = next_id++;
            std::fprintf(fp, "#%u=B_SPLINE_CURVE_WITH_KNOTS('gc_%u',1,(", crv_id, i);
            for (u32 k = 0; k < np; k++) std::fprintf(fp, "#%u%s", cp_ids[k], (k + 1u < np) ? "," : "");
            std::fprintf(fp, "),.UNSPECIFIED.,.F.,.F.,(");
            for (u32 k = 0; k < np; k++) std::fprintf(fp, "%d%s", (k == 0u || k + 1u == np) ? 2 : 1, (k + 1u < np) ? "," : "");
            std::fprintf(fp, "),(");
            for (u32 k = 0; k < np; k++) std::fprintf(fp, "%.17g%s", (double)k / (double)(np - 1u), (k + 1u < np) ? "," : "");
            std::fprintf(fp, "),.UNSPECIFIED.);\n");
        }
        gc_ec[i] = next_id++;
        std::fprintf(fp, "#%u=EDGE_CURVE('ec_%u',#%u,#%u,#%u,.T.);\n",
                     gc_ec[i], i, gv_vp[gc.v_start], gv_vp[gc.v_end], crv_id);
    }

    std::vector<u32> face_af(sh->n_faces, 0u);
    std::vector<uint8_t> he_vis(sh->n_hes, 0u);
    for (u32 fi = 0; fi < sh->n_faces; fi++) {
        const BrepFace &f = sh->faces[fi];
        if (f.surf_id >= sh->n_surfs) continue;
        const BrepSurf &s = sh->surfs[f.surf_id];
        double o[3]  = { nfe_to_double(&sh->nf, &s.origin.x), nfe_to_double(&sh->nf, &s.origin.y), nfe_to_double(&sh->nf, &s.origin.z) };
        double e1[3] = { nfe_to_double(&sh->nf, &s.e1.x),     nfe_to_double(&sh->nf, &s.e1.y),     nfe_to_double(&sh->nf, &s.e1.z) };
        double ax[3] = { nfe_to_double(&sh->nf, &s.axis.x),   nfe_to_double(&sh->nf, &s.axis.y),   nfe_to_double(&sh->nf, &s.axis.z) };
        double al = std::sqrt(ax[0]*ax[0] + ax[1]*ax[1] + ax[2]*ax[2]);
        if (al > 1e-30) { ax[0]/=al; ax[1]/=al; ax[2]/=al; }
        double el = std::sqrt(e1[0]*e1[0] + e1[1]*e1[1] + e1[2]*e1[2]);
        if (el > 1e-30) { e1[0]/=el; e1[1]/=el; e1[2]/=el; }
        u32 sp_cp = next_id++, sp_ax = next_id++, sp_ref = next_id++, sp_ax2 = next_id++, surf_id = next_id++;
        std::fprintf(fp, "#%u=CARTESIAN_POINT('',(%.17g,%.17g,%.17g));\n", sp_cp, o[0], o[1], o[2]);
        std::fprintf(fp, "#%u=DIRECTION('',(%.17g,%.17g,%.17g));\n", sp_ax, ax[0], ax[1], ax[2]);
        std::fprintf(fp, "#%u=DIRECTION('',(%.17g,%.17g,%.17g));\n", sp_ref, e1[0], e1[1], e1[2]);
        std::fprintf(fp, "#%u=AXIS2_PLACEMENT_3D('',#%u,#%u,#%u);\n", sp_ax2, sp_cp, sp_ax, sp_ref);
        if (s.kind == BREP_SURF_PLANE) {
            std::fprintf(fp, "#%u=PLANE('f_%u',#%u);\n", surf_id, fi, sp_ax2);
        } else if (s.kind == BREP_SURF_CYLINDER) {
            std::fprintf(fp, "#%u=CYLINDRICAL_SURFACE('f_%u',#%u,%.17g);\n", surf_id, fi, sp_ax2, nfe_to_double(&sh->nf, &s.r_major));
        } else if (s.kind == BREP_SURF_CONE) {
            double ang = std::atan(nfe_to_double(&sh->nf, &s.r_major));
            std::fprintf(fp, "#%u=CONICAL_SURFACE('f_%u',#%u,0.,%.17g);\n", surf_id, fi, sp_ax2, ang);
        } else if (s.kind == BREP_SURF_SPHERE) {
            std::fprintf(fp, "#%u=SPHERICAL_SURFACE('f_%u',#%u,%.17g);\n", surf_id, fi, sp_ax2, nfe_to_double(&sh->nf, &s.r_major));
        } else {
            std::fprintf(fp, "#%u=SURFACE('f_%u');\n", surf_id, fi);
        }

        std::vector<u32> fb_ids;
        for (u32 h = 0; h < sh->n_hes; h++) {
            if (he_vis[h] || sh->hes[h].face_id != fi) continue;
            std::vector<u32> oe_ids;
            u32 cur = h, guard = 0u;
            bool is_hole = (sh->hes[h].loop_idx > 0u);
            while (cur < sh->n_hes && !he_vis[cur] && guard++ <= sh->n_hes) {
                he_vis[cur] = 1u;
                u32 gcid = sh->hes[cur].geom_curve_id;
                if (gcid < sh->n_gcurves && gc_ec[gcid] != 0u) {
                    const BrepGeomCurve &gc = sh->gcurves[gcid];
                    bool sense_t = (sh->hes[cur].src_geom_vert == gc.v_start &&
                                    sh->hes[cur].dst_geom_vert == gc.v_end);
                    u32 oe_id = next_id++;
                    std::fprintf(fp, "#%u=ORIENTED_EDGE('',*,*,#%u,%s);\n",
                                 oe_id, gc_ec[gcid], sense_t ? ".T." : ".F.");
                    oe_ids.push_back(oe_id);
                }
                cur = sh->hes[cur].next_he;
                if (cur == h) break;
            }
            if (!oe_ids.empty()) {
                u32 el_id = next_id++, fb_id = next_id++;
                std::fprintf(fp, "#%u=EDGE_LOOP('',(", el_id);
                for (size_t k = 0; k < oe_ids.size(); k++)
                    std::fprintf(fp, "#%u%s", oe_ids[k], (k + 1u < oe_ids.size()) ? "," : "");
                std::fprintf(fp, "));\n");
                std::fprintf(fp, "#%u=%s('',#%u,.T.);\n",
                             fb_id, is_hole ? "FACE_BOUND" : "FACE_OUTER_BOUND", el_id);
                fb_ids.push_back(fb_id);
            }
        }
        face_af[fi] = next_id++;
        std::fprintf(fp, "#%u=ADVANCED_FACE('af_%u',(", face_af[fi], fi);
        for (size_t k = 0; k < fb_ids.size(); k++)
            std::fprintf(fp, "#%u%s", fb_ids[k], (k + 1u < fb_ids.size()) ? "," : "");
        std::fprintf(fp, "),#%u,%s);\n", surf_id, (f.orient >= 0) ? ".T." : ".F.");
    }

    std::vector<u32> msb_ids;
    for (u32 s = 0; s < sh->n_sheets; s++) {
        u32 cs_id = next_id++, msb_id = next_id++;
        std::fprintf(fp, "#%u=CLOSED_SHELL('sheet_%u',(", cs_id, s);
        bool first = true;
        for (u32 fi = 0; fi < sh->n_faces; fi++) {
            if (sh->faces[fi].sheet_id != s) continue;
            std::fprintf(fp, "%s#%u", first ? "" : ",", face_af[fi]);
            first = false;
        }
        std::fprintf(fp, "));\n");
        std::fprintf(fp, "#%u=MANIFOLD_SOLID_BREP('solid_%u',#%u);\n", msb_id, s, cs_id);
        msb_ids.push_back(msb_id);
    }

    u32 rep_id = next_id++, sdr_id = next_id++;
    std::fprintf(fp, "#%u=ADVANCED_BREP_SHAPE_REPRESENTATION('VerifiedBrepShell',(#17", rep_id);
    for (u32 id : msb_ids) std::fprintf(fp, ",#%u", id);
    std::fprintf(fp, "),#13);\n");
    std::fprintf(fp, "#%u=SHAPE_DEFINITION_REPRESENTATION(#8,#%u);\n", sdr_id, rep_id);
    std::fprintf(fp, "ENDSEC;\nEND-ISO-10303-21;\n");
    std::fclose(fp);
    return true;
}
