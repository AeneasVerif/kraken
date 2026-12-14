// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// General Circular-Arc + Line + Hole Extrusion (CagMakeExtrudeFromLoopSetEx).

namespace SolveSpace {
namespace cag_detail {

struct RawCurve2d {
    bool     is_arc = false;
    double   x0 = 0, y0 = 0, x1 = 0, y1 = 0;
    double   cx = 0, cy = 0, R = 0;
    double   a0 = 0, da = 0; // da > 0 => CCW, da < 0 => CW
    uint32_t entity = 0;
    int32_t  auxA = 0;
    int32_t  src_loop = -1;
    int32_t  src_curve = -1;
};

struct RawLoop2d {
    double signed_area = 0.0;
    std::vector<RawCurve2d> curves;
};

inline double compute_raw_loop_signed_area(const std::vector<RawCurve2d> &curves) {
    double area = 0.0;
    for (const auto &c : curves) {
        // Shoelace contribution of chord (x0, y0) -> (x1, y1)
        area += 0.5 * (c.x0 * c.y1 - c.x1 * c.y0);
        if (c.is_arc) {
            // Circular segment area between chord and arc: 0.5 * R^2 * (da - sin(da))
            area += 0.5 * c.R * c.R * (c.da - std::sin(c.da));
        }
    }
    return area;
}

inline void reverse_raw_loop(std::vector<RawCurve2d> &curves) {
    std::reverse(curves.begin(), curves.end());
    for (auto &c : curves) {
        std::swap(c.x0, c.x1);
        std::swap(c.y0, c.y1);
        if (c.is_arc) {
            c.a0 = c.a0 + c.da;
            c.da = -c.da;
        }
    }
}

// Parse an SBezierLoopSet projected into plane (orig, U, V) into normalized 2D loops
// (loop 0 = outer CCW, loops 1.. = inner CW holes), splitting every circular arc at
// cardinal angles {0, pi/2, pi, 3*pi/2} and snapping cleanly into Exact2dLoop[]!
inline bool ingest_planar_loopset_2d(const SBezierLoopSet *sbls,
                                     Vector orig, Vector U, Vector V,
                                     const CagSnapConfig &cfg,
                                     BrepNfKind *nf_kind_out,
                                     std::vector<Exact2dLoop> *loops_out) {
    if (!sbls || sbls->l.n <= 0) return false;

    auto proj = [&](Vector p) -> std::pair<double, double> {
        Vector d = p.Minus(orig);
        return { d.Dot(U), d.Dot(V) };
    };

    std::vector<RawLoop2d> raw_loops;
    raw_loops.reserve((size_t)sbls->l.n);

    for (int li = 0; li < sbls->l.n; li++) {
        const SBezierLoop &sbl = sbls->l[li];
        if (sbl.l.n <= 0) continue;
        RawLoop2d rl;
        for (int ci = 0; ci < sbl.l.n; ci++) {
            const SBezier &sb = sbl.l[ci];
            auto p0 = proj(sb.Start());
            auto p1 = proj(sb.Finish());
            if (std::hypot(p1.first - p0.first, p1.second - p0.second) < 1e-11) {
                continue; // skip zero-length degenerate segment
            }
            if (sb.deg == 1) {
                RawCurve2d rc;
                rc.is_arc = false;
                rc.x0 = p0.first; rc.y0 = p0.second;
                rc.x1 = p1.first; rc.y1 = p1.second;
                rc.entity = sb.entity; rc.auxA = sb.auxA;
                rc.src_loop = li; rc.src_curve = ci;
                rl.curves.push_back(rc);
            } else if (sb.deg == 2) {
                double cx = 0, cy = 0, R = 0, a0 = 0, da = 0;
                if (recognize_2d_arc(sb, orig, U, V, cfg.planar_tol, &cx, &cy, &R, &a0, &da)) {
                    RawCurve2d rc;
                    rc.is_arc = true;
                    rc.x0 = p0.first; rc.y0 = p0.second;
                    rc.x1 = p1.first; rc.y1 = p1.second;
                    rc.cx = cx; rc.cy = cy; rc.R = R;
                    rc.a0 = a0; rc.da = da;
                    rc.entity = sb.entity; rc.auxA = sb.auxA;
                    rc.src_loop = li; rc.src_curve = ci;
                    rl.curves.push_back(rc);
                } else {
                    // Check if flat degree-2 segment (collinear control points)
                    auto pm = proj(sb.PointAt(0.5));
                    double dx = p1.first - p0.first, dy = p1.second - p0.second;
                    double len = std::hypot(dx, dy);
                    double dist = std::fabs((pm.first - p0.first) * dy - (pm.second - p0.second) * dx) /
                                  std::max(len, 1e-15);
                    if (dist <= cfg.planar_tol) {
                        RawCurve2d rc;
                        rc.is_arc = false;
                        rc.x0 = p0.first; rc.y0 = p0.second;
                        rc.x1 = p1.first; rc.y1 = p1.second;
                        rc.entity = sb.entity; rc.auxA = sb.auxA;
                        rc.src_loop = li; rc.src_curve = ci;
                        rl.curves.push_back(rc);
                    } else {
                        return false; // non-circular conic -> unsupported
                    }
                }
            } else {
                return false; // cubic spline -> unsupported
            }
        }
        if (rl.curves.empty()) continue;
        rl.signed_area = compute_raw_loop_signed_area(rl.curves);
        raw_loops.push_back(std::move(rl));
    }
    if (raw_loops.empty()) return false;

    // Put outer loop (largest |signed_area|) first; enforce outer CCW (>0), holes CW (<0).
    size_t outer_idx = 0;
    for (size_t i = 1; i < raw_loops.size(); i++) {
        if (std::fabs(raw_loops[i].signed_area) > std::fabs(raw_loops[outer_idx].signed_area)) {
            outer_idx = i;
        }
    }
    if (outer_idx != 0) std::swap(raw_loops[0], raw_loops[outer_idx]);
    if (raw_loops[0].signed_area < 0.0) {
        reverse_raw_loop(raw_loops[0].curves);
        raw_loops[0].signed_area = -raw_loops[0].signed_area;
    }
    for (size_t i = 1; i < raw_loops.size(); i++) {
        if (raw_loops[i].signed_area > 0.0) {
            reverse_raw_loop(raw_loops[i].curves);
            raw_loops[i].signed_area = -raw_loops[i].signed_area;
        }
    }

    // Split every circular arc at cardinal multiples of pi/2 strictly inside (a0, a0 + da)
    struct SplitSeg {
        bool is_arc = false;
        double x0 = 0, y0 = 0, x1 = 0, y1 = 0;
        double cx = 0, cy = 0, R = 0;
        int quad = 0;
        double phi0 = 0, phi1 = 0; // in [0, pi/2] inside quadrant `quad`
        bool ccw = true;
        uint32_t entity = 0;
        int32_t auxA = 0, src_loop = -1, src_curve = -1;
    };

    auto push_cardinal_split = [](const RawCurve2d &rc, std::vector<SplitSeg> &dst) {
        if (!rc.is_arc) {
            SplitSeg s;
            s.is_arc = false;
            s.x0 = rc.x0; s.y0 = rc.y0; s.x1 = rc.x1; s.y1 = rc.y1;
            s.entity = rc.entity; s.auxA = rc.auxA;
            s.src_loop = rc.src_loop; s.src_curve = rc.src_curve;
            dst.push_back(s);
            return;
        }
        bool ccw = (rc.da > 0.0);
        double a_start = rc.a0;
        double a_end   = rc.a0 + rc.da;
        const double hpi = 0.5 * PI;
        const double eps = 1e-7;
        std::vector<double> knots;
        knots.push_back(a_start);
        if (ccw) {
            int k0 = (int)std::floor((a_start + eps) / hpi) + 1;
            int k1 = (int)std::ceil((a_end - eps) / hpi) - 1;
            for (int k = k0; k <= k1; k++) knots.push_back(k * hpi);
        } else {
            int k0 = (int)std::ceil((a_start - eps) / hpi) - 1;
            int k1 = (int)std::floor((a_end + eps) / hpi) + 1;
            for (int k = k0; k >= k1; k--) knots.push_back(k * hpi);
        }
        knots.push_back(a_end);

        for (size_t k = 0; k + 1 < knots.size(); k++) {
            double ka = knots[k], kb = knots[k + 1];
            if (std::fabs(kb - ka) < 1e-8) continue;
            double km = 0.5 * (ka + kb);
            double km_wrap = std::fmod(km, 2.0 * PI);
            if (km_wrap < 0.0) km_wrap += 2.0 * PI;
            int q = ((int)std::floor(km_wrap / hpi)) & 3;
            double q_base = std::floor(km / hpi) * hpi;
            double p0 = ka - q_base;
            double p1 = kb - q_base;
            p0 = std::clamp(p0, 0.0, hpi);
            p1 = std::clamp(p1, 0.0, hpi);
            SplitSeg s;
            s.is_arc = true;
            s.cx = rc.cx; s.cy = rc.cy; s.R = rc.R;
            s.quad = q;
            s.phi0 = p0; s.phi1 = p1;
            s.ccw = ccw;
            s.x0 = rc.cx + rc.R * std::cos(ka);
            s.y0 = rc.cy + rc.R * std::sin(ka);
            s.x1 = rc.cx + rc.R * std::cos(kb);
            s.y1 = rc.cy + rc.R * std::sin(kb);
            s.entity = rc.entity; s.auxA = rc.auxA;
            s.src_loop = rc.src_loop; s.src_curve = rc.src_curve;
            dst.push_back(s);
        }
    };

    // First pass: split all arcs and determine unified BrepNfKind across all arc endpoints
    std::vector<std::vector<SplitSeg>> split_loops(raw_loops.size());
    BrepNfKind fk = BREP_NF_Q;
    for (size_t li = 0; li < raw_loops.size(); li++) {
        for (const auto &rc : raw_loops[li].curves) {
            push_cardinal_split(rc, split_loops[li]);
        }
        for (const auto &s : split_loops[li]) {
            if (s.is_arc) {
                Nf tmp;
                fk = nf_join_kind(fk, snap_quad_half_tan(s.phi0, &tmp, cfg));
                fk = nf_join_kind(fk, snap_quad_half_tan(s.phi1, &tmp, cfg));
            }
        }
    }

    BrepNumField nf;
    nf_init_field(&nf, fk);
    u32 d = nf.deg;

    loops_out->clear();
    loops_out->reserve(split_loops.size());

    for (size_t li = 0; li < split_loops.size(); li++) {
        const auto &sl = split_loops[li];
        size_t n = sl.size();
        if (n == 0) continue;

        Exact2dLoop el;
        el.is_hole = (li > 0);
        el.segs.resize(n);

        // Snap arcs first (defining exact circle parameters & exact endpoints on the circles)
        for (size_t i = 0; i < n; i++) {
            const auto &s = sl[i];
            auto &es = el.segs[i];
            es.is_arc = s.is_arc;
            es.quad = s.quad;
            es.ccw = s.ccw;
            es.entity = s.entity; es.auxA = s.auxA;
            es.src_loop = s.src_loop; es.src_curve = s.src_curve;
            if (s.is_arc) {
                es.cx = Nf(d, r_snap(s.cx, cfg));
                es.cy = Nf(d, r_snap(s.cy, cfg));
                es.R  = Nf(d, r_snap(s.R, cfg));
                Nf t0_raw, t1_raw;
                BrepNfKind k0 = snap_quad_half_tan(s.phi0, &t0_raw, cfg);
                BrepNfKind k1 = snap_quad_half_tan(s.phi1, &t1_raw, cfg);
                es.t0 = nf_embed(fk, t0_raw, k0);
                es.t1 = nf_embed(fk, t1_raw, k1);
                Nf c0(d), s0(d), c1(d), s1(d);
                quad_stereographic_cs(&nf, s.quad, es.t0, &c0, &s0);
                quad_stereographic_cs(&nf, s.quad, es.t1, &c1, &s1);
                es.x0 = nf_add(&nf, es.cx, nf_mul(&nf, es.R, c0));
                es.y0 = nf_add(&nf, es.cy, nf_mul(&nf, es.R, s0));
                es.x1 = nf_add(&nf, es.cx, nf_mul(&nf, es.R, c1));
                es.y1 = nf_add(&nf, es.cy, nf_mul(&nf, es.R, s1));
            } else {
                es.x0 = Nf(d, r_snap(s.x0, cfg));
                es.y0 = Nf(d, r_snap(s.y0, cfg));
                es.x1 = Nf(d, r_snap(s.x1, cfg));
                es.y1 = Nf(d, r_snap(s.y1, cfg));
            }
        }

        // Enforce 100% exact topological closure across every shared vertex (prev.end == cur.start):
        // Arc endpoints take priority over line endpoints so every arc endpoint lies algebraically
        // on its exact circle (x - cx)^2 + (y - cy)^2 - R^2 === 0!
        for (size_t i = 0; i < n; i++) {
            size_t prev = (i + n - 1) % n;
            auto &sp = el.segs[prev];
            auto &sc = el.segs[i];
            if (sp.is_arc && !sc.is_arc) {
                sc.x0 = sp.x1;
                sc.y0 = sp.y1;
            } else if (!sp.is_arc && sc.is_arc) {
                sp.x1 = sc.x0;
                sp.y1 = sc.y0;
            } else if (!sp.is_arc && !sc.is_arc) {
                sc.x0 = sp.x1;
                sc.y0 = sp.y1;
            } else {
                // Two arcs meet: verify exact vertex match (automatic for same-circle cardinal splits
                // and axis-aligned tangent arcs). If slightly shifted due to tangent S-curve snap,
                // shift sc's center along its exact radius direction to anchor at sp.end!
                Nf dx = nf_sub(&nf, sc.x0, sp.x1);
                Nf dy = nf_sub(&nf, sc.y0, sp.y1);
                if (!nfe_is_zero(&dx.e) || !nfe_is_zero(&dy.e)) {
                    sc.cx = nf_sub(&nf, sc.cx, dx);
                    sc.cy = nf_sub(&nf, sc.cy, dy);
                    sc.x0 = sp.x1;
                    sc.y0 = sp.y1;
                    Nf c1(d), s1(d);
                    quad_stereographic_cs(&nf, sc.quad, sc.t1, &c1, &s1);
                    sc.x1 = nf_add(&nf, sc.cx, nf_mul(&nf, sc.R, c1));
                    sc.y1 = nf_add(&nf, sc.cy, nf_mul(&nf, sc.R, s1));
                }
            }
        }

        // Drop any collapsed zero-length line segments that might result from snapping
        std::vector<Exact2dSeg> clean;
        clean.reserve(n);
        for (size_t i = 0; i < n; i++) {
            const auto &es = el.segs[i];
            if (!es.is_arc &&
                nf_is_zero(nf_sub(&nf, es.x1, es.x0)) &&
                nf_is_zero(nf_sub(&nf, es.y1, es.y0))) {
                continue;
            }
            clean.push_back(es);
        }
        if (clean.size() < 2) { nf_clear_field(&nf); return false; }
        el.segs = std::move(clean);
        loops_out->push_back(std::move(el));
    }

    nf_clear_field(&nf);
    *nf_kind_out = fk;
    return !loops_out->empty();
}

} // namespace cag_detail

void CagSnapDoubleToRat(BrepBigRat *out, double x, const CagSnapConfig &cfg) {
    cag_detail::snap_double_to_rat_impl(out, x, cfg);
}

BrepNfKind CagSnapAngleTrig(double angle_rad, BrepNfElem *cos_out, BrepNfElem *sin_out,
                            const CagSnapConfig &cfg) {
    return cag_detail::snap_angle_trig_impl(angle_rad, cos_out, sin_out, cfg);
}

bool CagMakeExtrudeFromLoopSetEx(const SBezierLoopSet *sbls,
                                 Vector t0, Vector t1,
                                 CagShell *out,
                                 const CagSnapConfig &cfg,
                                 std::vector<CagFaceMeta> *face_meta_out,
                                 const CagFaceTagCallback &tag_cb) {
    using namespace cag_detail;
    if (!sbls || !out || sbls->l.n <= 0) return false;
    if (face_meta_out) face_meta_out->clear();

    Vector delta = t1.Minus(t0);
    double height = delta.Magnitude();
    if (height < 1e-11) return false;

    // Determine sketch plane normal & point
    Vector plane_pt = sbls->point;
    Vector plane_n  = sbls->normal;
    if (plane_n.Magnitude() < 1e-9) {
        SBezierList tmp = {};
        for (int li = 0; li < sbls->l.n; li++)
            for (int ci = 0; ci < sbls->l[li].l.n; ci++)
                tmp.l.Add(&sbls->l[li].l[ci]);
        Vector pu, pv, ncp;
        bool cop = tmp.GetPlaneContainingBeziers(&plane_pt, &pu, &pv, &ncp);
        tmp.Clear();
        if (!cop) return false;
        plane_n = pu.Cross(pv);
    }
    if (plane_n.Magnitude() < 1e-9) return false;
    plane_n = plane_n.WithMagnitude(1.0);
    Vector ext_dir = delta.WithMagnitude(1.0);
    double align = std::fabs(ext_dir.Dot(plane_n));
    if (align < 1.0 - 1e-5) {
        // Oblique/skewed extrusion: only supported cleanly if profile has no arcs
        for (int li = 0; li < sbls->l.n; li++)
            for (int ci = 0; ci < sbls->l[li].l.n; ci++)
                if (sbls->l[li].l[ci].deg != 1) return false;
    }

    // Choose canonical orthonormal frame (U, V, N) with N = +ext_dir (extrusion goes z = 0 -> +height)
    Vector N = ext_dir;
    Vector U, V;
    if (std::fabs(std::fabs(N.z) - 1.0) <= cfg.angle_tol) {
        U = { 1, 0, 0 };
        V = (N.z > 0.0) ? Vector::From(0, 1, 0) : Vector::From(0, -1, 0);
    } else if (std::fabs(std::fabs(N.y) - 1.0) <= cfg.angle_tol) {
        U = { 1, 0, 0 };
        V = (N.y > 0.0) ? Vector::From(0, 0, -1) : Vector::From(0, 0, 1);
    } else if (std::fabs(std::fabs(N.x) - 1.0) <= cfg.angle_tol) {
        U = { 0, 1, 0 };
        V = (N.x > 0.0) ? Vector::From(0, 0, 1) : Vector::From(0, 0, -1);
    } else {
        U = N.Normal(0).WithMagnitude(1.0);
        V = N.Cross(U).WithMagnitude(1.0);
    }

    // Anchor local origin at plane_pt projected onto plane so coordinates stay centered & clean
    Vector orig_world = plane_pt.Plus(t0);
    // If N is axis-aligned, use exact world origin projection onto the sketch plane (keeps integer coords!)
    if (std::fabs(std::fabs(N.z) - 1.0) <= cfg.angle_tol) {
        orig_world = Vector::From(0.0, 0.0, plane_pt.z + t0.z);
    } else if (std::fabs(std::fabs(N.y) - 1.0) <= cfg.angle_tol) {
        orig_world = Vector::From(0.0, plane_pt.y + t0.y, 0.0);
    } else if (std::fabs(std::fabs(N.x) - 1.0) <= cfg.angle_tol) {
        orig_world = Vector::From(plane_pt.x + t0.x, 0.0, 0.0);
    }
    Vector sketch_orig = orig_world.Minus(t0);

    BrepNfKind sk_nf = BREP_NF_Q;
    std::vector<Exact2dLoop> loops;
    if (!ingest_planar_loopset_2d(sbls, sketch_orig, U, V, cfg, &sk_nf, &loops)) {
        return false;
    }

    Rat H_rat = r_snap(height, cfg);
    if (H_rat.sign() <= 0) return false;

    // Build canonical local BrepShell (z in [0, H_rat])
    BrepShell raw_sh;
    brep_shell_init(&raw_sh, sk_nf);
    const BrepNumField *nf = &raw_sh.nf;
    u32 d = nf->deg;
    Nf zero(d, 0, 1), one(d, 1, 1), neg1(d, -1, 1), H(d, H_rat);

    Vec3Nf eX(one, zero, zero), eY(zero, one, zero), eZ(zero, zero, one), eNegZ(zero, zero, neg1);
    Vec3Nf O_bot(zero, zero, zero), O_top(zero, zero, H);

    // 1. Bottom cap (z = 0, outward normal -Z, flip_u_and_reverse = true)
    u32 bot_fid = 0;
    if (!add_planar_2d_face(&raw_sh, O_bot, eX, eY, eNegZ, loops, true, &bot_fid)) {
        brep_shell_free(&raw_sh);
        return false;
    }
    emit_face_meta(face_meta_out, tag_cb, bot_fid, CagFaceRole::EXTRUDE_BOTTOM);

    // 2. Top cap (z = H, outward normal +Z, flip_u_and_reverse = false)
    u32 top_fid = 0;
    if (!add_planar_2d_face(&raw_sh, O_top, eX, eY, eZ, loops, false, &top_fid)) {
        brep_shell_free(&raw_sh);
        return false;
    }
    emit_face_meta(face_meta_out, tag_cb, top_fid, CagFaceRole::EXTRUDE_TOP);

    // 3. Side walls (planar quads for lines, stereographic (1,1,2) cylinders for circular arcs!)
    Vec3Nf b[4] = {
        Vec3Nf(one, zero, zero),  Vec3Nf(zero, one, zero),
        Vec3Nf(neg1, zero, zero), Vec3Nf(zero, neg1, zero)
    };
    for (const auto &lp : loops) {
        for (const auto &seg : lp.segs) {
            if (!seg.is_arc) {
                Nf dx = nf_sub(nf, seg.x1, seg.x0);
                Nf dy = nf_sub(nf, seg.y1, seg.y0);
                u32 sid = 0;
                BrepSurf *s = raw_add_surf(&raw_sh, &sid);
                s->kind = BREP_SURF_PLANE;
                s->orient = 1;
                v3_write(&s->origin, Vec3Nf(seg.x0, seg.y0, zero));
                v3_write(&s->e1, Vec3Nf(dx, dy, zero));
                v3_write(&s->e2, Vec3Nf(zero, zero, H));
                v3_write(&s->axis, Vec3Nf(dy, nf_neg(dx), zero));

                u32 fid = 0;
                BrepFace *f = raw_add_face(&raw_sh, sid, 1, &fid);
                raw_set_rect_uv_loop(nf, f, zero, one, zero, one);
                emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::EXTRUDE_SIDE,
                               seg.entity, seg.auxA, seg.src_loop, seg.src_curve);
            } else {
                int q = seg.quad & 3;
                u32 sid = 0;
                BrepSurf *s = raw_add_surf(&raw_sh, &sid);
                s->kind = BREP_SURF_CYLINDER;
                s->orient = 1;
                s->quad_idx = q;
                v3_write(&s->origin, Vec3Nf(seg.cx, seg.cy, zero));
                v3_write(&s->e1, b[q]);
                v3_write(&s->e2, b[(q + 1) & 3]);
                v3_write(&s->axis, eZ);
                nfe_copy(&s->r_major, &seg.R.e);
                nfe_copy(&s->z0, &zero.e);
                nfe_copy(&s->z1, &H.e);

                bool u_inc = (nf_sgn(nf, nf_sub(nf, seg.t1, seg.t0)) > 0);
                const Nf &ua = u_inc ? seg.t0 : seg.t1;
                const Nf &ub = u_inc ? seg.t1 : seg.t0;
                i32 face_orient = seg.ccw ? 1 : -1;

                u32 fid = 0;
                BrepFace *f = raw_add_face(&raw_sh, sid, face_orient, &fid);
                raw_set_rect_uv_loop(nf, f, ua, ub, zero, one);
                emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::EXTRUDE_SIDE,
                               seg.entity, seg.auxA, seg.src_loop, seg.src_curve);
            }
        }
    }

    // 4. Exact rigid map from canonical local frame to world frame + full algebraic certification!
    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_init(&rot[i][j], 1);
    BrepNfKind rot_nf = exact_rot_from_frame(U, V, N, rot, cfg);
    u32 dr = nf_deg(rot_nf);
    Vec3Nf trans(dr, r_snap(orig_world.x, cfg), r_snap(orig_world.y, cfg), r_snap(orig_world.z, cfg));

    bool ok = finalize_raw_shell_transformed(&raw_sh, rot_nf, rot, trans, out);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    brep_shell_free(&raw_sh);
    return ok;
}

} // namespace SolveSpace
