// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// Exact 360-deg Lathe & Partial Revolve Builder (CagMakeLatheFromLoopSet).

namespace SolveSpace {
namespace cag_detail {

struct RevSector {
    int q = 0;       // cardinal quadrant 0..3
    double phi_a = 0, phi_b = 0; // local angles in [0, pi/2]
    Nf u_a, u_b;     // exact stereographic params in [0, 1] over unified nf
};

// Build an exact circular disk face at z = z_val with exact rational corner frame (a, b):
//   S(1, 1/2) = (a, b, z_val), S(1/2, 1) = (-b, a, z_val) for +Z normal (or (b, -a) for -Z normal).
// Matches hyperboloid / cylinder / cone / sphere / torus 4-quadrant corners bit-identically in pure Q!
inline void add_exact_disk_face_ab(BrepShell *sh, const Nf &z_val,
                                   const Nf &a, const Nf &b, bool top_pos_z,
                                   u32 *fid_out = nullptr) {
    const BrepNumField *nf = &sh->nf;
    u32 d = nf->deg;
    Nf zero(d, 0, 1), one(d, 1, 1), neg1(d, -1, 1), two(d, 2, 1);

    // e1_dir = (a, b, 0); e2_dir = (-b, a, 0) if +Z, else (b, -a, 0) for -Z
    Nf e1x = a, e1y = b;
    Nf e2x = top_pos_z ? nf_neg(b) : b;
    Nf e2y = top_pos_z ? a : nf_neg(a);
    Nf two_e1x = nf_mul(nf, two, e1x), two_e1y = nf_mul(nf, two, e1y);
    Nf two_e2x = nf_mul(nf, two, e2x), two_e2y = nf_mul(nf, two, e2y);
    Nf ox = nf_neg(nf_add(nf, e1x, e2x));
    Nf oy = nf_neg(nf_add(nf, e1y, e2y));

    u32 sid = 0;
    BrepSurf *s = raw_add_surf(sh, &sid);
    s->kind = BREP_SURF_PLANE;
    s->orient = 1;
    v3_write(&s->origin, Vec3Nf(ox, oy, z_val));
    v3_write(&s->e1, Vec3Nf(two_e1x, two_e1y, zero));
    v3_write(&s->e2, Vec3Nf(two_e2x, two_e2y, zero));
    v3_write(&s->axis, Vec3Nf(zero, zero, top_pos_z ? one : neg1));

    u32 fid = 0;
    BrepFace *f = raw_add_face(sh, sid, 1, &fid);
    if (fid_out) *fid_out = fid;
    BrepUvLoop *l = raw_push_loop(f, false);

    // Circle (u - 1/2)^2 + (v - 1/2)^2 - 1/4 = 0
    Nf half(d, 1, 2), qtr(d, 1, 4);
    Rat pts_u[4] = { Rat(1, 1), Rat(1, 2), Rat(0, 1), Rat(1, 2) };
    Rat pts_v[4] = { Rat(1, 2), Rat(1, 1), Rat(1, 2), Rat(0, 1) };
    // Exact Pythagorean midpoints on circle (u-1/2)^2 + (v-1/2)^2 = 1/4:
    // (1/2 +/- 3/10, 1/2 +/- 4/10) -> (4/5, 9/10), (1/5, 9/10), (1/5, 1/10), (4/5, 1/10) -> 100% pure Q!
    Rat mid_u[4] = { Rat(4, 5), Rat(1, 5), Rat(1, 5), Rat(4, 5) };
    Rat mid_v[4] = { Rat(9, 10), Rat(9, 10), Rat(1, 10), Rat(1, 10) };

    for (int i = 0; i < 4; i++) {
        BrepUvSeg *e = raw_push_seg(l, d);
        e->kind = BREP_UV_SEG_ALG;
        e->u_monotone = true;
        raw_ra_set_rat(&e->u0, d, pts_u[i]);
        raw_ra_set_rat(&e->v0, d, pts_v[i]);
        raw_ra_set_rat(&e->u1, d, pts_u[(i + 1) & 3]);
        raw_ra_set_rat(&e->v1, d, pts_v[(i + 1) & 3]);
        e->curve_g = raw_alloc_circle_poly2(nf, half, half, qtr);
        br_copy(&e->mid_param, &mid_u[i].r);
        raw_ra_set_rat(&e->mid_val, d, mid_v[i]);
        br_copy(&e->mid_lo, &mid_v[i].r);
        br_copy(&e->mid_hi, &mid_v[i].r);
        e->alg_branch_rank = (i < 2) ? 1 : 0;
    }
    Rat wu(1, 2), wv(1, 2);
    br_copy(&f->wit_u, &wu.r);
    br_copy(&f->wit_v, &wv.r);
}

// Build exact 360-deg one-sheeted hyperboloid from a skew-line profile revolved around (pt, axis)
inline bool build_lathe_skew_hyperboloid(const SBezierLoopSet *sbls,
                                         Vector pt, Vector axis,
                                         CagShell *out,
                                         const CagSnapConfig &cfg,
                                         std::vector<CagFaceMeta> *face_meta_out,
                                         const CagFaceTagCallback &tag_cb) {
    // Find the unique skew line segment (non-coplanar with (pt, axis)) in sbls
    Vector A = axis.WithMagnitude(1.0);
    const SBezier *skew_sb = nullptr;
    int skew_li = -1, skew_ci = -1;
    for (int li = 0; li < sbls->l.n; li++) {
        const SBezierLoop &lp = sbls->l[li];
        for (int ci = 0; ci < lp.l.n; ci++) {
            const SBezier &sb = lp.l[ci];
            if (sb.deg != 1) continue;
            Vector p0 = sb.Start().Minus(pt);
            Vector p1 = sb.Finish().Minus(pt);
            double z0 = p0.Dot(A), z1 = p1.Dot(A);
            if (std::fabs(z1 - z0) < 1e-9) continue;
            Vector r0 = p0.Minus(A.ScaledBy(z0));
            Vector r1 = p1.Minus(A.ScaledBy(z1));
            double twist = std::fabs(r0.Cross(r1).Dot(A));
            if (twist > 1e-6 * (1.0 + r0.Magnitude() * r1.Magnitude())) {
                if (skew_sb) return false; // multiple skew lines not yet combined
                skew_sb = &sb;
                skew_li = li; skew_ci = ci;
            }
        }
    }
    if (!skew_sb) return false;

    Vector P0 = skew_sb->Start().Minus(pt);
    Vector P1 = skew_sb->Finish().Minus(pt);
    double z0 = P0.Dot(A), z1 = P1.Dot(A);
    if (z0 > z1) { std::swap(P0, P1); std::swap(z0, z1); }

    Vector R0_v = P0.Minus(A.ScaledBy(z0));
    Vector R1_v = P1.Minus(A.ScaledBy(z1));
    Vector d_xy = R1_v.Minus(R0_v);
    double d_xy2 = d_xy.MagSquared();
    if (d_xy2 < 1e-12) return false;
    double tw = -R0_v.Dot(d_xy) / d_xy2;
    Vector W_xy = R0_v.Plus(d_xy.ScaledBy(tw));
    double R0_val = W_xy.Magnitude();
    double wz = z0 + tw * (z1 - z0);
    if (R0_val < 1e-9) return false;

    Vector U = W_xy.WithMagnitude(1.0);
    Vector V = A.Cross(U).WithMagnitude(1.0);
    double dz = z1 - z0;
    double slope_val = d_xy.Dot(V) / dz;
    double zl0 = z0 - wz, zl1 = z1 - wz;

    Rat r0_r = r_snap(R0_val, cfg);
    Rat sl_r = r_snap(slope_val, cfg);
    Rat z0_r = r_snap(zl0, cfg);
    Rat z1_r = r_snap(zl1, cfg);
    if (r0_r.sign() <= 0 || r_cmp(z0_r, z1_r) >= 0) return false;

    BrepShell raw_sh;
    brep_shell_init(&raw_sh, BREP_NF_Q);
    const BrepNumField *nf = &raw_sh.nf;
    Nf zero(1, 0, 1), one(1, 1, 1), neg1(1, -1, 1);
    Nf r0_nf(1, r0_r), sl_nf(1, sl_r), z0_nf(1, z0_r), z1_nf(1, z1_r);

    Vec3Nf b[4] = {
        Vec3Nf(one, zero, zero),  Vec3Nf(zero, one, zero),
        Vec3Nf(neg1, zero, zero), Vec3Nf(zero, neg1, zero)
    };
    Vec3Nf eZ(zero, zero, one);

    // 4 stereographic (1,1,2) hyperboloid quadrant patches
    for (int q = 0; q < 4; q++) {
        u32 sid = 0;
        BrepSurf *s = raw_add_surf(&raw_sh, &sid);
        s->kind = BREP_SURF_HYPERBOLOID;
        s->orient = 1;
        s->quad_idx = q;
        v3_write(&s->origin, Vec3Nf(zero, zero, zero));
        v3_write(&s->e1, b[q]);
        v3_write(&s->e2, b[(q + 1) & 3]);
        v3_write(&s->axis, eZ);
        nfe_copy(&s->r_major, &r0_nf.e);
        nfe_copy(&s->r_minor, &sl_nf.e);
        nfe_copy(&s->z0, &z0_nf.e);
        nfe_copy(&s->z1, &z1_nf.e);

        u32 fid = 0;
        BrepFace *f = raw_add_face(&raw_sh, sid, 1, &fid);
        raw_set_rect_uv_loop(nf, f, zero, one, zero, one);
        emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::LATHE_SIDE,
                       skew_sb->entity, skew_sb->auxA, skew_li, skew_ci);
    }

    // Pure-Q exact rotated top & bottom circular cap disks (ZERO square roots!)
    Nf sz0 = nf_mul(nf, sl_nf, z0_nf);
    Nf sz1 = nf_mul(nf, sl_nf, z1_nf);
    u32 fbot = 0, ftop = 0;
    add_exact_disk_face_ab(&raw_sh, z0_nf, r0_nf, sz0, /*top_pos_z=*/false, &fbot);
    emit_face_meta(face_meta_out, tag_cb, fbot, CagFaceRole::LATHE_SIDE);
    add_exact_disk_face_ab(&raw_sh, z1_nf, r0_nf, sz1, /*top_pos_z=*/true,  &ftop);
    emit_face_meta(face_meta_out, tag_cb, ftop, CagFaceRole::LATHE_SIDE);

    Vector world_origin = pt.Plus(A.ScaledBy(wz));
    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_init(&rot[i][j], 1);
    BrepNfKind rot_nf = exact_rot_from_frame(U, V, A, rot, cfg);
    u32 dr = nf_deg(rot_nf);
    Vec3Nf trans(dr, r_snap(world_origin.x, cfg), r_snap(world_origin.y, cfg), r_snap(world_origin.z, cfg));

    bool ok = finalize_raw_shell_transformed(&raw_sh, rot_nf, rot, trans, out);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    brep_shell_free(&raw_sh);
    return ok;
}

} // namespace cag_detail

bool CagMakeLatheFromLoopSet(const SBezierLoopSet *sbls,
                             Vector pt, Vector axis,
                             CagShell *out,
                             double angle_start_rad,
                             double angle_end_rad,
                             const CagSnapConfig &cfg,
                             std::vector<CagFaceMeta> *face_meta_out,
                             const CagFaceTagCallback &tag_cb) {
    using namespace cag_detail;
    if (!sbls || !out || sbls->l.n <= 0) return false;
    if (face_meta_out) face_meta_out->clear();
    if (axis.Magnitude() < 1e-12) return false;
    Vector A = axis.WithMagnitude(1.0);

    double da_total = angle_end_rad - angle_start_rad;
    if (std::fabs(da_total) < 1e-7) return false;
    if (da_total < 0.0) { std::swap(angle_start_rad, angle_end_rad); da_total = -da_total; }
    bool is_full = (da_total >= 2.0 * PI - 1e-6);

    // 1. Find point farthest from revolution axis (pt, A) and check meridian coplanarity
    Vector p_far = {};
    double max_r = -1.0;
    for (int li = 0; li < sbls->l.n; li++) {
        for (int ci = 0; ci < sbls->l[li].l.n; ci++) {
            const SBezier &sb = sbls->l[li].l[ci];
            for (int k = 0; k <= sb.deg; k++) {
                Vector d = sb.ctrl[k].Minus(pt);
                Vector radial = d.Minus(A.ScaledBy(d.Dot(A)));
                double r = radial.Magnitude();
                if (r > max_r) { max_r = r; p_far = sb.ctrl[k]; }
            }
        }
    }
    if (max_r < 1e-9) return false;
    Vector d_far = p_far.Minus(pt);
    Vector U = d_far.Minus(A.ScaledBy(d_far.Dot(A))).WithMagnitude(1.0);
    Vector V = A.Cross(U).WithMagnitude(1.0);

    // Check if any control point leaves the meridian plane (U, A) => skew-line hyperboloid!
    bool is_skew = false;
    for (int li = 0; li < sbls->l.n && !is_skew; li++) {
        for (int ci = 0; ci < sbls->l[li].l.n && !is_skew; ci++) {
            const SBezier &sb = sbls->l[li].l[ci];
            for (int k = 0; k <= sb.deg; k++) {
                double off = std::fabs(sb.ctrl[k].Minus(pt).Dot(V));
                if (off > std::max(cfg.planar_tol, 1e-5)) { is_skew = true; break; }
            }
        }
    }
    if (is_skew) {
        if (!is_full) return false; // partial skew hyperboloid not needed
        return build_lathe_skew_hyperboloid(sbls, pt, A, out, cfg, face_meta_out, tag_cb);
    }

    // 2. Ingest coplanar meridian profile into Exact2dLoop[] in (r, z) = (U, A) coordinates!
    BrepNfKind prof_nf = BREP_NF_Q;
    std::vector<Exact2dLoop> loops;
    if (!ingest_planar_loopset_2d(sbls, pt, U, A, cfg, &prof_nf, &loops)) return false;

    // 3. Decompose longitude revolution [angle_start, angle_end] into cardinal sectors (<= 90 deg each)
    struct RawSec { int q; double pa, pb; };
    std::vector<RawSec> raw_secs;
    if (is_full) {
        for (int q = 0; q < 4; q++) raw_secs.push_back({ q, 0.0, 0.5 * PI });
    } else {
        const double hpi = 0.5 * PI;
        const double eps = 1e-7;
        std::vector<double> knots;
        knots.push_back(angle_start_rad);
        int k0 = (int)std::floor((angle_start_rad + eps) / hpi) + 1;
        int k1 = (int)std::ceil((angle_end_rad - eps) / hpi) - 1;
        for (int k = k0; k <= k1; k++) knots.push_back(k * hpi);
        knots.push_back(angle_end_rad);
        for (size_t i = 0; i + 1 < knots.size(); i++) {
            double ka = knots[i], kb = knots[i + 1];
            if (kb - ka < 1e-8) continue;
            double km = 0.5 * (ka + kb);
            double km_w = std::fmod(km, 2.0 * PI);
            if (km_w < 0.0) km_w += 2.0 * PI;
            int q = ((int)std::floor(km_w / hpi)) & 3;
            double q_base = std::floor(km / hpi) * hpi;
            double pa = std::clamp(ka - q_base, 0.0, hpi);
            double pb = std::clamp(kb - q_base, 0.0, hpi);
            raw_secs.push_back({ q, pa, pb });
        }
    }
    if (raw_secs.empty()) return false;

    // Determine unified BrepNfKind across profile & longitude sectors
    BrepNfKind fk = prof_nf;
    for (const auto &rs : raw_secs) {
        Nf tmp;
        fk = nf_join_kind(fk, snap_quad_half_tan(rs.pa, &tmp, cfg));
        fk = nf_join_kind(fk, snap_quad_half_tan(rs.pb, &tmp, cfg));
    }

    BrepShell raw_sh;
    brep_shell_init(&raw_sh, fk);
    const BrepNumField *nf = &raw_sh.nf;
    u32 d = nf->deg;

    // Embed profile loops into unified field fk if fk > prof_nf
    if (fk != prof_nf) {
        for (auto &lp : loops) {
            for (auto &seg : lp.segs) {
                seg.x0 = nf_embed(fk, seg.x0, prof_nf);
                seg.y0 = nf_embed(fk, seg.y0, prof_nf);
                seg.x1 = nf_embed(fk, seg.x1, prof_nf);
                seg.y1 = nf_embed(fk, seg.y1, prof_nf);
                if (seg.is_arc) {
                    seg.cx = nf_embed(fk, seg.cx, prof_nf);
                    seg.cy = nf_embed(fk, seg.cy, prof_nf);
                    seg.R  = nf_embed(fk, seg.R,  prof_nf);
                    seg.t0 = nf_embed(fk, seg.t0, prof_nf);
                    seg.t1 = nf_embed(fk, seg.t1, prof_nf);
                }
            }
        }
    }

    // Populate exact longitude RevSector[]
    std::vector<RevSector> secs(raw_secs.size());
    for (size_t i = 0; i < raw_secs.size(); i++) {
        secs[i].q = raw_secs[i].q;
        secs[i].phi_a = raw_secs[i].pa;
        secs[i].phi_b = raw_secs[i].pb;
        Nf ua_raw, ub_raw;
        BrepNfKind ka = snap_quad_half_tan(raw_secs[i].pa, &ua_raw, cfg);
        BrepNfKind kb = snap_quad_half_tan(raw_secs[i].pb, &ub_raw, cfg);
        secs[i].u_a = nf_embed(fk, ua_raw, ka);
        secs[i].u_b = nf_embed(fk, ub_raw, kb);
    }

    Nf zero(d, 0, 1), one(d, 1, 1), neg1(d, -1, 1);
    Vec3Nf b[4] = {
        Vec3Nf(one, zero, zero),  Vec3Nf(zero, one, zero),
        Vec3Nf(neg1, zero, zero), Vec3Nf(zero, neg1, zero)
    };
    Vec3Nf b_cw[4] = {
        Vec3Nf(one, zero, zero),  Vec3Nf(zero, neg1, zero),
        Vec3Nf(neg1, zero, zero), Vec3Nf(zero, one, zero)
    };
    Vec3Nf eX(one, zero, zero), eY(zero, one, zero), eZ(zero, zero, one), eNegZ(zero, zero, neg1);
    Vec3Nf origin0(zero, zero, zero);

    // 4. For partial REVOLVE: emit exact planar Start Cap & End Cap!
    if (!is_full) {
        Nf cs(d), ss(d), ce(d), se(d);
        quad_stereographic_cs(nf, secs.front().q, secs.front().u_a, &cs, &ss);
        quad_stereographic_cs(nf, secs.back().q,  secs.back().u_b,  &ce, &se);
        Vec3Nf er_s(cs, ss, zero), neg_eth_s(ss, nf_neg(cs), zero); // -e_theta = (s, -c, 0) = e_r x e_z!
        Vec3Nf er_e(ce, se, zero), pos_eth_e(nf_neg(se), ce, zero); // +e_theta = (-s, c, 0) = (-e_r) x e_z!
        u32 fs = 0, fe = 0;
        if (!add_planar_2d_face(&raw_sh, origin0, er_s, eZ, neg_eth_s, loops, false, &fs)) {
            brep_shell_free(&raw_sh); return false;
        }
        emit_face_meta(face_meta_out, tag_cb, fs, CagFaceRole::REVOLVE_START);
        if (!add_planar_2d_face(&raw_sh, origin0, er_e, eZ, pos_eth_e, loops, true, &fe)) {
            brep_shell_free(&raw_sh); return false;
        }
        emit_face_meta(face_meta_out, tag_cb, fe, CagFaceRole::REVOLVE_END);
    }

    // 5. Revolve every segment of every profile loop!
    for (const auto &lp : loops) {
        for (const auto &seg : lp.segs) {
            if (!seg.is_arc) {
                bool r0_zero = nfe_is_zero(&seg.x0.e);
                bool r1_zero = nfe_is_zero(&seg.x1.e);
                if (r0_zero && r1_zero) continue; // on-axis edge -> no revolved surface

                Nf dr = nf_sub(nf, seg.x1, seg.x0);
                Nf dz = nf_sub(nf, seg.y1, seg.y0);

                if (nfe_is_zero(&dz.e)) {
                    // Horizontal line (z = const): exact planar disk / annulus / annular sector!
                    bool r_inc = (nfe_sgn(nf, &dr.e) > 0);
                    const Nf &r_lo = r_inc ? seg.x0 : seg.x1;
                    const Nf &r_hi = r_inc ? seg.x1 : seg.x0;
                    bool top_pos_z = !r_inc; // dr < 0 => outward normal +Z; dr > 0 => -Z
                    bool has_inner = (nfe_sgn(nf, &r_lo.e) > 0);

                    if (is_full && !has_inner) {
                        u32 fid = 0;
                        add_exact_disk_face_ab(&raw_sh, seg.y0, r_hi, zero, top_pos_z, &fid);
                        emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::LATHE_SIDE,
                                       seg.entity, seg.auxA, seg.src_loop, seg.src_curve);
                    } else {
                        std::vector<Exact2dLoop> hloops;
                        auto make_arc_seg = [&](const Nf &rad, int q, const Nf &ta, const Nf &tb, bool ccw) {
                            Exact2dSeg as;
                            as.is_arc = true;
                            as.cx = zero; as.cy = zero; as.R = rad;
                            as.quad = q; as.t0 = ta; as.t1 = tb; as.ccw = ccw;
                            Nf ca(d), sa(d), cb(d), sb(d);
                            quad_stereographic_cs(nf, q, ta, &ca, &sa);
                            quad_stereographic_cs(nf, q, tb, &cb, &sb);
                            as.x0 = nf_mul(nf, rad, ca); as.y0 = nf_mul(nf, rad, sa);
                            as.x1 = nf_mul(nf, rad, cb); as.y1 = nf_mul(nf, rad, sb);
                            return as;
                        };
                        if (is_full) {
                            Exact2dLoop outer; outer.is_hole = false;
                            for (int q = 0; q < 4; q++) outer.segs.push_back(make_arc_seg(r_hi, q, zero, one, true));
                            hloops.push_back(std::move(outer));
                            Exact2dLoop inner; inner.is_hole = true;
                            for (int q = 3; q >= 0; q--) inner.segs.push_back(make_arc_seg(r_lo, q, one, zero, false));
                            hloops.push_back(std::move(inner));
                        } else {
                            Exact2dLoop sec_lp; sec_lp.is_hole = false;
                            Nf cs(d), ss(d), ce(d), se(d);
                            quad_stereographic_cs(nf, secs.front().q, secs.front().u_a, &cs, &ss);
                            quad_stereographic_cs(nf, secs.back().q,  secs.back().u_b,  &ce, &se);
                            // Radial line at a_start: r_lo -> r_hi
                            {
                                Exact2dSeg rl; rl.is_arc = false;
                                rl.x0 = nf_mul(nf, r_lo, cs); rl.y0 = nf_mul(nf, r_lo, ss);
                                rl.x1 = nf_mul(nf, r_hi, cs); rl.y1 = nf_mul(nf, r_hi, ss);
                                sec_lp.segs.push_back(rl);
                            }
                            for (const auto &sc : secs) {
                                sec_lp.segs.push_back(make_arc_seg(r_hi, sc.q, sc.u_a, sc.u_b, true));
                            }
                            // Radial line at a_end: r_hi -> r_lo
                            {
                                Exact2dSeg rl; rl.is_arc = false;
                                rl.x0 = nf_mul(nf, r_hi, ce); rl.y0 = nf_mul(nf, r_hi, se);
                                rl.x1 = nf_mul(nf, r_lo, ce); rl.y1 = nf_mul(nf, r_lo, se);
                                sec_lp.segs.push_back(rl);
                            }
                            if (has_inner) {
                                for (size_t k = secs.size(); k > 0; k--) {
                                    const auto &sc = secs[k - 1];
                                    sec_lp.segs.push_back(make_arc_seg(r_lo, sc.q, sc.u_b, sc.u_a, false));
                                }
                            }
                            hloops.push_back(std::move(sec_lp));
                        }
                        u32 fid = 0;
                        if (!add_planar_2d_face(&raw_sh, Vec3Nf(zero, zero, seg.y0), eX, eY,
                                                top_pos_z ? eZ : eNegZ, hloops, !top_pos_z, &fid)) {
                            brep_shell_free(&raw_sh); return false;
                        }
                        emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::LATHE_SIDE,
                                       seg.entity, seg.auxA, seg.src_loop, seg.src_curve);
                    }
                } else if (nfe_is_zero(&dr.e)) {
                    // Vertical line (r = const > 0): exact stereographic CYLINDER!
                    bool z_inc = (nfe_sgn(nf, &dz.e) > 0);
                    const Nf &z_lo = z_inc ? seg.y0 : seg.y1;
                    const Nf &z_hi = z_inc ? seg.y1 : seg.y0;
                    i32 fori = z_inc ? 1 : -1;
                    for (const auto &sc : secs) {
                        u32 sid = 0;
                        BrepSurf *s = raw_add_surf(&raw_sh, &sid);
                        s->kind = BREP_SURF_CYLINDER;
                        s->orient = 1;
                        s->quad_idx = sc.q;
                        v3_write(&s->origin, origin0);
                        v3_write(&s->e1, b[sc.q]);
                        v3_write(&s->e2, b[(sc.q + 1) & 3]);
                        v3_write(&s->axis, eZ);
                        nfe_copy(&s->r_major, &seg.x0.e);
                        nfe_copy(&s->z0, &z_lo.e);
                        nfe_copy(&s->z1, &z_hi.e);

                        u32 fid = 0;
                        BrepFace *f = raw_add_face(&raw_sh, sid, fori, &fid);
                        raw_set_rect_uv_loop(nf, f, sc.u_a, sc.u_b, zero, one);
                        emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::LATHE_SIDE,
                                       seg.entity, seg.auxA, seg.src_loop, seg.src_curve);
                    }
                } else {
                    // Slanted coplanar line: exact stereographic CONE / frustum!
                    // z_apex = (r1*z0 - r0*z1) / (r1 - r0)
                    Nf z_apex = nf_div(nf, nf_sub(nf, nf_mul(nf, seg.x1, seg.y0), nf_mul(nf, seg.x0, seg.y1)), dr);
                    Nf h0 = nf_sub(nf, seg.y0, z_apex);
                    Nf h1 = nf_sub(nf, seg.y1, z_apex);
                    i32 s_ax = (nfe_sgn(nf, &h0.e) != 0) ? nfe_sgn(nf, &h0.e) : nfe_sgn(nf, &h1.e);
                    if (s_ax == 0) { brep_shell_free(&raw_sh); return false; }
                    Nf d0 = (s_ax > 0) ? h0 : nf_neg(h0);
                    Nf d1 = (s_ax > 0) ? h1 : nf_neg(h1);
                    bool d0_lt_d1 = (nf_sgn(nf, nf_sub(nf, d1, d0)) > 0);
                    const Nf &d_lo = d0_lt_d1 ? d0 : d1;
                    const Nf &d_hi = d0_lt_d1 ? d1 : d0;
                    Nf slope_raw = nf_div(nf, dr, dz);
                    Nf kslope = (nfe_sgn(nf, &slope_raw.e) < 0) ? nf_neg(slope_raw) : slope_raw;
                    i32 fori = (nfe_sgn(nf, &dz.e) > 0) ? 1 : -1;
                    int pole_idx = nfe_is_zero(&d_lo.e) ? 0 : -1;

                    for (const auto &sc : secs) {
                        u32 sid = 0;
                        BrepSurf *s = raw_add_surf(&raw_sh, &sid);
                        s->kind = BREP_SURF_CONE;
                        s->orient = 1;
                        v3_write(&s->origin, Vec3Nf(zero, zero, z_apex));
                        nfe_copy(&s->r_major, &kslope.e);
                        nfe_copy(&s->z0, &d_lo.e);
                        nfe_copy(&s->z1, &d_hi.e);

                        Nf ua_use(d), ub_use(d);
                        if (s_ax > 0) {
                            s->quad_idx = sc.q;
                            v3_write(&s->e1, b[sc.q]);
                            v3_write(&s->e2, b[(sc.q + 1) & 3]);
                            v3_write(&s->axis, eZ);
                            ua_use = sc.u_a; ub_use = sc.u_b;
                        } else {
                            // Cone opens toward -Z: right-handed CW basis b_cw[(3 - q) & 3]!
                            int qcw = (3 - sc.q) & 3;
                            s->quad_idx = qcw;
                            v3_write(&s->e1, b_cw[qcw]);
                            v3_write(&s->e2, b_cw[(qcw + 1) & 3]);
                            v3_write(&s->axis, eNegZ);
                            ua_use = nf_div(nf, nf_sub(nf, one, sc.u_b), nf_add(nf, one, sc.u_b));
                            ub_use = nf_div(nf, nf_sub(nf, one, sc.u_a), nf_add(nf, one, sc.u_a));
                        }

                        u32 fid = 0;
                        BrepFace *f = raw_add_face(&raw_sh, sid, fori, &fid);
                        raw_set_rect_uv_loop(nf, f, ua_use, ub_use, zero, one, pole_idx);
                        emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::LATHE_SIDE,
                                       seg.entity, seg.auxA, seg.src_loop, seg.src_curve);
                    }
                }
            } else {
                // Circular arc in meridian plane (r, z): ON-AXIS -> SPHERE, OFF-AXIS -> TORUS!
                i32 fori = seg.ccw ? 1 : -1;
                bool t_inc = (nf_sgn(nf, nf_sub(nf, seg.t1, seg.t0)) > 0);
                const Nf &va = t_inc ? seg.t0 : seg.t1;
                const Nf &vb = t_inc ? seg.t1 : seg.t0;

                if (nfe_is_zero(&seg.cx.e)) {
                    // On-axis circular arc => exact stereographic SPHERE / cap / zone!
                    int hemi = (seg.quad == 0) ? 1 : 0; // quad 0 = North, quad 3 = South
                    int pole_idx = -1;
                    if (hemi == 0 && nfe_is_zero(&va.e)) pole_idx = 0;
                    if (hemi == 1 && nf_is_zero(nf_sub(nf, vb, one))) pole_idx = 2;
                    for (const auto &sc : secs) {
                        u32 sid = 0;
                        BrepSurf *s = raw_add_surf(&raw_sh, &sid);
                        s->kind = BREP_SURF_SPHERE;
                        s->orient = 1;
                        s->hemi = hemi;
                        s->quad_idx = sc.q;
                        v3_write(&s->origin, Vec3Nf(zero, zero, seg.cy));
                        v3_write(&s->e1, b[sc.q]);
                        v3_write(&s->e2, b[(sc.q + 1) & 3]);
                        v3_write(&s->axis, eZ);
                        nfe_copy(&s->r_major, &seg.R.e);

                        u32 fid = 0;
                        BrepFace *f = raw_add_face(&raw_sh, sid, fori, &fid);
                        raw_set_rect_uv_loop(nf, f, sc.u_a, sc.u_b, va, vb, pole_idx);
                        emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::LATHE_SIDE,
                                       seg.entity, seg.auxA, seg.src_loop, seg.src_curve);
                    }
                } else {
                    // Off-axis circular arc => exact stereographic TORUS / band / groove!
                    if (nfe_sgn(nf, &seg.cx.e) < 0) { brep_shell_free(&raw_sh); return false; }
                    if (nf_sgn(nf, nf_sub(nf, seg.cx, seg.R)) < 0) {
                        // Self-intersecting spindle torus not representable cleanly
                        brep_shell_free(&raw_sh); return false;
                    }
                    bool is_horn = nf_is_zero(nf_sub(nf, seg.cx, seg.R));
                    int qv = seg.quad & 3;
                    int pole_idx = -1;
                    if (is_horn) {
                        if (qv == 1 && nf_is_zero(nf_sub(nf, vb, one))) pole_idx = 2;
                        if (qv == 2 && nfe_is_zero(&va.e)) pole_idx = 0;
                    }
                    for (const auto &sc : secs) {
                        u32 sid = 0;
                        BrepSurf *s = raw_add_surf(&raw_sh, &sid);
                        s->kind = BREP_SURF_TORUS;
                        s->orient = 1;
                        s->quad_idx = sc.q;
                        s->minor_quad = qv;
                        v3_write(&s->origin, Vec3Nf(zero, zero, seg.cy));
                        v3_write(&s->e1, b[sc.q]);
                        v3_write(&s->e2, b[(sc.q + 1) & 3]);
                        v3_write(&s->axis, eZ);
                        nfe_copy(&s->r_major, &seg.cx.e);
                        nfe_copy(&s->r_minor, &seg.R.e);

                        u32 fid = 0;
                        BrepFace *f = raw_add_face(&raw_sh, sid, fori, &fid);
                        raw_set_rect_uv_loop(nf, f, sc.u_a, sc.u_b, va, vb, pole_idx);
                        emit_face_meta(face_meta_out, tag_cb, fid, CagFaceRole::LATHE_SIDE,
                                       seg.entity, seg.auxA, seg.src_loop, seg.src_curve);
                    }
                }
            }
        }
    }

    // 6. Rigid transform from canonical local frame (pt, U, V, A) to world space + certify!
    BrepNfElem rot[3][3];
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_init(&rot[i][j], 1);
    BrepNfKind rot_nf = exact_rot_from_frame(U, V, A, rot, cfg);
    u32 dr = nf_deg(rot_nf);
    Vec3Nf trans(dr, r_snap(pt.x, cfg), r_snap(pt.y, cfg), r_snap(pt.z, cfg));

    bool ok = finalize_raw_shell_transformed(&raw_sh, rot_nf, rot, trans, out);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) nfe_clear(&rot[i][j]);
    brep_shell_free(&raw_sh);
    return ok;
}

} // namespace SolveSpace
