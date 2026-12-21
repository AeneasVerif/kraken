/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * Stage V5d-2 Strict Verified-Only Fillet & HLR Host Extensions
 * (`vkernel_strict_hlr_fillet.hpp`, included by `vkernel_strict_core.hpp`).
 */
#ifndef SOLVESPACE_VKERNEL_STRICT_HLR_FILLET_HPP
#define SOLVESPACE_VKERNEL_STRICT_HLR_FILLET_HPP

namespace slvs_vkstrict {

/* ============================================================================
 * 8. Verified Exact Analytic Fillets (`VKernelFillet` + `StepVerify --strict`)
 * ============================================================================ */

struct StrictFilletShell {
    BrepVkFilletBox               canon_box{};
    BrepVkFilletCounts            cnt{};
    std::vector<BrepVkFilletVert> verts;
    std::vector<BrepVkFilletSurf> surfs;
    std::vector<BrepVkFilletFace> faces;
    std::vector<BrepVkFilletHe>   hes;
    int64_t                       scale_den = 1;

    BrepVkFilletShellBufs bufs() {
        return {verts.data(), verts.size(), surfs.data(), surfs.size(),
                faces.data(), faces.size(), hes.data(), hes.size()};
    }
    BrepVkFilletShellBufs const_bufs() const {
        return const_cast<StrictFilletShell *>(this)->bufs();
    }
    bool valid() const {
        return cnt.n_faces > 0 && cnt.n_verts > 0 && cnt.n_hes > 0 && scale_den >= 1;
    }
};

inline double fillet_shell_exact_volume(const StrictFilletShell &fsh) {
    if (!fsh.valid()) return 0.0;
    const double inv = 1.0 / static_cast<double>(fsh.scale_den);
    const double Lx = static_cast<double>(fsh.canon_box.x1 - fsh.canon_box.x0) * inv;
    const double Ly = static_cast<double>(fsh.canon_box.y1 - fsh.canon_box.y0) * inv;
    const double Lz = static_cast<double>(fsh.canon_box.z1 - fsh.canon_box.z0) * inv;
    const double R  = static_cast<double>(fsh.canon_box.r) * inv;
    if (fsh.canon_box.mode == BREP_VKFILLET_MODE_ROUNDED) {
        return Lx * Ly * Lz + 2.0 * R * (Lx * Ly + Ly * Lz + Lz * Lx)
             + kPi * R * R * (Lx + Ly + Lz) + (4.0 / 3.0) * kPi * R * R * R;
    }
    if (fsh.canon_box.mode == BREP_VKFILLET_MODE_FILLET1) {
        return Lx * Ly * Lz - (1.0 - kPi / 4.0) * R * R * Ly;
    }
    if (fsh.canon_box.mode == BREP_VKFILLET_MODE_FILLET4TOP) {
        return (Lz - R) * (Lx * Ly - (4.0 - kPi) * R * R)
             + R * (Lx - 2.0 * R) * (Ly - 2.0 * R)
             + (kPi / 2.0) * R * R * (Lx + Ly - 4.0 * R)
             + (2.0 / 3.0) * kPi * R * R * R;
    }
    return 0.0;
}

inline bool produce_filleted_box(const int64_t wmin[3], const int64_t wmax[3],
                                 int64_t r_grid, uint64_t mode, int64_t scale_den,
                                 StrictFilletShell &out, std::string &err) {
    if (scale_den < 1) return fail(err, "invalid fillet scale_den");
    BrepVkFilletBox cbox{wmin[0], wmax[0], wmin[1], wmax[1], wmin[2], wmax[2], r_grid, mode};
    count_x64();
    if (leanqbe_brep_vkfillet_check_box(&cbox) != BREP_VKFILLET_OK) {
        return fail(err, "VKernelFillet check_box rejected box/radius/mode");
    }
    out = {};
    out.canon_box = cbox;
    out.scale_den = scale_den;
    out.verts.resize(64); out.surfs.resize(64); out.faces.resize(64); out.hes.resize(128);
    BrepVkFilletShellBufs bufs = out.bufs();
    count_x64();
    uint64_t rc = (mode == BREP_VKFILLET_MODE_ROUNDED)
        ? leanqbe_brep_vkfillet_produce_rounded_box(&cbox, &bufs, &out.cnt)
        : leanqbe_brep_vkfillet_produce_filleted_box(&cbox, &bufs, &out.cnt);
    if (rc != BREP_VKFILLET_OK) {
        return fail(err, "VKernelFillet producer failed (rc=" + std::to_string(rc) + ")");
    }
    count_x64();
    if (leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &out.cnt) != BREP_VKFILLET_OK) {
        return fail(err, "VKernelFillet check_shell_watertight failed");
    }
    if (mode == BREP_VKFILLET_MODE_ROUNDED) {
        for (uint64_t i = 0; i < out.cnt.n_verts; i++) {
            count_x64();
            if (leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(
                    &cbox, out.verts[static_cast<size_t>(i)].x,
                    out.verts[static_cast<size_t>(i)].y,
                    out.verts[static_cast<size_t>(i)].z) != 0LL) {
                return fail(err, "VKernelFillet rounded-box vertex failed SDF == 0");
            }
        }
    }
    out.verts.resize(static_cast<size_t>(out.cnt.n_verts));
    out.surfs.resize(static_cast<size_t>(out.cnt.n_surfs));
    out.faces.resize(static_cast<size_t>(out.cnt.n_faces));
    out.hes.resize(static_cast<size_t>(out.cnt.n_hes));
    return true;
}

inline std::string fmt_step_real_classic(double v) {
    if (std::fabs(v) < 1e-15) v = 0.0;
    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << std::setprecision(17) << v;
    std::string s = oss.str();
    for (char &ch : s) {
        if (ch == 'e') ch = 'E';
        if (ch == ',') ch = '.';
    }
    size_t epos = s.find('E');
    if (s.find('.') == std::string::npos) {
        if (epos != std::string::npos) s.insert(epos, ".");
        else s.push_back('.');
    }
    return s;
}

inline bool export_fillet_step_bytes(const StrictFilletShell &fsh, uint64_t step_flags,
                                     std::vector<uint8_t> &out_bytes, std::string &err) {
    if (!fsh.valid()) return fail(err, "cannot export invalid fillet shell");
    BrepVkFilletShellBufs bufs = fsh.const_bufs();
    count_x64();
    if (leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &fsh.cnt) != BREP_VKFILLET_OK) {
        return fail(err, "fillet shell failed watertight check before STEP export");
    }
    const double inv = 1.0 / static_cast<double>(fsh.scale_den);
    auto dot3 = [](const double a[3], const double b[3]) {
        return a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
    };
    auto cross3 = [](const double a[3], const double b[3], double o[3]) {
        o[0] = a[1]*b[2] - a[2]*b[1];
        o[1] = a[2]*b[0] - a[0]*b[2];
        o[2] = a[0]*b[1] - a[1]*b[0];
    };
    auto norm3 = [](const double a[3], double o[3]) -> bool {
        double l = std::sqrt(a[0]*a[0] + a[1]*a[1] + a[2]*a[2]);
        if (!(l > 1e-15)) return false;
        o[0] = a[0]/l; o[1] = a[1]/l; o[2] = a[2]/l;
        return true;
    };
    auto ortho_x = [&](const double z[3], const double hint[3], double o[3]) {
        double d = dot3(hint, z);
        double p[3] = {hint[0]-d*z[0], hint[1]-d*z[1], hint[2]-d*z[2]};
        if (norm3(p, o)) return;
        double fb[3] = {(std::fabs(z[0]) < 0.9) ? 1.0 : 0.0,
                        (std::fabs(z[0]) < 0.9) ? 0.0 : 1.0, 0.0}, c[3];
        cross3(z, fb, c);
        (void)norm3(c, o);
    };

    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    std::vector<uint8_t> hdr(2048);
    count_x64();
    uint64_t hlen = (step_flags & BREP_STEP_FLAG_AP242)
        ? leanqbe_brep_step_emit_header_ap242(hdr.data(), hdr.size(), 0ULL)
        : leanqbe_brep_step_emit_header(hdr.data(), hdr.size(), 0ULL);
    if (hlen == BREP_STEP_OVF || hlen > hdr.size()) return fail(err, "fillet STEP header emit failed");
    oss.write(reinterpret_cast<const char *>(hdr.data()), static_cast<std::streamsize>(hlen));

    uint32_t nid = 18u;
    auto emit_pt = [&](const double p[3]) -> uint32_t {
        uint32_t id = nid++;
        oss << "#" << id << "=CARTESIAN_POINT('',(" << fmt_step_real_classic(p[0]) << ","
            << fmt_step_real_classic(p[1]) << "," << fmt_step_real_classic(p[2]) << "));\n";
        return id;
    };
    auto emit_dir = [&](const double d[3]) -> uint32_t {
        uint32_t id = nid++;
        oss << "#" << id << "=DIRECTION('',(" << fmt_step_real_classic(d[0]) << ","
            << fmt_step_real_classic(d[1]) << "," << fmt_step_real_classic(d[2]) << "));\n";
        return id;
    };
    auto emit_ax2 = [&](const double o[3], const double z[3], const double x[3]) -> uint32_t {
        uint32_t pid = emit_pt(o), zid = emit_dir(z), xid = emit_dir(x), pl = nid++;
        oss << "#" << pl << "=AXIS2_PLACEMENT_3D('',#" << pid << ",#" << zid << ",#" << xid << ");\n";
        return pl;
    };

    const uint64_t nv = fsh.cnt.n_verts, nf = fsh.cnt.n_faces, ne = fsh.cnt.n_edges;
    std::vector<uint32_t> vp(static_cast<size_t>(nv), 0u), sf(static_cast<size_t>(nf), 0u);
    std::vector<uint32_t> ec(static_cast<size_t>(ne), 0u), af(static_cast<size_t>(nf), 0u);
    std::vector<uint64_t> ev0(static_cast<size_t>(ne), 0ULL), ev1(static_cast<size_t>(ne), 0ULL);

    for (uint64_t i = 0; i < nv; i++) {
        double p[3] = {static_cast<double>(fsh.verts[static_cast<size_t>(i)].x) * inv,
                       static_cast<double>(fsh.verts[static_cast<size_t>(i)].y) * inv,
                       static_cast<double>(fsh.verts[static_cast<size_t>(i)].z) * inv};
        uint32_t cp = emit_pt(p);
        vp[static_cast<size_t>(i)] = nid++;
        oss << "#" << vp[static_cast<size_t>(i)] << "=VERTEX_POINT('',#" << cp << ");\n";
    }
    for (uint64_t fi = 0; fi < nf; fi++) {
        const BrepVkFilletFace &f = fsh.faces[static_cast<size_t>(fi)];
        const BrepVkFilletSurf &s = fsh.surfs[static_cast<size_t>(f.surf_id)];
        double o[3] = {static_cast<double>(s.ox)*inv, static_cast<double>(s.oy)*inv, static_cast<double>(s.oz)*inv};
        double a_raw[3] = {static_cast<double>(s.ax), static_cast<double>(s.ay), static_cast<double>(s.az)};
        double r_raw[3] = {static_cast<double>(s.rx), static_cast<double>(s.ry), static_cast<double>(s.rz)};
        double z[3], x[3];
        if (s.kind == BREP_VKFILLET_SURF_PLANE) {
            if (!norm3(a_raw, z)) return fail(err, "degenerate fillet plane normal");
            ortho_x(z, r_raw, x);
            uint32_t pl = emit_ax2(o, z, x);
            sf[static_cast<size_t>(fi)] = nid++;
            oss << "#" << sf[static_cast<size_t>(fi)] << "=PLANE('',#" << pl << ");\n";
        } else if (s.kind == BREP_VKFILLET_SURF_CYLINDER) {
            if (!norm3(a_raw, z)) return fail(err, "degenerate fillet cylinder axis");
            double avg[3] = {0.0, 0.0, 0.0};
            uint64_t cur = f.first_he;
            for (uint64_t k = 0; k < f.n_hes; k++, cur = fsh.hes[static_cast<size_t>(cur)].next) {
                const BrepVkFilletVert &v = fsh.verts[static_cast<size_t>(fsh.hes[static_cast<size_t>(cur)].v0)];
                double d[3] = {static_cast<double>(v.x)*inv - o[0],
                               static_cast<double>(v.y)*inv - o[1],
                               static_cast<double>(v.z)*inv - o[2]};
                double pr = dot3(d, z);
                for (int c = 0; c < 3; c++) avg[c] += d[c] - pr * z[c];
            }
            double opp[3] = {-avg[0], -avg[1], -avg[2]};
            ortho_x(z, opp, x);
            uint32_t pl = emit_ax2(o, z, x);
            sf[static_cast<size_t>(fi)] = nid++;
            oss << "#" << sf[static_cast<size_t>(fi)] << "=CYLINDRICAL_SURFACE('',#" << pl << ","
                << fmt_step_real_classic(static_cast<double>(s.r_maj) * inv) << ");\n";
        } else if (s.kind == BREP_VKFILLET_SURF_SPHERE) {
            double avg[3] = {0.0, 0.0, 0.0};
            uint64_t cur = f.first_he;
            for (uint64_t k = 0; k < f.n_hes && k < 3ULL; k++, cur = fsh.hes[static_cast<size_t>(cur)].next) {
                const BrepVkFilletVert &v = fsh.verts[static_cast<size_t>(fsh.hes[static_cast<size_t>(cur)].v0)];
                avg[0] += static_cast<double>(v.x)*inv - o[0];
                avg[1] += static_cast<double>(v.y)*inv - o[1];
                avg[2] += static_cast<double>(v.z)*inv - o[2];
            }
            z[0] = 0.0; z[1] = 0.0; z[2] = 1.0;
            double opp[3] = {-avg[0], -avg[1], 0.0};
            ortho_x(z, opp, x);
            uint32_t pl = emit_ax2(o, z, x);
            sf[static_cast<size_t>(fi)] = nid++;
            oss << "#" << sf[static_cast<size_t>(fi)] << "=SPHERICAL_SURFACE('',#" << pl << ","
                << fmt_step_real_classic(static_cast<double>(s.r_maj) * inv) << ");\n";
        } else {
            return fail(err, "unsupported fillet surface kind");
        }
    }
    for (uint64_t h = 0; h < fsh.cnt.n_hes; h++) {
        const BrepVkFilletHe &he = fsh.hes[static_cast<size_t>(h)];
        uint64_t e = he.edge_id;
        if (e >= ne || ec[static_cast<size_t>(e)] != 0u) continue;
        ev0[static_cast<size_t>(e)] = he.v0;
        ev1[static_cast<size_t>(e)] = he.v1;
        double p0[3] = {static_cast<double>(fsh.verts[static_cast<size_t>(he.v0)].x)*inv,
                        static_cast<double>(fsh.verts[static_cast<size_t>(he.v0)].y)*inv,
                        static_cast<double>(fsh.verts[static_cast<size_t>(he.v0)].z)*inv};
        double p1[3] = {static_cast<double>(fsh.verts[static_cast<size_t>(he.v1)].x)*inv,
                        static_cast<double>(fsh.verts[static_cast<size_t>(he.v1)].y)*inv,
                        static_cast<double>(fsh.verts[static_cast<size_t>(he.v1)].z)*inv};
        uint32_t crv = 0u;
        if (he.flags == BREP_VKFILLET_HE_LINE) {
            double d[3] = {p1[0]-p0[0], p1[1]-p0[1], p1[2]-p0[2]}, du[3];
            if (!norm3(d, du)) return fail(err, "degenerate fillet line edge");
            uint32_t lpt = emit_pt(p0), ldir = emit_dir(du), lvec = nid++;
            oss << "#" << lvec << "=VECTOR('',#" << ldir << ",1.);\n";
            crv = nid++;
            oss << "#" << crv << "=LINE('',#" << lpt << ",#" << lvec << ");\n";
        } else {
            const BrepVkFilletHe &tw = fsh.hes[static_cast<size_t>(he.twin)];
            const BrepVkFilletSurf &s0 = fsh.surfs[static_cast<size_t>(fsh.faces[static_cast<size_t>(he.face)].surf_id)];
            const BrepVkFilletSurf &s1 = fsh.surfs[static_cast<size_t>(fsh.faces[static_cast<size_t>(tw.face)].surf_id)];
            double c[3], R = 0.0;
            if (s0.kind == BREP_VKFILLET_SURF_SPHERE) {
                c[0] = static_cast<double>(s0.ox)*inv; c[1] = static_cast<double>(s0.oy)*inv;
                c[2] = static_cast<double>(s0.oz)*inv; R = static_cast<double>(s0.r_maj)*inv;
            } else if (s1.kind == BREP_VKFILLET_SURF_SPHERE) {
                c[0] = static_cast<double>(s1.ox)*inv; c[1] = static_cast<double>(s1.oy)*inv;
                c[2] = static_cast<double>(s1.oz)*inv; R = static_cast<double>(s1.r_maj)*inv;
            } else {
                const BrepVkFilletSurf &cs = (s0.kind == BREP_VKFILLET_SURF_CYLINDER) ? s0 : s1;
                double co[3] = {static_cast<double>(cs.ox)*inv, static_cast<double>(cs.oy)*inv,
                                static_cast<double>(cs.oz)*inv};
                double ca_r[3] = {static_cast<double>(cs.ax), static_cast<double>(cs.ay),
                                  static_cast<double>(cs.az)}, ca[3];
                if (!norm3(ca_r, ca)) return fail(err, "degenerate cylinder axis on arc edge");
                double dp[3] = {p0[0]-co[0], p0[1]-co[1], p0[2]-co[2]};
                double t = dot3(dp, ca);
                for (int k = 0; k < 3; k++) c[k] = co[k] + t * ca[k];
                R = static_cast<double>(cs.r_maj) * inv;
            }
            double r0[3] = {p0[0]-c[0], p0[1]-c[1], p0[2]-c[2]};
            double r1[3] = {p1[0]-c[0], p1[1]-c[1], p1[2]-c[2]};
            double xr[3], yr[3], nrm[3];
            if (!norm3(r0, xr) || !norm3(r1, yr)) return fail(err, "degenerate fillet arc radius");
            cross3(xr, yr, nrm);
            if (!norm3(nrm, nrm)) return fail(err, "degenerate fillet arc normal");
            uint32_t pl = emit_ax2(c, nrm, xr);
            crv = nid++;
            oss << "#" << crv << "=CIRCLE('',#" << pl << "," << fmt_step_real_classic(R) << ");\n";
        }
        ec[static_cast<size_t>(e)] = nid++;
        oss << "#" << ec[static_cast<size_t>(e)] << "=EDGE_CURVE('',#"
            << vp[static_cast<size_t>(ev0[static_cast<size_t>(e)])] << ",#"
            << vp[static_cast<size_t>(ev1[static_cast<size_t>(e)])] << ",#" << crv << ",.T.);\n";
    }
    for (uint64_t fi = 0; fi < nf; fi++) {
        const BrepVkFilletFace &f = fsh.faces[static_cast<size_t>(fi)];
        std::vector<uint32_t> oe(static_cast<size_t>(f.n_hes));
        uint64_t cur = f.first_he;
        for (uint64_t k = 0; k < f.n_hes; k++, cur = fsh.hes[static_cast<size_t>(cur)].next) {
            const BrepVkFilletHe &he = fsh.hes[static_cast<size_t>(cur)];
            bool same = (he.v0 == ev0[static_cast<size_t>(he.edge_id)]
                      && he.v1 == ev1[static_cast<size_t>(he.edge_id)]);
            oe[static_cast<size_t>(k)] = nid++;
            oss << "#" << oe[static_cast<size_t>(k)] << "=ORIENTED_EDGE('',*,*,#"
                << ec[static_cast<size_t>(he.edge_id)] << "," << (same ? ".T." : ".F.") << ");\n";
        }
        uint32_t el = nid++;
        oss << "#" << el << "=EDGE_LOOP('',(";
        for (size_t k = 0; k < oe.size(); k++) oss << (k ? "," : "") << "#" << oe[k];
        oss << "));\n";
        uint32_t fb = nid++;
        oss << "#" << fb << "=FACE_OUTER_BOUND('',#" << el << ",.T.);\n";
        af[static_cast<size_t>(fi)] = nid++;
        oss << "#" << af[static_cast<size_t>(fi)] << "=ADVANCED_FACE('',(#" << fb << "),#"
            << sf[static_cast<size_t>(fi)] << ",.T.);\n";
    }
    uint32_t cs = nid++;
    oss << "#" << cs << "=CLOSED_SHELL('',(";
    for (uint64_t fi = 0; fi < nf; fi++) oss << (fi ? "," : "") << "#" << af[static_cast<size_t>(fi)];
    oss << "));\n";
    uint32_t msb = nid++;
    oss << "#" << msb << "=MANIFOLD_SOLID_BREP('FilletedBox',#" << cs << ");\n";
    uint32_t absr = nid++;
    oss << "#" << absr << "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17,#" << msb << "),#13);\n";
    uint32_t sdr = nid++;
    oss << "#" << sdr << "=SHAPE_DEFINITION_REPRESENTATION(#8,#" << absr << ");\n";
    uint8_t ftr[64]{};
    count_x64();
    uint64_t flen = leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL);
    if (flen == BREP_STEP_OVF || flen > sizeof(ftr)) return fail(err, "fillet STEP footer emit failed");
    oss.write(reinterpret_cast<const char *>(ftr), static_cast<std::streamsize>(flen));
    const std::string text = oss.str();
    out_bytes.assign(text.begin(), text.end());
    uint64_t v_err = 999ULL;
    return verify_step_bytes_strict(out_bytes.data(), out_bytes.size(), v_err, err);
}

inline bool export_fillet_step_file(const StrictFilletShell &fsh,
                                    const std::filesystem::path &path,
                                    uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_fillet_step_bytes(fsh, step_flags, bytes, err)
        && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

/* ============================================================================
 * 9. Verified Exact 2D Analytical HLR (`VKernelHlr`) + Locale-Immune SVG/DXF
 * ============================================================================ */

struct HlrSeg2D {
    double   x0 = 0.0, y0 = 0.0, x1 = 0.0, y1 = 0.0;
    bool     visible = true;
    uint64_t edge_kind = 0, occluder_id = BREP_VKHLR_NO_OCCLUDER, src_edge_id = 0;
};

struct HlrResult {
    BrepVkHlrCamera       cam{};
    double                coord_scale = 1.0;
    uint64_t              n_front_tris = 0, n_proj_edges = 0, n_segs = 0, n_visible = 0, n_hidden = 0;
    std::vector<HlrSeg2D> segs;
};

inline bool snap_hlr_camera(const double u_in[3], const double v_in[3], const double d_in[3],
                            BrepVkHlrCamera &out_cam, std::string &err,
                            int64_t preferred_max_s = BREP_VKHLR_COORD_BOUND) {
    auto dot3 = [](const double a[3], const double b[3]) {
        return a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
    };
    for (int k = 0; k < 3; k++) {
        if (!std::isfinite(u_in[k]) || !std::isfinite(v_in[k]) || !std::isfinite(d_in[k])) {
            return fail(err, "non-finite HLR camera basis");
        }
    }
    double uu = dot3(u_in, u_in), vv = dot3(v_in, v_in), dd = dot3(d_in, d_in);
    double uv = dot3(u_in, v_in), ud = dot3(u_in, d_in), vd = dot3(v_in, d_in);
    double det = u_in[0]*(v_in[1]*d_in[2] - v_in[2]*d_in[1])
               - u_in[1]*(v_in[0]*d_in[2] - v_in[2]*d_in[0])
               + u_in[2]*(v_in[0]*d_in[1] - v_in[1]*d_in[0]);
    if (std::fabs(uu - 1.0) > 1e-3 || std::fabs(vv - 1.0) > 1e-3 || std::fabs(dd - 1.0) > 1e-3
        || std::fabs(uv) > 1e-3 || std::fabs(ud) > 1e-3 || std::fabs(vd) > 1e-3 || det < 0.99) {
        return fail(err, "HLR camera basis is non-orthogonal or left-handed");
    }
    const double *cols[3] = {u_in, v_in, d_in};
    int perm[3][3] = {};
    bool is_perm = true;
    for (int c = 0; c < 3 && is_perm; c++) {
        int nz = 0;
        for (int r = 0; r < 3; r++) {
            if (std::fabs(cols[c][r]) < 1e-9) perm[r][c] = 0;
            else if (std::fabs(std::fabs(cols[c][r]) - 1.0) < 1e-9) {
                perm[r][c] = (cols[c][r] > 0.0) ? 1 : -1;
                nz++;
            } else { is_perm = false; break; }
        }
        if (nz != 1) is_perm = false;
    }
    if (is_perm) {
        out_cam = {0, 0, 0, perm[0][0], perm[1][0], perm[2][0],
                   perm[0][1], perm[1][1], perm[2][1],
                   perm[0][2], perm[1][2], perm[2][2], 1, 0, 0, 0};
        count_x64();
        if (leanqbe_brep_vkhlr_check_camera(&out_cam) == BREP_VKHLR_OK) return true;
    }

    double R[3][3] = {
        {u_in[0], v_in[0], d_in[0]},
        {u_in[1], v_in[1], d_in[1]},
        {u_in[2], v_in[2], d_in[2]}
    };
    double tr = R[0][0] + R[1][1] + R[2][2];
    double qw = 1.0, qx = 0.0, qy = 0.0, qz = 0.0;
    if (tr > 0.0) {
        double S = std::sqrt(tr + 1.0) * 2.0;
        qw = 0.25 * S; qx = (R[2][1] - R[1][2]) / S; qy = (R[0][2] - R[2][0]) / S; qz = (R[1][0] - R[0][1]) / S;
    } else if (R[0][0] > R[1][1] && R[0][0] > R[2][2]) {
        double S = std::sqrt(1.0 + R[0][0] - R[1][1] - R[2][2]) * 2.0;
        qw = (R[2][1] - R[1][2]) / S; qx = 0.25 * S; qy = (R[0][1] + R[1][0]) / S; qz = (R[0][2] + R[2][0]) / S;
    } else if (R[1][1] > R[2][2]) {
        double S = std::sqrt(1.0 + R[1][1] - R[0][0] - R[2][2]) * 2.0;
        qw = (R[0][2] - R[2][0]) / S; qx = (R[0][1] + R[1][0]) / S; qy = 0.25 * S; qz = (R[1][2] + R[2][1]) / S;
    } else {
        double S = std::sqrt(1.0 + R[2][2] - R[0][0] - R[1][1]) * 2.0;
        qw = (R[1][0] - R[0][1]) / S; qx = (R[0][2] + R[2][0]) / S; qy = (R[1][2] + R[2][1]) / S; qz = 0.25 * S;
    }
    double ql = std::sqrt(qw*qw + qx*qx + qy*qy + qz*qz);
    if (!(ql > 1e-12)) return fail(err, "degenerate HLR camera quaternion");
    qw /= ql; qx /= ql; qy /= ql; qz /= ql;

    bool found = false;
    BrepVkHlrCamera best_cam{};
    int best_tier = 99;
    int64_t best_s = INT64_MAX;
    double best_ang = 1e30;
    auto tier_of = [preferred_max_s](int64_t s, double ang) -> int {
        if (s <= preferred_max_s && ang <= 2e-3) return 0;
        if (s <= preferred_max_s && ang <= 1e-2) return 1;
        if (ang <= 2e-3) return 2;
        return 3;
    };
    for (int sc = 1; sc <= static_cast<int>(BREP_XFORM_QUAT_BOUND); sc++) {
        int64_t iw = static_cast<int64_t>(std::llround(qw * sc));
        int64_t ix = static_cast<int64_t>(std::llround(qx * sc));
        int64_t iy = static_cast<int64_t>(std::llround(qy * sc));
        int64_t iz = static_cast<int64_t>(std::llround(qz * sc));
        if ((iw | ix | iy | iz) == 0) continue;
        gcd_reduce4(iw, ix, iy, iz);
        if (std::max({uabs_i64(iw), uabs_i64(ix), uabs_i64(iy), uabs_i64(iz)})
            > static_cast<uint64_t>(BREP_XFORM_QUAT_BOUND)) continue;
        double nrm = std::sqrt(static_cast<double>(iw)*iw + static_cast<double>(ix)*ix
                             + static_cast<double>(iy)*iy + static_cast<double>(iz)*iz);
        double dp = std::clamp(std::fabs((qw*iw + qx*ix + qy*iy + qz*iz) / nrm), 0.0, 1.0);
        double ang = 2.0 * std::acos(dp);
        if (ang > 1e-2) continue;
        BrepXformMat3 qm{};
        count_x64();
        if (leanqbe_brep_xform_make_cayley_quat(iw, ix, iy, iz, &qm) != BREP_OK) continue;
        int64_t ux = qm.m[0], uy = qm.m[3], uz = qm.m[6];
        int64_t vx = qm.m[1], vy = qm.m[4], vz = qm.m[7];
        int64_t dx = qm.m[2], dy = qm.m[5], dz = qm.m[8], s = qm.s;
        uint64_t g = gcd_u64(static_cast<uint64_t>(s),
                             gcd_u64(gcd_u64(uabs_i64(ux), uabs_i64(uy)), uabs_i64(uz)));
        g = gcd_u64(g, gcd_u64(gcd_u64(uabs_i64(vx), uabs_i64(vy)), uabs_i64(vz)));
        g = gcd_u64(g, gcd_u64(gcd_u64(uabs_i64(dx), uabs_i64(dy)), uabs_i64(dz)));
        if (g > 1ULL) {
            ux /= static_cast<int64_t>(g); uy /= static_cast<int64_t>(g); uz /= static_cast<int64_t>(g);
            vx /= static_cast<int64_t>(g); vy /= static_cast<int64_t>(g); vz /= static_cast<int64_t>(g);
            dx /= static_cast<int64_t>(g); dy /= static_cast<int64_t>(g); dz /= static_cast<int64_t>(g);
            s  /= static_cast<int64_t>(g);
        }
        BrepVkHlrCamera cand{0, 0, 0, ux, uy, uz, vx, vy, vz, dx, dy, dz, s, 0, 0, 0};
        count_x64();
        if (leanqbe_brep_vkhlr_check_camera(&cand) != BREP_VKHLR_OK) continue;
        int t = tier_of(s, ang);
        bool better = !found || (t < best_tier)
            || (t == best_tier && ((t == 0 || t == 2) ? (s < best_s || (s == best_s && ang < best_ang))
                                                      : (ang < best_ang - 1e-12
                                                         || (std::fabs(ang - best_ang) <= 1e-12 && s < best_s))));
        if (better) { found = true; best_cam = cand; best_tier = t; best_s = s; best_ang = ang; }
        if (best_tier == 0 && best_ang < 1e-9 && best_s <= 16) break;
    }
    if (!found) return fail(err, "HLR camera quaternion cannot be snapped to verified SO(3) integer frame");
    out_cam = best_cam;
    return true;
}

inline bool run_hlr_scene(const BrepVkHlrCamera &cam,
                          const std::vector<BrepVkHlrTri3> &tris,
                          const std::vector<BrepVkHlrPolyEdge> &edges,
                          double coord_scale, bool include_creases, bool include_hidden,
                          HlrResult &out, std::string &err) {
    if (!(coord_scale > 0.0) || !std::isfinite(coord_scale)) {
        return fail(err, "invalid HLR coord_scale");
    }
    count_x64();
    if (leanqbe_brep_vkhlr_check_camera(&cam) != BREP_VKHLR_OK) {
        return fail(err, "VKernelHlr check_camera rejected camera frame");
    }
    if (tris.empty() || edges.empty()) return fail(err, "empty HLR scene");

    size_t tcap = std::max<size_t>(tris.size(), 32);
    size_t ecap = std::max<size_t>(edges.size(), 32);
    size_t spcap = 256;
    size_t sgcap = std::max<size_t>(edges.size() * 8, 256);
    BrepVkHlrSceneIn sc{tris.data(), tris.size(), edges.data(), edges.size(),
                        include_creases ? 1ULL : 0ULL, include_hidden ? 1ULL : 0ULL, 0ULL, 0ULL};
    for (int att = 0; att < 8; att++, spcap *= 2, sgcap *= 2) {
        std::vector<BrepVkHlrProjTri>    ptris(tcap);
        std::vector<BrepVkHlrProjEdge>   pedges(ecap);
        std::vector<BrepVkHlrSplitParam> splits(spcap);
        std::vector<BrepVkHlrOutSeg>     osegs(sgcap);
        BrepVkHlrWorkspace ws{};
        ws.proj_tris = ptris.data(); ws.cap_tris = tcap;
        ws.edge_buf  = {pedges.data(), ecap, 0ULL, 0ULL};
        ws.splits    = splits.data(); ws.cap_splits = spcap;
        BrepVkHlrOutBuf ob{osegs.data(), sgcap, 0ULL, 0ULL};
        count_x64();
        uint64_t rc = leanqbe_brep_vkhlr_run_hlr(&cam, &sc, &ws, &ob);
        if (rc == BREP_VKHLR_OK) {
            out = {};
            out.cam = cam; out.coord_scale = coord_scale;
            out.n_front_tris = ws.n_front_tris; out.n_proj_edges = ws.edge_buf.count;
            out.n_segs = ob.n_segs; out.n_visible = ob.n_visible;
            out.n_hidden = ob.n_segs - ob.n_visible;
            out.segs.reserve(static_cast<size_t>(ob.n_segs));
            const double inv_s = 1.0 / (static_cast<double>(cam.s) * coord_scale);
            for (uint64_t i = 0; i < ob.n_segs; i++) {
                const BrepVkHlrOutSeg &s = osegs[static_cast<size_t>(i)];
                double t0 = static_cast<double>(s.p0) / static_cast<double>(s.q0);
                double t1 = static_cast<double>(s.p1) / static_cast<double>(s.q1);
                double x0 = (static_cast<double>(s.u0) + (static_cast<double>(s.u1) - static_cast<double>(s.u0)) * t0) * inv_s;
                double y0 = (static_cast<double>(s.v0) + (static_cast<double>(s.v1) - static_cast<double>(s.v0)) * t0) * inv_s;
                double x1 = (static_cast<double>(s.u0) + (static_cast<double>(s.u1) - static_cast<double>(s.u0)) * t1) * inv_s;
                double y1 = (static_cast<double>(s.v0) + (static_cast<double>(s.v1) - static_cast<double>(s.v0)) * t1) * inv_s;
                out.segs.push_back({x0, y0, x1, y1, s.vis_flag == BREP_VKHLR_VIS_VISIBLE,
                                    s.edge_kind, s.occluder_id, s.src_edge_id});
            }
            return true;
        }
        if (rc != BREP_VKHLR_ERR_CAPACITY) {
            return fail(err, "VKernelHlr run_hlr failed (rc=" + std::to_string(rc) + ")");
        }
    }
    return fail(err, "VKernelHlr workspace capacity exhausted");
}

inline bool run_hlr_poly_shell(const StrictPolyShell &sh, const double origin_mm[3],
                               const double u[3], const double v[3], const double d[3],
                               bool include_creases, bool include_hidden,
                               HlrResult &out, std::string &err) {
    if (!check_shell_wf(sh)) return fail(err, "invalid shell in HLR");
    for (int k = 0; k < 3; k++) {
        if (!std::isfinite(origin_mm[k])) return fail(err, "non-finite HLR origin");
    }
    static constexpr int kU[6] = {0, 1, 2, 0, 1, 2};
    static constexpr int kV[6] = {1, 0, 0, 2, 2, 1};
    double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
    for (uint64_t i = 0; i < sh.hdr.n_verts; i++) {
        double vx, vy, vz;
        vert_to_double(sh, i, vx, vy, vz);
        bmin[0] = std::min(bmin[0], vx); bmax[0] = std::max(bmax[0], vx);
        bmin[1] = std::min(bmin[1], vy); bmax[1] = std::max(bmax[1], vy);
        bmin[2] = std::min(bmin[2], vz); bmax[2] = std::max(bmax[2], vz);
    }
    /* Center internal quantization around shell bbox midpoint when closer than origin_mm
     * so far-offset solids (e.g. [10000..10020]^3) retain high resolution without overflow. */
    auto calc_max_norm = [&](const double ref[3]) -> double {
        double mn = 1.0;
        for (uint64_t i = 0; i < sh.hdr.n_verts; i++) {
            double vx, vy, vz;
            vert_to_double(sh, i, vx, vy, vz);
            double dx = vx - ref[0], dy = vy - ref[1], dz = vz - ref[2];
            mn = std::max(mn, std::sqrt(dx*dx + dy*dy + dz*dz));
        }
        return mn;
    };
    double mid_mm[3] = {std::round(0.5 * (bmin[0] + bmax[0])),
                        std::round(0.5 * (bmin[1] + bmax[1])),
                        std::round(0.5 * (bmin[2] + bmax[2]))};
    double center_mm[3] = {origin_mm[0], origin_mm[1], origin_mm[2]};
    double max_norm = calc_max_norm(origin_mm);
    double max_norm_mid = calc_max_norm(mid_mm);
    if (max_norm_mid < max_norm) {
        center_mm[0] = mid_mm[0]; center_mm[1] = mid_mm[1]; center_mm[2] = mid_mm[2];
        max_norm = max_norm_mid;
    }
    int64_t pref_max_s = static_cast<int64_t>(std::clamp(
        std::floor(230000.0 / std::max(1.0, max_norm)),
        1.0, static_cast<double>(BREP_VKHLR_COORD_BOUND)));
    BrepVkHlrCamera cam{};
    if (!snap_hlr_camera(u, v, d, cam, err, pref_max_s)) return false;
    /* Reserve rounding margin against BREP_VKHLR_COORD_BOUND (2^18 = 262144). */
    const double max_scale = 240000.0 / std::max(1.0, max_norm * static_cast<double>(cam.s));
    if (!(max_scale > 1e-6) || !std::isfinite(max_scale)) {
        return fail(err, "HLR scene scale exceeds exact coordinate bound");
    }
    double coord_scale = (max_scale >= 100.0) ? 100.0
                       : (max_scale >= 10.0)  ? 10.0
                       : (max_scale >= 1.0)   ? std::floor(max_scale) : max_scale;

    std::vector<int64_t> qx(static_cast<size_t>(sh.hdr.n_verts));
    std::vector<int64_t> qy(static_cast<size_t>(sh.hdr.n_verts));
    std::vector<int64_t> qz(static_cast<size_t>(sh.hdr.n_verts));
    for (uint64_t i = 0; i < sh.hdr.n_verts; i++) {
        double vx, vy, vz;
        vert_to_double(sh, i, vx, vy, vz);
        double rx = (vx - center_mm[0]) * coord_scale;
        double ry = (vy - center_mm[1]) * coord_scale;
        double rz = (vz - center_mm[2]) * coord_scale;
        if (!std::isfinite(rx) || !std::isfinite(ry) || !std::isfinite(rz)) {
            return fail(err, "non-finite quantized HLR vertex");
        }
        int64_t ix = static_cast<int64_t>(std::llround(rx));
        int64_t iy = static_cast<int64_t>(std::llround(ry));
        int64_t iz = static_cast<int64_t>(std::llround(rz));
        if (uabs_i64(ix) > BREP_VKHLR_COORD_BOUND_U
            || uabs_i64(iy) > BREP_VKHLR_COORD_BOUND_U
            || uabs_i64(iz) > BREP_VKHLR_COORD_BOUND_U) {
            return fail(err, "quantized HLR vertex exceeds 2^18 bound");
        }
        qx[static_cast<size_t>(i)] = ix;
        qy[static_cast<size_t>(i)] = iy;
        qz[static_cast<size_t>(i)] = iz;
    }
    std::vector<int64_t> fnx(static_cast<size_t>(sh.hdr.n_faces));
    std::vector<int64_t> fny(static_cast<size_t>(sh.hdr.n_faces));
    std::vector<int64_t> fnz(static_cast<size_t>(sh.hdr.n_faces));
    std::vector<BrepVkHlrTri3> tris;
    std::vector<BrepVkHlrPolyEdge> edges;
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        const VkPolySurf &sf = sh.surfs[static_cast<size_t>(sh.faces[static_cast<size_t>(f)].surf_id)];
        int64_t pa = sf.p0, pb = sf.p1, pc = sf.p2;
        if (sf.orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
        uint64_t g = gcd_u64(gcd_u64(uabs_i64(pa), uabs_i64(pb)), uabs_i64(pc));
        if (!g) return fail(err, "degenerate normal in HLR");
        pa /= static_cast<int64_t>(g); pb /= static_cast<int64_t>(g); pc /= static_cast<int64_t>(g);
        fnx[static_cast<size_t>(f)] = pa; fny[static_cast<size_t>(f)] = pb; fnz[static_cast<size_t>(f)] = pc;

        uint64_t proj = dominant_proj_for_normal(pa, pb, pc);
        std::vector<uint64_t> vids;
        std::vector<VkPolyLoop2> lps2;
        for (uint64_t lk = 0; lk < sh.faces[static_cast<size_t>(f)].n_loops; lk++) {
            const VkPolyLoop &lp = sh.loops[static_cast<size_t>(sh.faces[static_cast<size_t>(f)].first_loop + lk)];
            lps2.push_back({vids.size(), lp.n_hes});
            for (uint64_t hk = 0, cur = lp.first_he; hk < lp.n_hes;
                 hk++, cur = sh.hes[static_cast<size_t>(cur)].next) {
                vids.push_back(sh.hes[static_cast<size_t>(cur)].v0);
            }
        }
        double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
        std::vector<std::pair<double, double>> uv(vids.size());
        for (size_t i = 0; i < vids.size(); i++) {
            double c[3];
            vert_to_double(sh, vids[i], c[0], c[1], c[2]);
            double uu = c[kU[proj]], vv = c[kV[proj]];
            uv[i] = {uu, vv};
            umin = std::min(umin, uu); umax = std::max(umax, uu);
            vmin = std::min(vmin, vv); vmax = std::max(vmax, vv);
        }
        double sc = 131072.0 / std::max({umax - umin, vmax - vmin, 1e-9});
        double uc = 0.5 * (umin + umax), vc = 0.5 * (vmin + vmax);
        std::vector<VkPolyPt2> pts2(vids.size());
        for (size_t i = 0; i < vids.size(); i++) {
            pts2[i] = {static_cast<int64_t>(std::llround((uv[i].first - uc) * sc)),
                       static_cast<int64_t>(std::llround((uv[i].second - vc) * sc))};
        }
        std::vector<VkPolyTri2> ftris;
        int64_t a2 = 0;
        if (!earclip_face_2d(pts2, lps2, ftris, a2)) {
            return fail(err, "earclip_face_2d failed in HLR");
        }
        for (const auto &t : ftris) {
            size_t i0 = static_cast<size_t>(vids[static_cast<size_t>(t.i0)]);
            size_t i1 = static_cast<size_t>(vids[static_cast<size_t>(t.i1)]);
            size_t i2 = static_cast<size_t>(vids[static_cast<size_t>(t.i2)]);
            __int128 e1x = qx[i1] - qx[i0], e1y = qy[i1] - qy[i0], e1z = qz[i1] - qz[i0];
            __int128 e2x = qx[i2] - qx[i0], e2y = qy[i2] - qy[i0], e2z = qz[i2] - qz[i0];
            __int128 cx = e1y * e2z - e1z * e2y, cy = e1z * e2x - e1x * e2z, cz = e1x * e2y - e1y * e2x;
            __int128 dot = cx * pa + cy * pb + cz * pc;
            if (dot == 0) continue;
            if (dot < 0) std::swap(i1, i2);
            tris.push_back({qx[i0], qy[i0], qz[i0], qx[i1], qy[i1], qz[i1],
                            qx[i2], qy[i2], qz[i2], f + 1ULL, 0ULL, 0ULL});
        }
    }
    for (uint64_t h = 0; h < sh.hdr.n_hes; h++) {
        uint64_t tw = sh.hes[static_cast<size_t>(h)].twin;
        if (h < tw) {
            size_t v0 = static_cast<size_t>(sh.hes[static_cast<size_t>(h)].v0);
            size_t v1 = static_cast<size_t>(sh.hes[static_cast<size_t>(h)].v1);
            size_t fl = static_cast<size_t>(sh.loops[static_cast<size_t>(sh.hes[static_cast<size_t>(h)].loop_id)].face_id);
            size_t fr = static_cast<size_t>(sh.loops[static_cast<size_t>(sh.hes[static_cast<size_t>(tw)].loop_id)].face_id);
            edges.push_back({qx[v0], qy[v0], qz[v0], qx[v1], qy[v1], qz[v1],
                             fnx[fl], fny[fl], fnz[fl], fnx[fr], fny[fr], fnz[fr]});
        }
    }
    if (!run_hlr_scene(cam, tris, edges, coord_scale, include_creases, include_hidden, out, err)) {
        return false;
    }
    const double dcx = center_mm[0] - origin_mm[0];
    const double dcy = center_mm[1] - origin_mm[1];
    const double dcz = center_mm[2] - origin_mm[2];
    if (std::fabs(dcx) + std::fabs(dcy) + std::fabs(dcz) > 1e-12) {
        const double inv_cs = 1.0 / static_cast<double>(cam.s);
        const double du = (static_cast<double>(cam.ux)*dcx + static_cast<double>(cam.uy)*dcy + static_cast<double>(cam.uz)*dcz) * inv_cs;
        const double dv = (static_cast<double>(cam.vx)*dcx + static_cast<double>(cam.vy)*dcy + static_cast<double>(cam.vz)*dcz) * inv_cs;
        for (auto &seg : out.segs) {
            seg.x0 += du; seg.y0 += dv; seg.x1 += du; seg.y1 += dv;
        }
    }
    return true;
}

inline bool export_hlr_svg(const HlrResult &res, const std::filesystem::path &path,
                           std::string &err) {
    if (res.segs.empty()) return fail(err, "cannot export empty HLR SVG");
    double xmin = 1e30, ymin = 1e30, xmax = -1e30, ymax = -1e30;
    for (const auto &s : res.segs) {
        xmin = std::min({xmin, s.x0, s.x1}); xmax = std::max({xmax, s.x0, s.x1});
        ymin = std::min({ymin, s.y0, s.y1}); ymax = std::max({ymax, s.y0, s.y1});
    }
    double w = std::max(0.0, xmax - xmin), h = std::max(0.0, ymax - ymin);
    double pad = 0.08 * std::max({1.0, w, h}), sw = 0.004 * std::max({1.0, w, h});
    std::ostringstream oss;
    oss.imbue(std::locale::classic());
    oss << std::fixed << std::setprecision(6);
    oss << "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n";
    oss << "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"" << (xmin - pad) << " " << (-pad)
        << " " << (w + 2.0 * pad) << " " << (h + 2.0 * pad) << "\">\n";
    oss << "  <g id=\"hidden\" fill=\"none\" stroke=\"#888888\" stroke-width=\"" << (0.7 * sw)
        << "\" stroke-dasharray=\"" << (3.0 * sw) << "," << (2.0 * sw) << "\">\n";
    for (const auto &s : res.segs) {
        if (!s.visible && std::hypot(s.x1 - s.x0, s.y1 - s.y0) > 1e-9) {
            oss << "    <line x1=\"" << s.x0 << "\" y1=\"" << (ymax - s.y0)
                << "\" x2=\"" << s.x1 << "\" y2=\"" << (ymax - s.y1) << "\" />\n";
        }
    }
    oss << "  </g>\n  <g id=\"visible\" fill=\"none\" stroke=\"#000000\" stroke-width=\"" << sw << "\">\n";
    for (const auto &s : res.segs) {
        if (s.visible && std::hypot(s.x1 - s.x0, s.y1 - s.y0) > 1e-9) {
            oss << "    <line x1=\"" << s.x0 << "\" y1=\"" << (ymax - s.y0)
                << "\" x2=\"" << s.x1 << "\" y2=\"" << (ymax - s.y1) << "\" />\n";
        }
    }
    oss << "  </g>\n</svg>\n";
    const std::string text = oss.str();
    return write_bytes_atomic(path, reinterpret_cast<const uint8_t *>(text.data()), text.size(), err);
}

} // namespace slvs_vkstrict

#endif /* SOLVESPACE_VKERNEL_STRICT_HLR_FILLET_HPP */
