/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage V5c Strict Verified-Only Host Extensions (`vkernel_strict_v5c_host.hpp`):
 * Drives live kernel-verified `NativeBRepVKernelAlg` (24 syms),
 * `NativeBRepVKernelFillet` (12 syms), and `NativeBRepVKernelHlr` (17 syms)
 * (ZERO OCCT, ZERO `brep_hlr.c`, ZERO `brep_minkowski.c`, ZERO `brep_freeform.c`).
 */
#pragma once

namespace dune3d::vkstrict {

/* ============================================================================
 * 7. Stage V5c Verified NativeBRepVKernelAlg Cyclotomic Q(cos 2pi/n) Polar Frames
 * ============================================================================ */

struct CyclotomicTrig {
    uint64_t n = 0;
    uint64_t minpoly_deg = 0;
    double   cos_lo = 0.0, cos_hi = 0.0;
    double   sin_lo = 0.0, sin_hi = 0.0;
    double   cos_val = 1.0, sin_val = 0.0;
};

inline double vkalg_num_to_double(const BrepVkAlgArena &a, const BrepVkAlgNum &n) {
    double acc = 0.0, base = 1.0;
    for (uint64_t i = 0; i < n.len; i++) {
        acc += (double)a.limbs[n.off + i] * base;
        base *= 4294967296.0;
    }
    return n.neg ? -acc : acc;
}
inline double vkalg_rat_to_double(const BrepVkAlgArena &a, const BrepVkAlgRat &r) {
    return vkalg_num_to_double(a, r.num) / vkalg_num_to_double(a, r.den);
}

/* Computes exact Sturm-certified & bisection-refined (cos(2pi/n), sin(2pi/n)) for 3 <= n <= 32
 * via live verified `leanqbe_brep_vkalg_cyclotomic_cos_minpoly` + `algreal_refine` (ZERO std::cos/sin!). */
inline bool compute_cyclotomic_trig(uint64_t n, CyclotomicTrig &out, std::string &err) {
    if (n < 3ULL || n > BREP_VKALG_MAX_CYC_N) return fail(err, "cyclotomic fold n outside [3, 32]");
    size_t lcap = 131072;
    for (int att = 0; att < 3; att++, lcap *= 4) {
        std::vector<uint64_t> limbs(lcap, 0ULL);
        std::vector<BrepVkAlgNum> scr_nums(4096);
        BrepVkAlgNum tmp[16]{};
        BrepVkAlgPoly1 scr_polys[32]{};
        BrepVkAlgPoly2 scr_bivs[8]{};
        BrepVkAlgRat   scr_rats[16]{};
        BrepVkAlgArena   arena{limbs.data(), 0ULL, lcap, tmp};
        BrepVkAlgScratch scr{scr_nums.data(), scr_nums.size(), scr_polys, 32ULL, scr_bivs, 8ULL, scr_rats, 16ULL};
        BrepVkAlgNum pbuf[33]{};
        BrepVkAlgCycloFrame fr{};
        fr.psi_2cos.c = pbuf; fr.psi_2cos.cap = 33ULL;

        count_x64();
        uint64_t rc = leanqbe_brep_vkalg_cyclotomic_cos_minpoly(&arena, n, &fr, &scr);
        if (rc == BREP_ERR_CAPACITY) continue;
        if (rc != BREP_OK || fr.psi_2cos.len < 2ULL)
            return fail(err, "VKernelAlg cyclotomic_cos_minpoly failed (rc=" + std::to_string(rc) + ")");

        BrepVkAlgReal alg_2cos{};
        alg_2cos.poly = fr.psi_2cos;
        count_x64(2ULL);
        uint64_t rc_l = leanqbe_brep_vkalg_bi_add_sub(&arena, &fr.cos_lo.num, &fr.cos_lo.num, 0ULL, &alg_2cos.lo.num);
        alg_2cos.lo.den = fr.cos_lo.den;
        uint64_t rc_h = leanqbe_brep_vkalg_bi_add_sub(&arena, &fr.cos_hi.num, &fr.cos_hi.num, 0ULL, &alg_2cos.hi.num);
        alg_2cos.hi.den = fr.cos_hi.den;
        if (rc_l == BREP_ERR_CAPACITY || rc_h == BREP_ERR_CAPACITY) continue;
        if (rc_l != BREP_OK || rc_h != BREP_OK) return fail(err, "VKernelAlg bi_add_sub failed");

        count_x64();
        uint64_t rc_r = leanqbe_brep_vkalg_algreal_refine(&arena, &alg_2cos, 20ULL, &scr);
        if (rc_r == BREP_ERR_CAPACITY) continue;
        if (rc_r != BREP_OK) return fail(err, "VKernelAlg algreal_refine failed (rc=" + std::to_string(rc_r) + ")");

        double clo = 0.5 * vkalg_rat_to_double(arena, alg_2cos.lo);
        double chi = 0.5 * vkalg_rat_to_double(arena, alg_2cos.hi);
        double slo = vkalg_rat_to_double(arena, fr.sin_lo);
        double shi = vkalg_rat_to_double(arena, fr.sin_hi);
        if (!std::isfinite(clo) || !std::isfinite(chi) || !std::isfinite(slo) || !std::isfinite(shi)
            || clo > chi + 1e-12 || (chi - clo) > 1e-8)
            return fail(err, "VKernelAlg refined cyclotomic bracket invalid");

        double cval = std::clamp(0.5 * (clo + chi), -1.0, 1.0);
        double sval = std::sqrt(std::max(0.0, 1.0 - cval * cval));
        if (sval < slo - 1e-8 || sval > shi + 1e-8)
            return fail(err, "VKernelAlg sin(2pi/n) inconsistent with Sturm-certified bracket");
        double c2_max = std::max(clo * clo, chi * chi);
        double c2_min = (clo <= 0.0 && chi >= 0.0) ? 0.0 : std::min(clo * clo, chi * chi);
        double r_slo = std::max(slo, std::sqrt(std::max(0.0, 1.0 - c2_max)));
        double r_shi = std::min(shi, std::sqrt(std::max(0.0, 1.0 - c2_min)));
        out = {n, fr.psi_2cos.len - 1ULL, clo, chi, r_slo, std::max(r_slo, r_shi), cval, sval};
        return true;
    }
    return fail(err, "VKernelAlg cyclotomic arena exhausted");
}

/* Exact Cayley Z-rotation matrix from verified (cos, sin) pair (ZERO std::cos/sin/tan!). */
inline bool build_cayley_rot_z_from_cs(double c_in, double s_in, int64_t cx, int64_t cy, int64_t cz,
                                       BrepXformMat3 &mat, std::string &err) {
    if (!std::isfinite(c_in) || !std::isfinite(s_in)) return fail(err, "non-finite (cos, sin)");
    if (std::abs(c_in - 1.0) < 1e-9 && std::abs(s_in) < 1e-9) {
        count_x64();
        return (leanqbe_brep_xform_make_cayley_rot_z(0, 1, cx, cy, cz, &mat) == BREP_OK)
             ? true : fail(err, "identity Cayley rot_z failed");
    }
    if (1.0 + c_in <= 1e-9) {
        int64_t tx = 2LL * cx, ty = 2LL * cy;
        if (uabs_i64(tx) > (uint64_t)BREP_XFORM_COORD_BOUND || uabs_i64(ty) > (uint64_t)BREP_XFORM_COORD_BOUND)
            return fail(err, "180-deg polar translation exceeds 2^18 bound");
        mat = {{-1, 0, 0, 0, -1, 0, 0, 0, 1}, 1, tx, ty, 0, 1, 0, 0};
        int64_t ds = 0; count_x64();
        return (leanqbe_brep_xform_check_ortho_mat(&mat, &ds) == BREP_OK && ds == 1)
             ? true : fail(err, "180-deg polar ortho check failed");
    }
    double t = s_in / (1.0 + c_in);
    bool found = false;
    int64_t best_p = 0, best_q = 1, best_s = INT64_MAX;
    double best_ang = 1e30;
    for (int64_t q = 1; q <= BREP_XFORM_CAYLEY_BOUND; q++) {
        double pf = t * (double)q;
        if (std::abs(pf) > (double)BREP_XFORM_CAYLEY_BOUND) continue;
        int64_t p = (int64_t)std::llround(pf);
        if (uabs_i64(p) > (uint64_t)BREP_XFORM_CAYLEY_BOUND) continue;
        uint64_t g = gcd_u64(uabs_i64(p), (uint64_t)q);
        int64_t rp = p / (int64_t)g, rq = q / (int64_t)g;
        int64_t s = rp * rp + rq * rq;
        double cpq = (double)(rq * rq - rp * rp) / (double)s;
        double spq = (double)(2LL * rp * rq) / (double)s;
        double ang = std::hypot(c_in - cpq, s_in - spq);
        if (ang <= 1e-3) {
            if (!found || s < best_s || (s == best_s && ang < best_ang)) {
                BrepXformMat3 cand{}; count_x64();
                if (leanqbe_brep_xform_make_cayley_rot_z(rp, rq, cx, cy, cz, &cand) == BREP_OK) {
                    found = true; best_p = rp; best_q = rq; best_s = s; best_ang = ang; mat = cand;
                    if (s <= 512 && ang <= 5e-4) break;
                }
            }
        }
    }
    if (!found || best_ang > 1e-3)
        return fail(err, "cyclotomic Cayley Z-rotation cannot meet 1e-3 rad tolerance within bound");
    (void)best_p; (void)best_q;
    return true;
}

/* ============================================================================
 * 8. Stage V5c Verified NativeBRepVKernelFillet Analytic Box Fillets & Rounding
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
    BrepVkFilletShellBufs const_bufs() const { return const_cast<StrictFilletShell *>(this)->bufs(); }
    bool valid() const { return cnt.n_faces > 0 && cnt.n_verts > 0 && cnt.n_hes > 0 && scale_den >= 1; }
};

inline double fillet_shell_exact_volume(const StrictFilletShell &fsh) {
    if (!fsh.valid()) return 0.0;
    const double inv = 1.0 / (double)fsh.scale_den;
    const double Lx = (double)(fsh.canon_box.x1 - fsh.canon_box.x0) * inv;
    const double Ly = (double)(fsh.canon_box.y1 - fsh.canon_box.y0) * inv;
    const double Lz = (double)(fsh.canon_box.z1 - fsh.canon_box.z0) * inv;
    const double R  = (double)fsh.canon_box.r * inv;
    constexpr double kPi = 3.14159265358979323846;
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

inline bool produce_filleted_box_world(const int64_t wmin[3], const int64_t wmax[3], int64_t r_grid,
                                       uint64_t mode, int64_t scale_den, const int perm_w2c[3][3],
                                       StrictFilletShell &out, std::string &err) {
    if (scale_den < 1) return fail(err, "invalid fillet scale_den");
    int det = perm_w2c[0][0] * (perm_w2c[1][1] * perm_w2c[2][2] - perm_w2c[1][2] * perm_w2c[2][1])
            - perm_w2c[0][1] * (perm_w2c[1][0] * perm_w2c[2][2] - perm_w2c[1][2] * perm_w2c[2][0])
            + perm_w2c[0][2] * (perm_w2c[1][0] * perm_w2c[2][1] - perm_w2c[1][1] * perm_w2c[2][0]);
    if (det != 1) return fail(err, "fillet canonical permutation must have det = +1");
    int64_t cmin[3], cmax[3];
    for (int r = 0; r < 3; r++) {
        int nz = 0; int64_t a = 0, b = 0;
        for (int c = 0; c < 3; c++) {
            int p = perm_w2c[r][c];
            if (p != 0) {
                if (p != 1 && p != -1) return fail(err, "non-signed permutation");
                a = p * wmin[c]; b = p * wmax[c]; nz++;
            }
        }
        if (nz != 1) return fail(err, "invalid permutation row");
        cmin[r] = std::min(a, b); cmax[r] = std::max(a, b);
    }

    BrepVkFilletBox cbox{cmin[0], cmax[0], cmin[1], cmax[1], cmin[2], cmax[2], r_grid, mode};
    count_x64();
    if (leanqbe_brep_vkfillet_check_box(&cbox) != BREP_VKFILLET_OK)
        return fail(err, "VKernelFillet check_box rejected box/radius/mode (requires |coord|<=2^16, 1<=r<=2^16, 2r<min_dim for fillet modes)");

    out = {};
    out.canon_box = cbox;
    out.scale_den = scale_den;
    out.verts.resize(64); out.surfs.resize(64); out.faces.resize(64); out.hes.resize(128);
    BrepVkFilletShellBufs bufs = out.bufs();
    count_x64();
    uint64_t rc = (mode == BREP_VKFILLET_MODE_ROUNDED)
        ? leanqbe_brep_vkfillet_produce_rounded_box(&cbox, &bufs, &out.cnt)
        : leanqbe_brep_vkfillet_produce_filleted_box(&cbox, &bufs, &out.cnt);
    if (rc != BREP_VKFILLET_OK)
        return fail(err, "VKernelFillet producer failed (rc=" + std::to_string(rc) + ")");
    count_x64();
    if (leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &out.cnt) != BREP_VKFILLET_OK)
        return fail(err, "VKernelFillet check_shell_watertight failed");
    if (mode == BREP_VKFILLET_MODE_ROUNDED) {
        for (uint64_t i = 0; i < out.cnt.n_verts; i++) {
            count_x64();
            if (leanqbe_brep_vkfillet_eval_rounded_box_sdf_sign(&cbox, out.verts[i].x, out.verts[i].y, out.verts[i].z) != 0LL)
                return fail(err, "VKernelFillet rounded-box vertex failed exact SDF == 0 check");
        }
    }
    out.verts.resize((size_t)out.cnt.n_verts);
    out.surfs.resize((size_t)out.cnt.n_surfs);
    out.faces.resize((size_t)out.cnt.n_faces);
    out.hes.resize((size_t)out.cnt.n_hes);

    auto apply_pt = [&](int64_t &x, int64_t &y, int64_t &z) {
        int64_t in[3] = {x, y, z}, res[3] = {0, 0, 0};
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++) res[r] += (int64_t)perm_w2c[c][r] * in[c];
        x = res[0]; y = res[1]; z = res[2];
    };
    bool is_id = (perm_w2c[0][0] == 1 && perm_w2c[1][1] == 1 && perm_w2c[2][2] == 1);
    if (!is_id) {
        for (auto &v : out.verts) apply_pt(v.x, v.y, v.z);
        for (auto &s : out.surfs) {
            apply_pt(s.ox, s.oy, s.oz);
            apply_pt(s.ax, s.ay, s.az);
            apply_pt(s.rx, s.ry, s.rz);
        }
        BrepVkFilletShellBufs wb = out.bufs();
        count_x64();
        if (leanqbe_brep_vkfillet_check_shell_watertight(&wb, &out.cnt) != BREP_VKFILLET_OK)
            return fail(err, "VKernelFillet world shell failed check_shell_watertight");
    }
    return true;
}

inline std::string fmt_step_real_strict(double v) {
    if (std::abs(v) < 1e-15) v = 0.0;
    std::ostringstream oss; oss.imbue(std::locale::classic());
    oss << std::setprecision(17) << v;
    std::string s = oss.str();
    for (char &ch : s) { if (ch == 'e') ch = 'E'; if (ch == ',') ch = '.'; }
    size_t epos = s.find('E');
    if (s.find('.') == std::string::npos) {
        if (epos != std::string::npos) s.insert(epos, ".");
        else s.push_back('.');
    }
    return s;
}

/* Exports verified `StrictFilletShell` to exact analytic AP214 Ed.3 / AP242 STEP
 * (`PLANE` + `CYLINDRICAL_SURFACE` + `SPHERICAL_SURFACE` + `LINE` + `CIRCLE`),
 * using verified `#1..#17` header/footer and gated fail-closed by `NativeBRepStepVerify --strict`. */
inline bool export_fillet_step_bytes(const StrictFilletShell &fsh, uint64_t step_flags,
                                     std::vector<uint8_t> &out_bytes, std::string &err) {
    if (!fsh.valid()) return fail(err, "cannot export invalid fillet shell");
    BrepVkFilletShellBufs bufs = fsh.const_bufs();
    count_x64();
    if (leanqbe_brep_vkfillet_check_shell_watertight(&bufs, &fsh.cnt) != BREP_VKFILLET_OK)
        return fail(err, "fillet shell failed watertight check before STEP export");

    const double inv = 1.0 / (double)fsh.scale_den;
    auto dot3 = [](const double a[3], const double b[3]) { return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]; };
    auto cross3 = [](const double a[3], const double b[3], double o[3]) {
        o[0] = a[1]*b[2] - a[2]*b[1]; o[1] = a[2]*b[0] - a[0]*b[2]; o[2] = a[0]*b[1] - a[1]*b[0];
    };
    auto norm3 = [](const double a[3], double o[3]) -> bool {
        double l = std::sqrt(a[0]*a[0] + a[1]*a[1] + a[2]*a[2]);
        if (!(l > 1e-15)) return false;
        o[0] = a[0]/l; o[1] = a[1]/l; o[2] = a[2]/l; return true;
    };
    auto ortho_x = [&](const double z[3], const double hint[3], double o[3]) {
        double d = dot3(hint, z), p[3] = {hint[0]-d*z[0], hint[1]-d*z[1], hint[2]-d*z[2]};
        if (norm3(p, o)) return;
        double fb[3] = {(std::abs(z[0]) < 0.9) ? 1.0 : 0.0, (std::abs(z[0]) < 0.9) ? 0.0 : 1.0, 0.0}, c[3];
        cross3(z, fb, c); (void)norm3(c, o);
    };

    std::ostringstream oss; oss.imbue(std::locale::classic());
    std::vector<uint8_t> hdr(2048); count_x64();
    uint64_t hlen = (step_flags & BREP_STEP_FLAG_AP242)
        ? leanqbe_brep_step_emit_header_ap242(hdr.data(), hdr.size(), 0ULL)
        : leanqbe_brep_step_emit_header(hdr.data(), hdr.size(), 0ULL);
    if (hlen == BREP_STEP_OVF || hlen > hdr.size()) return fail(err, "fillet STEP header emit failed");
    oss.write(reinterpret_cast<const char *>(hdr.data()), (std::streamsize)hlen);

    uint32_t nid = 18u;
    auto emit_pt = [&](const double p[3]) -> uint32_t {
        uint32_t id = nid++;
        oss << "#" << id << "=CARTESIAN_POINT('',(" << fmt_step_real_strict(p[0]) << ","
            << fmt_step_real_strict(p[1]) << "," << fmt_step_real_strict(p[2]) << "));\n";
        return id;
    };
    auto emit_dir = [&](const double d[3]) -> uint32_t {
        uint32_t id = nid++;
        oss << "#" << id << "=DIRECTION('',(" << fmt_step_real_strict(d[0]) << ","
            << fmt_step_real_strict(d[1]) << "," << fmt_step_real_strict(d[2]) << "));\n";
        return id;
    };
    auto emit_ax2 = [&](const double o[3], const double z[3], const double x[3]) -> uint32_t {
        uint32_t pid = emit_pt(o), zid = emit_dir(z), xid = emit_dir(x), pl = nid++;
        oss << "#" << pl << "=AXIS2_PLACEMENT_3D('',#" << pid << ",#" << zid << ",#" << xid << ");\n";
        return pl;
    };

    const uint64_t nv = fsh.cnt.n_verts, nf = fsh.cnt.n_faces, ne = fsh.cnt.n_edges;
    std::vector<uint32_t> vp((size_t)nv, 0u), sf((size_t)nf, 0u), ec((size_t)ne, 0u), af((size_t)nf, 0u);
    std::vector<uint64_t> ev0((size_t)ne, 0ULL), ev1((size_t)ne, 0ULL);

    for (uint64_t i = 0; i < nv; i++) {
        double p[3] = {(double)fsh.verts[i].x * inv, (double)fsh.verts[i].y * inv, (double)fsh.verts[i].z * inv};
        uint32_t cp = emit_pt(p); vp[i] = nid++;
        oss << "#" << vp[i] << "=VERTEX_POINT('',#" << cp << ");\n";
    }
    for (uint64_t fi = 0; fi < nf; fi++) {
        const BrepVkFilletFace &f = fsh.faces[fi];
        const BrepVkFilletSurf &s = fsh.surfs[f.surf_id];
        double o[3] = {(double)s.ox * inv, (double)s.oy * inv, (double)s.oz * inv};
        double a_raw[3] = {(double)s.ax, (double)s.ay, (double)s.az};
        double r_raw[3] = {(double)s.rx, (double)s.ry, (double)s.rz}, z[3], x[3];
        if (s.kind == BREP_VKFILLET_SURF_PLANE) {
            if (!norm3(a_raw, z)) return fail(err, "degenerate fillet plane normal");
            ortho_x(z, r_raw, x);
            uint32_t pl = emit_ax2(o, z, x); sf[fi] = nid++;
            oss << "#" << sf[fi] << "=PLANE('',#" << pl << ");\n";
        } else if (s.kind == BREP_VKFILLET_SURF_CYLINDER) {
            if (!norm3(a_raw, z)) return fail(err, "degenerate fillet cylinder axis");
            double avg[3] = {0.0, 0.0, 0.0}; uint64_t cur = f.first_he;
            for (uint64_t k = 0; k < f.n_hes; k++, cur = fsh.hes[cur].next) {
                const BrepVkFilletVert &v = fsh.verts[fsh.hes[cur].v0];
                double d[3] = {(double)v.x * inv - o[0], (double)v.y * inv - o[1], (double)v.z * inv - o[2]};
                double pr = dot3(d, z);
                for (int c = 0; c < 3; c++) avg[c] += d[c] - pr * z[c];
            }
            double opp[3] = {-avg[0], -avg[1], -avg[2]};
            ortho_x(z, opp, x);
            uint32_t pl = emit_ax2(o, z, x); sf[fi] = nid++;
            oss << "#" << sf[fi] << "=CYLINDRICAL_SURFACE('',#" << pl << "," << fmt_step_real_strict((double)s.r_maj * inv) << ");\n";
        } else if (s.kind == BREP_VKFILLET_SURF_SPHERE) {
            double avg[3] = {0.0, 0.0, 0.0}; uint64_t cur = f.first_he;
            for (uint64_t k = 0; k < f.n_hes && k < 3ULL; k++, cur = fsh.hes[cur].next) {
                const BrepVkFilletVert &v = fsh.verts[fsh.hes[cur].v0];
                avg[0] += (double)v.x * inv - o[0]; avg[1] += (double)v.y * inv - o[1]; avg[2] += (double)v.z * inv - o[2];
            }
            z[0] = 0.0; z[1] = 0.0; z[2] = 1.0;
            double opp[3] = {-avg[0], -avg[1], 0.0};
            ortho_x(z, opp, x);
            uint32_t pl = emit_ax2(o, z, x); sf[fi] = nid++;
            oss << "#" << sf[fi] << "=SPHERICAL_SURFACE('',#" << pl << "," << fmt_step_real_strict((double)s.r_maj * inv) << ");\n";
        } else return fail(err, "unsupported fillet surface kind in STEP export");
    }
    for (uint64_t h = 0; h < fsh.cnt.n_hes; h++) {
        const BrepVkFilletHe &he = fsh.hes[h];
        uint64_t e = he.edge_id;
        if (e >= ne || ec[e] != 0u) continue;
        ev0[e] = he.v0; ev1[e] = he.v1;
        double p0[3] = {(double)fsh.verts[he.v0].x * inv, (double)fsh.verts[he.v0].y * inv, (double)fsh.verts[he.v0].z * inv};
        double p1[3] = {(double)fsh.verts[he.v1].x * inv, (double)fsh.verts[he.v1].y * inv, (double)fsh.verts[he.v1].z * inv};
        uint32_t crv = 0u;
        if (he.flags == BREP_VKFILLET_HE_LINE) {
            double d[3] = {p1[0]-p0[0], p1[1]-p0[1], p1[2]-p0[2]}, du[3];
            if (!norm3(d, du)) return fail(err, "degenerate fillet line edge");
            uint32_t lpt = emit_pt(p0), ldir = emit_dir(du), lvec = nid++;
            oss << "#" << lvec << "=VECTOR('',#" << ldir << ",1.);\n";
            crv = nid++; oss << "#" << crv << "=LINE('',#" << lpt << ",#" << lvec << ");\n";
        } else {
            const BrepVkFilletHe &tw = fsh.hes[he.twin];
            const BrepVkFilletSurf &s0 = fsh.surfs[fsh.faces[he.face].surf_id];
            const BrepVkFilletSurf &s1 = fsh.surfs[fsh.faces[tw.face].surf_id];
            double c[3], R = 0.0;
            if (s0.kind == BREP_VKFILLET_SURF_SPHERE) {
                c[0] = (double)s0.ox*inv; c[1] = (double)s0.oy*inv; c[2] = (double)s0.oz*inv; R = (double)s0.r_maj*inv;
            } else if (s1.kind == BREP_VKFILLET_SURF_SPHERE) {
                c[0] = (double)s1.ox*inv; c[1] = (double)s1.oy*inv; c[2] = (double)s1.oz*inv; R = (double)s1.r_maj*inv;
            } else {
                const BrepVkFilletSurf &cs = (s0.kind == BREP_VKFILLET_SURF_CYLINDER) ? s0 : s1;
                double co[3] = {(double)cs.ox*inv, (double)cs.oy*inv, (double)cs.oz*inv};
                double ca_r[3] = {(double)cs.ax, (double)cs.ay, (double)cs.az}, ca[3];
                if (!norm3(ca_r, ca)) return fail(err, "degenerate cylinder axis on arc edge");
                double dp[3] = {p0[0]-co[0], p0[1]-co[1], p0[2]-co[2]}, t = dot3(dp, ca);
                for (int k = 0; k < 3; k++) c[k] = co[k] + t * ca[k];
                R = (double)cs.r_maj * inv;
            }
            double r0[3] = {p0[0]-c[0], p0[1]-c[1], p0[2]-c[2]}, r1[3] = {p1[0]-c[0], p1[1]-c[1], p1[2]-c[2]};
            double xr[3], yr[3], nrm[3];
            if (!norm3(r0, xr) || !norm3(r1, yr)) return fail(err, "degenerate fillet arc radius");
            cross3(xr, yr, nrm);
            if (!norm3(nrm, nrm)) return fail(err, "degenerate fillet arc normal");
            uint32_t pl = emit_ax2(c, nrm, xr);
            crv = nid++; oss << "#" << crv << "=CIRCLE('',#" << pl << "," << fmt_step_real_strict(R) << ");\n";
        }
        ec[e] = nid++;
        oss << "#" << ec[e] << "=EDGE_CURVE('',#" << vp[ev0[e]] << ",#" << vp[ev1[e]] << ",#" << crv << ",.T.);\n";
    }
    for (uint64_t fi = 0; fi < nf; fi++) {
        const BrepVkFilletFace &f = fsh.faces[fi];
        std::vector<uint32_t> oe((size_t)f.n_hes);
        uint64_t cur = f.first_he;
        for (uint64_t k = 0; k < f.n_hes; k++, cur = fsh.hes[cur].next) {
            const BrepVkFilletHe &he = fsh.hes[cur];
            bool same = (he.v0 == ev0[he.edge_id] && he.v1 == ev1[he.edge_id]);
            oe[(size_t)k] = nid++;
            oss << "#" << oe[(size_t)k] << "=ORIENTED_EDGE('',*,*,#" << ec[he.edge_id] << "," << (same ? ".T." : ".F.") << ");\n";
        }
        uint32_t el = nid++; oss << "#" << el << "=EDGE_LOOP('',(";
        for (size_t k = 0; k < oe.size(); k++) oss << (k ? "," : "") << "#" << oe[k];
        oss << "));\n";
        uint32_t fb = nid++; oss << "#" << fb << "=FACE_OUTER_BOUND('',#" << el << ",.T.);\n";
        af[fi] = nid++; oss << "#" << af[fi] << "=ADVANCED_FACE('',(#" << fb << "),#" << sf[fi] << ",.T.);\n";
    }
    uint32_t cs = nid++; oss << "#" << cs << "=CLOSED_SHELL('',(";
    for (uint64_t fi = 0; fi < nf; fi++) oss << (fi ? "," : "") << "#" << af[fi];
    oss << "));\n";
    uint32_t msb = nid++; oss << "#" << msb << "=MANIFOLD_SOLID_BREP('FilletedBox',#" << cs << ");\n";
    uint32_t absr = nid++; oss << "#" << absr << "=ADVANCED_BREP_SHAPE_REPRESENTATION('',(#17,#" << msb << "),#13);\n";
    uint32_t sdr = nid++; oss << "#" << sdr << "=SHAPE_DEFINITION_REPRESENTATION(#8,#" << absr << ");\n";
    uint8_t ftr[64]{}; count_x64();
    uint64_t flen = leanqbe_brep_step_emit_footer(ftr, sizeof(ftr), 0ULL);
    if (flen == BREP_STEP_OVF || flen > sizeof(ftr)) return fail(err, "fillet STEP footer emit failed");
    oss.write(reinterpret_cast<const char *>(ftr), (std::streamsize)flen);

    const std::string text = oss.str();
    out_bytes.assign(text.begin(), text.end());
    size_t scap = std::max<size_t>((size_t)sdr + 1024u, 8192u);
    for (int a = 0; a < 5; a++, scap *= 2) {
        std::vector<BrepStepVSlot> slots(scap); std::memset(slots.data(), 0, slots.size() * sizeof(BrepStepVSlot));
        BrepStepVerifyDesc vd{out_bytes.data(), out_bytes.size(), slots.data(), scap, BREP_STEPV_FLAG_STRICT, 999ULL};
        count_x64(); uint64_t vrc = leanqbe_brep_step_verify_bytes(&vd);
        if (vrc == BREP_OK && vd.err_code == 0ULL) return true;
        if (vrc != BREP_ERR_CAPACITY) return fail(err, "Fillet StepVerify --strict failed (err=" + std::to_string(vd.err_code) + ")");
    }
    return fail(err, "Fillet StepVerify slot capacity exhausted");
}

inline bool export_fillet_step_file(const StrictFilletShell &fsh, const std::filesystem::path &path,
                                    uint64_t step_flags, std::string &err) {
    std::vector<uint8_t> bytes;
    return export_fillet_step_bytes(fsh, step_flags, bytes, err) && write_bytes_atomic(path, bytes.data(), bytes.size(), err);
}

/* ============================================================================
 * 9. Stage V5c Verified NativeBRepVKernelHlr 2D Analytical HLR & SVG/DXF Export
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

/* Snap right-handed orthonormal camera basis (u, v, d) to an exact SO(3) integer frame
 * verified by `leanqbe_brep_vkhlr_check_camera` (fails closed if non-orthogonal/left-handed!).
 * Searches integer quaternions up to `BREP_XFORM_QUAT_BOUND` (128) while preferring small `s`
 * (and favoring `s <= preferred_max_s` so scene projection stays within `2^18` without collapse). */
inline bool snap_hlr_camera(const double u_in[3], const double v_in[3], const double d_in[3],
                            BrepVkHlrCamera &out_cam, std::string &err,
                            int64_t preferred_max_s = BREP_VKHLR_COORD_BOUND) {
    auto dot3 = [](const double a[3], const double b[3]) { return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]; };
    for (int k = 0; k < 3; k++)
        if (!std::isfinite(u_in[k]) || !std::isfinite(v_in[k]) || !std::isfinite(d_in[k]))
            return fail(err, "non-finite HLR camera basis");
    double uu = dot3(u_in, u_in), vv = dot3(v_in, v_in), dd = dot3(d_in, d_in);
    double uv = dot3(u_in, v_in), ud = dot3(u_in, d_in), vd = dot3(v_in, d_in);
    double det = u_in[0]*(v_in[1]*d_in[2] - v_in[2]*d_in[1])
               - u_in[1]*(v_in[0]*d_in[2] - v_in[2]*d_in[0])
               + u_in[2]*(v_in[0]*d_in[1] - v_in[1]*d_in[0]);
    if (std::abs(uu - 1.0) > 1e-3 || std::abs(vv - 1.0) > 1e-3 || std::abs(dd - 1.0) > 1e-3
        || std::abs(uv) > 1e-3 || std::abs(ud) > 1e-3 || std::abs(vd) > 1e-3 || det < 0.99)
        return fail(err, "HLR camera basis is non-orthogonal or left-handed");

    /* Fast path: exact signed axis permutation (s = 1) */
    const double *cols[3] = {u_in, v_in, d_in};
    int perm[3][3] = {}; bool is_perm = true;
    for (int c = 0; c < 3 && is_perm; c++) {
        int nz = 0;
        for (int r = 0; r < 3; r++) {
            if (std::abs(cols[c][r]) < 1e-9) perm[r][c] = 0;
            else if (std::abs(std::abs(cols[c][r]) - 1.0) < 1e-9) { perm[r][c] = (cols[c][r] > 0.0) ? 1 : -1; nz++; }
            else { is_perm = false; break; }
        }
        if (nz != 1) is_perm = false;
    }
    if (is_perm) {
        out_cam = {0, 0, 0, perm[0][0], perm[1][0], perm[2][0], perm[0][1], perm[1][1], perm[2][1],
                   perm[0][2], perm[1][2], perm[2][2], 1, 0, 0, 0};
        count_x64();
        if (leanqbe_brep_vkhlr_check_camera(&out_cam) == BREP_VKHLR_OK) return true;
    }

    /* Shepperd rotation-matrix -> unit quaternion (columns = u, v, d) */
    double R[3][3] = {
        {u_in[0], v_in[0], d_in[0]},
        {u_in[1], v_in[1], d_in[1]},
        {u_in[2], v_in[2], d_in[2]}
    };
    double tr = R[0][0] + R[1][1] + R[2][2], qw = 1.0, qx = 0.0, qy = 0.0, qz = 0.0;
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

    auto tier_of = [preferred_max_s](int64_t s, double ang) -> int {
        if (s <= preferred_max_s && ang <= 2e-3) return 0;
        if (s <= preferred_max_s && ang <= 1e-2) return 1;
        if (ang <= 2e-3) return 2;
        return 3;
    };
    bool found = false;
    BrepVkHlrCamera best_cam{};
    int best_tier = 99;
    int64_t best_s = INT64_MAX;
    double best_ang = 1e30;
    for (int sc = 1; sc <= (int)BREP_XFORM_QUAT_BOUND; sc++) {
        int64_t iw = (int64_t)std::llround(qw * sc), ix = (int64_t)std::llround(qx * sc);
        int64_t iy = (int64_t)std::llround(qy * sc), iz = (int64_t)std::llround(qz * sc);
        if ((iw | ix | iy | iz) == 0) continue;
        gcd_reduce4(iw, ix, iy, iz);
        if (std::max({uabs_i64(iw), uabs_i64(ix), uabs_i64(iy), uabs_i64(iz)}) > (uint64_t)BREP_XFORM_QUAT_BOUND) continue;
        double nrm = std::sqrt((double)iw*iw + (double)ix*ix + (double)iy*iy + (double)iz*iz);
        double dp = std::clamp(std::abs((qw*iw + qx*ix + qy*iy + qz*iz) / nrm), 0.0, 1.0);
        double ang = 2.0 * std::acos(dp);
        if (ang > 1e-2) continue;
        BrepXformMat3 qm{}; count_x64();
        if (leanqbe_brep_xform_make_cayley_quat(iw, ix, iy, iz, &qm) != BREP_OK) continue;
        int64_t ux = qm.m[0], uy = qm.m[3], uz = qm.m[6];
        int64_t vx = qm.m[1], vy = qm.m[4], vz = qm.m[7];
        int64_t dx = qm.m[2], dy = qm.m[5], dz = qm.m[8], s = qm.s;
        uint64_t g = gcd_u64((uint64_t)s, gcd_u64(gcd_u64(uabs_i64(ux), uabs_i64(uy)), uabs_i64(uz)));
        g = gcd_u64(g, gcd_u64(gcd_u64(uabs_i64(vx), uabs_i64(vy)), uabs_i64(vz)));
        g = gcd_u64(g, gcd_u64(gcd_u64(uabs_i64(dx), uabs_i64(dy)), uabs_i64(dz)));
        if (g > 1ULL) {
            ux /= (int64_t)g; uy /= (int64_t)g; uz /= (int64_t)g;
            vx /= (int64_t)g; vy /= (int64_t)g; vz /= (int64_t)g;
            dx /= (int64_t)g; dy /= (int64_t)g; dz /= (int64_t)g; s /= (int64_t)g;
        }
        BrepVkHlrCamera cand{0, 0, 0, ux, uy, uz, vx, vy, vz, dx, dy, dz, s, 0, 0, 0};
        count_x64();
        if (leanqbe_brep_vkhlr_check_camera(&cand) != BREP_VKHLR_OK) continue;
        int t = tier_of(s, ang);
        bool better = !found || (t < best_tier)
            || (t == best_tier && ((t == 0 || t == 2) ? (s < best_s || (s == best_s && ang < best_ang))
                                                      : (ang < best_ang - 1e-12 || (std::abs(ang - best_ang) <= 1e-12 && s < best_s))));
        if (better) { found = true; best_cam = cand; best_tier = t; best_s = s; best_ang = ang; }
        if (best_tier == 0 && best_ang < 1e-9 && best_s <= 16) break;
    }
    if (!found) return fail(err, "HLR camera quaternion cannot be snapped to verified SO(3) integer frame");
    out_cam = best_cam;
    return true;
}

/* Execute live verified `leanqbe_brep_vkhlr_run_hlr` on explicit camera & scene buffers. */
inline bool run_hlr_scene(const BrepVkHlrCamera &cam, const std::vector<BrepVkHlrTri3> &tris,
                          const std::vector<BrepVkHlrPolyEdge> &edges, double coord_scale,
                          bool include_creases, bool include_hidden, HlrResult &out, std::string &err) {
    if (!(coord_scale > 0.0) || !std::isfinite(coord_scale)) return fail(err, "invalid HLR coord_scale");
    count_x64();
    if (leanqbe_brep_vkhlr_check_camera(&cam) != BREP_VKHLR_OK)
        return fail(err, "VKernelHlr check_camera rejected camera frame");
    if (tris.empty() || edges.empty()) return fail(err, "empty HLR scene");

    size_t tcap = std::max<size_t>(tris.size(), 32), ecap = std::max<size_t>(edges.size(), 32);
    size_t spcap = 256, sgcap = std::max<size_t>(edges.size() * 8, 256);
    BrepVkHlrSceneIn sc{tris.data(), tris.size(), edges.data(), edges.size(),
                        include_creases ? 1ULL : 0ULL, include_hidden ? 1ULL : 0ULL, 0ULL, 0ULL};
    for (int att = 0; att < 8; att++, spcap *= 2, sgcap *= 2) {
        std::vector<BrepVkHlrProjTri>    ptris(tcap);
        std::vector<BrepVkHlrProjEdge>   pedges(ecap);
        std::vector<BrepVkHlrSplitParam> splits(spcap);
        std::vector<BrepVkHlrOutSeg>     osegs(sgcap);
        BrepVkHlrWorkspace ws{};
        ws.proj_tris = ptris.data(); ws.cap_tris = tcap;
        ws.edge_buf = {pedges.data(), ecap, 0ULL, 0ULL};
        ws.splits = splits.data(); ws.cap_splits = spcap;
        BrepVkHlrOutBuf ob{osegs.data(), sgcap, 0ULL, 0ULL};
        count_x64();
        uint64_t rc = leanqbe_brep_vkhlr_run_hlr(&cam, &sc, &ws, &ob);
        if (rc == BREP_VKHLR_OK) {
            out = {};
            out.cam = cam; out.coord_scale = coord_scale;
            out.n_front_tris = ws.n_front_tris; out.n_proj_edges = ws.edge_buf.count;
            out.n_segs = ob.n_segs; out.n_visible = ob.n_visible; out.n_hidden = ob.n_segs - ob.n_visible;
            out.segs.reserve((size_t)ob.n_segs);
            const double inv_s = 1.0 / ((double)cam.s * coord_scale);
            for (uint64_t i = 0; i < ob.n_segs; i++) {
                const BrepVkHlrOutSeg &s = osegs[(size_t)i];
                double t0 = (double)s.p0 / (double)s.q0, t1 = (double)s.p1 / (double)s.q1;
                double x0 = ((double)s.u0 + ((double)s.u1 - (double)s.u0) * t0) * inv_s;
                double y0 = ((double)s.v0 + ((double)s.v1 - (double)s.v0) * t0) * inv_s;
                double x1 = ((double)s.u0 + ((double)s.u1 - (double)s.u0) * t1) * inv_s;
                double y1 = ((double)s.v0 + ((double)s.v1 - (double)s.v0) * t1) * inv_s;
                out.segs.push_back({x0, y0, x1, y1, s.vis_flag == BREP_VKHLR_VIS_VISIBLE,
                                    s.edge_kind, s.occluder_id, s.src_edge_id});
            }
            return true;
        }
        if (rc != BREP_VKHLR_ERR_CAPACITY)
            return fail(err, "VKernelHlr run_hlr failed (rc=" + std::to_string(rc) + ")");
    }
    return fail(err, "VKernelHlr workspace capacity exhausted");
}

inline bool append_shell_to_hlr_scene(const StrictShell &sh, const double origin_mm[3], double coord_scale,
                                      uint64_t &next_face_id, std::vector<BrepVkHlrTri3> &tris,
                                      std::vector<BrepVkHlrPolyEdge> &edges, std::string &err) {
    if (!check_shell_wf(sh)) return fail(err, "shell failed check_shell_wf in HLR scene");
    static constexpr int kU[6] = {0, 1, 2, 0, 1, 2}, kV[6] = {1, 0, 0, 2, 2, 1};
    auto clamp_normal = [&](int64_t &a, int64_t &b, int64_t &c) -> bool {
        uint64_t g = gcd_u64(gcd_u64(uabs_i64(a), uabs_i64(b)), uabs_i64(c));
        if (g == 0ULL) return false;
        a /= (int64_t)g; b /= (int64_t)g; c /= (int64_t)g;
        uint64_t mx = std::max({uabs_i64(a), uabs_i64(b), uabs_i64(c)});
        if (mx > BREP_VKHLR_COORD_BOUND_U) {
            double sc = 1024.0 / (double)mx;
            a = (int64_t)std::llround((double)a * sc);
            b = (int64_t)std::llround((double)b * sc);
            c = (int64_t)std::llround((double)c * sc);
            if ((a | b | c) == 0) return false;
        }
        return true;
    };

    std::vector<int64_t> qx((size_t)sh.hdr.n_verts), qy((size_t)sh.hdr.n_verts), qz((size_t)sh.hdr.n_verts);
    for (uint64_t i = 0; i < sh.hdr.n_verts; i++) {
        double vx, vy, vz; vert_to_double(sh, i, vx, vy, vz);
        double rx = (vx - origin_mm[0]) * coord_scale, ry = (vy - origin_mm[1]) * coord_scale, rz = (vz - origin_mm[2]) * coord_scale;
        if (!std::isfinite(rx) || !std::isfinite(ry) || !std::isfinite(rz)
            || std::abs(rx) > (double)BREP_VKHLR_COORD_BOUND || std::abs(ry) > (double)BREP_VKHLR_COORD_BOUND
            || std::abs(rz) > (double)BREP_VKHLR_COORD_BOUND)
            return fail(err, "HLR vertex coordinate exceeds 2^18 bound");
        qx[(size_t)i] = (int64_t)std::llround(rx);
        qy[(size_t)i] = (int64_t)std::llround(ry);
        qz[(size_t)i] = (int64_t)std::llround(rz);
    }

    std::vector<int64_t> fnx((size_t)sh.hdr.n_faces), fny((size_t)sh.hdr.n_faces), fnz((size_t)sh.hdr.n_faces);
    for (uint64_t f = 0; f < sh.hdr.n_faces; f++) {
        const VkPolySurf &sf = sh.surfs[sh.faces[f].surf_id];
        int64_t pa = sf.p0, pb = sf.p1, pc = sf.p2;
        if (sf.orient < 0LL) { pa = -pa; pb = -pb; pc = -pc; }
        if (!clamp_normal(pa, pb, pc)) return fail(err, "degenerate face normal in HLR scene");
        fnx[(size_t)f] = pa; fny[(size_t)f] = pb; fnz[(size_t)f] = pc;
        uint64_t fid = ++next_face_id;

        uint64_t proj = dominant_proj_for_normal(pa, pb, pc);
        std::vector<uint64_t> vids; std::vector<VkPolyLoop2> lps2; bool exact = true;
        for (uint64_t lk = 0; lk < sh.faces[f].n_loops; lk++) {
            const VkPolyLoop &lp = sh.loops[sh.faces[f].first_loop + lk];
            lps2.push_back({vids.size(), lp.n_hes});
            for (uint64_t hk = 0, cur = lp.first_he; hk < lp.n_hes; hk++, cur = sh.hes[cur].next) {
                const VkPolyVert &vt = sh.verts[sh.hes[cur].v0];
                if (vt.w != 1LL || uabs_i64(vt.x) > VKPOLY_COORD_BOUND || uabs_i64(vt.y) > VKPOLY_COORD_BOUND
                    || uabs_i64(vt.z) > VKPOLY_COORD_BOUND) exact = false;
                vids.push_back(sh.hes[cur].v0);
            }
        }
        std::vector<VkPolyPt2> pts2(vids.size());
        if (exact) {
            for (size_t i = 0; i < vids.size(); i++) proj_uv_i64(sh.verts[vids[i]], proj, pts2[i].u, pts2[i].v);
        } else {
            double umin = 1e30, umax = -1e30, vmin = 1e30, vmax = -1e30;
            std::vector<std::pair<double, double>> uv(vids.size());
            for (size_t i = 0; i < vids.size(); i++) {
                double c[3]; vert_to_double(sh, vids[i], c[0], c[1], c[2]);
                double u = c[kU[proj]], v = c[kV[proj]]; uv[i] = {u, v};
                umin = std::min(umin, u); umax = std::max(umax, u); vmin = std::min(vmin, v); vmax = std::max(vmax, v);
            }
            double sc = 131072.0 / std::max({umax - umin, vmax - vmin, 1e-9}), uc = 0.5*(umin+umax), vc = 0.5*(vmin+vmax);
            for (size_t i = 0; i < vids.size(); i++)
                pts2[i] = {(int64_t)std::llround((uv[i].first - uc) * sc), (int64_t)std::llround((uv[i].second - vc) * sc)};
        }
        std::vector<VkPolyTri2> ftris; int64_t a2 = 0;
        if (!earclip_face_2d(pts2, lps2, ftris, a2))
            return fail(err, "verified earclip_face_2d failed during HLR triangulation");
        for (const auto &t : ftris) {
            size_t i0 = (size_t)vids[(size_t)t.i0], i1 = (size_t)vids[(size_t)t.i1], i2 = (size_t)vids[(size_t)t.i2];
            __int128 e1x = qx[i1] - qx[i0], e1y = qy[i1] - qy[i0], e1z = qz[i1] - qz[i0];
            __int128 e2x = qx[i2] - qx[i0], e2y = qy[i2] - qy[i0], e2z = qz[i2] - qz[i0];
            __int128 cx = e1y * e2z - e1z * e2y, cy = e1z * e2x - e1x * e2z, cz = e1x * e2y - e1y * e2x;
            __int128 d = cx * pa + cy * pb + cz * pc;
            if (d == 0) continue;
            if (d < 0) std::swap(i1, i2);
            tris.push_back({qx[i0], qy[i0], qz[i0], qx[i1], qy[i1], qz[i1], qx[i2], qy[i2], qz[i2], fid, 0ULL, 0ULL});
        }
    }
    for (uint64_t h = 0; h < sh.hdr.n_hes; h++) {
        uint64_t tw = sh.hes[h].twin;
        if (h < tw) {
            size_t v0 = (size_t)sh.hes[h].v0, v1 = (size_t)sh.hes[h].v1;
            if (qx[v0] == qx[v1] && qy[v0] == qy[v1] && qz[v0] == qz[v1])
                return fail(err, "HLR quantization collapsed a non-degenerate shell edge");
            size_t fl = (size_t)sh.loops[sh.hes[h].loop_id].face_id;
            size_t fr = (size_t)sh.loops[sh.hes[tw].loop_id].face_id;
            edges.push_back({qx[v0], qy[v0], qz[v0], qx[v1], qy[v1], qz[v1],
                             fnx[fl], fny[fl], fnz[fl], fnx[fr], fny[fr], fnz[fr]});
        }
    }
    return true;
}

inline bool run_hlr_shells(const std::vector<const StrictShell *> &shells, const double origin_mm[3],
                           const double u[3], const double v[3], const double d[3],
                           bool include_creases, bool include_hidden, HlrResult &out, std::string &err) {
    if (shells.empty()) return fail(err, "no shells provided to HLR");
    if (!shells[0] || !shells[0]->valid()) return fail(err, "invalid shell in HLR list");

    double bmin[3] = {1e30, 1e30, 1e30}, bmax[3] = {-1e30, -1e30, -1e30};
    double min_edge_len = 1e30;
    int64_t common_sd = shells[0]->hdr.scale_den;
    bool all_exact_grid = (common_sd >= 1);
    for (int k = 0; k < 3; k++)
        if (std::abs(origin_mm[k] * common_sd - std::round(origin_mm[k] * common_sd)) > 1e-6) all_exact_grid = false;
    for (const StrictShell *sh : shells) {
        if (!sh || !sh->valid()) return fail(err, "invalid shell in HLR list");
        if (sh->hdr.scale_den != common_sd) all_exact_grid = false;
        for (uint64_t i = 0; i < sh->hdr.n_verts; i++) {
            if (sh->verts[i].w != 1LL) all_exact_grid = false;
            double vx, vy, vz; vert_to_double(*sh, i, vx, vy, vz);
            bmin[0] = std::min(bmin[0], vx); bmax[0] = std::max(bmax[0], vx);
            bmin[1] = std::min(bmin[1], vy); bmax[1] = std::max(bmax[1], vy);
            bmin[2] = std::min(bmin[2], vz); bmax[2] = std::max(bmax[2], vz);
        }
        for (uint64_t h = 0; h < sh->hdr.n_hes; h++) {
            if (h < sh->hes[h].twin) {
                double x0, y0, z0, x1, y1, z1;
                vert_to_double(*sh, sh->hes[h].v0, x0, y0, z0);
                vert_to_double(*sh, sh->hes[h].v1, x1, y1, z1);
                double el = std::sqrt((x1-x0)*(x1-x0) + (y1-y0)*(y1-y0) + (z1-z0)*(z1-z0));
                if (el > 1e-12) min_edge_len = std::min(min_edge_len, el);
            }
        }
    }

    /* Center quantization around scene midpoint when needed to halve 3D radius and maximize
     * coordinate resolution while preserving exact output shift relative to `origin_mm`. */
    double center_mm[3] = {origin_mm[0], origin_mm[1], origin_mm[2]};
    auto calc_max_norm = [&](const double ref[3]) {
        double mn = 1e-6;
        for (const StrictShell *sh : shells) {
            for (uint64_t i = 0; i < sh->hdr.n_verts; i++) {
                double vx, vy, vz; vert_to_double(*sh, i, vx, vy, vz);
                double dx = vx - ref[0], dy = vy - ref[1], dz = vz - ref[2];
                mn = std::max(mn, std::sqrt(dx*dx + dy*dy + dz*dz));
            }
        }
        return mn;
    };
    double mid_mm[3] = {std::round(0.5 * (bmin[0] + bmax[0])),
                        std::round(0.5 * (bmin[1] + bmax[1])),
                        std::round(0.5 * (bmin[2] + bmax[2]))};
    double max_norm_orig = calc_max_norm(origin_mm);
    double max_norm_mid  = calc_max_norm(mid_mm);
    double max_norm = max_norm_orig;
    if (max_norm_mid < max_norm_orig) {
        center_mm[0] = mid_mm[0]; center_mm[1] = mid_mm[1]; center_mm[2] = mid_mm[2];
        max_norm = max_norm_mid;
    }

    int64_t pref_max_s = (int64_t)std::clamp(std::floor(240000.0 / std::max(1.0, max_norm)),
                                             1.0, (double)BREP_VKHLR_COORD_BOUND);
    BrepVkHlrCamera cam{};
    if (!snap_hlr_camera(u, v, d, cam, err, pref_max_s)) return false;

    const double max_scale = 250000.0 / std::max(1.0, max_norm * (double)cam.s);
    if (!(max_scale >= 1.0)) {
        if (max_scale < 1e-3 || (min_edge_len < 1e29 && min_edge_len * max_scale < 2.0))
            return fail(err, "HLR camera scale forces degenerate coord_scale < 1.0 (would collapse geometry)");
    }
    double coord_scale = 1.0;
    if (all_exact_grid && (double)common_sd <= max_scale && max_norm * (double)common_sd <= 250000.0) {
        coord_scale = (double)common_sd;
    } else if (max_scale >= 100.0) {
        coord_scale = 100.0;
    } else if (max_scale >= 10.0) {
        coord_scale = 10.0;
    } else if (max_scale >= 1.0) {
        coord_scale = std::floor(max_scale);
    } else {
        coord_scale = max_scale;
    }

    std::vector<BrepVkHlrTri3> tris;
    std::vector<BrepVkHlrPolyEdge> edges;
    uint64_t next_fid = 0ULL;
    for (const StrictShell *sh : shells)
        if (!append_shell_to_hlr_scene(*sh, center_mm, coord_scale, next_fid, tris, edges, err)) return false;
    if (!run_hlr_scene(cam, tris, edges, coord_scale, include_creases, include_hidden, out, err)) return false;

    /* Shift 2D projection coordinates back from internal `center_mm` to requested `origin_mm`. */
    const double dcx = center_mm[0] - origin_mm[0], dcy = center_mm[1] - origin_mm[1], dcz = center_mm[2] - origin_mm[2];
    if (std::abs(dcx) + std::abs(dcy) + std::abs(dcz) > 1e-12) {
        const double inv_cs = 1.0 / (double)cam.s;
        const double du = ((double)cam.ux * dcx + (double)cam.uy * dcy + (double)cam.uz * dcz) * inv_cs;
        const double dv = ((double)cam.vx * dcx + (double)cam.vy * dcy + (double)cam.vz * dcz) * inv_cs;
        for (auto &seg : out.segs) { seg.x0 += du; seg.y0 += dv; seg.x1 += du; seg.y1 += dv; }
    }
    return true;
}

inline bool export_hlr_svg(const HlrResult &res, const std::filesystem::path &path, std::string &err) {
    if (res.segs.empty()) return fail(err, "cannot export empty HLR SVG");
    double xmin = 1e30, ymin = 1e30, xmax = -1e30, ymax = -1e30;
    for (const auto &s : res.segs) {
        xmin = std::min({xmin, s.x0, s.x1}); xmax = std::max({xmax, s.x0, s.x1});
        ymin = std::min({ymin, s.y0, s.y1}); ymax = std::max({ymax, s.y0, s.y1});
    }
    double w = std::max(0.0, xmax - xmin), h = std::max(0.0, ymax - ymin);
    double pad = 0.08 * std::max({1.0, w, h}), sw = 0.004 * std::max({1.0, w, h});
    std::ostringstream oss; oss.imbue(std::locale::classic());
    oss << std::fixed << std::setprecision(6);
    oss << "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n";
    oss << "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"" << (xmin - pad) << " " << (-pad)
        << " " << (w + 2.0 * pad) << " " << (h + 2.0 * pad) << "\">\n";
    oss << "  <g id=\"hidden\" fill=\"none\" stroke=\"#888888\" stroke-width=\"" << (0.7 * sw)
        << "\" stroke-dasharray=\"" << (3.0 * sw) << "," << (2.0 * sw) << "\" stroke-linecap=\"round\">\n";
    for (const auto &s : res.segs) {
        if (!s.visible && std::hypot(s.x1 - s.x0, s.y1 - s.y0) > 1e-9)
            oss << "    <line x1=\"" << s.x0 << "\" y1=\"" << (ymax - s.y0)
                << "\" x2=\"" << s.x1 << "\" y2=\"" << (ymax - s.y1) << "\" />\n";
    }
    oss << "  </g>\n  <g id=\"visible\" fill=\"none\" stroke=\"#000000\" stroke-width=\"" << sw
        << "\" stroke-linecap=\"round\">\n";
    for (const auto &s : res.segs) {
        if (s.visible && std::hypot(s.x1 - s.x0, s.y1 - s.y0) > 1e-9)
            oss << "    <line x1=\"" << s.x0 << "\" y1=\"" << (ymax - s.y0)
                << "\" x2=\"" << s.x1 << "\" y2=\"" << (ymax - s.y1) << "\" />\n";
    }
    oss << "  </g>\n</svg>\n";
    const std::string text = oss.str();
    return write_bytes_atomic(path, reinterpret_cast<const uint8_t *>(text.data()), text.size(), err);
}

inline bool export_hlr_dxf(const HlrResult &res, const std::filesystem::path &path, std::string &err) {
    if (res.segs.empty()) return fail(err, "cannot export empty HLR DXF");
    std::ostringstream oss; oss.imbue(std::locale::classic());
    oss << std::setprecision(10);
    oss << "0\nSECTION\n2\nHEADER\n9\n$ACADVER\n1\nAC1009\n0\nENDSEC\n"
        << "0\nSECTION\n2\nTABLES\n"
        << "0\nTABLE\n2\nLTYPE\n70\n2\n"
        << "0\nLTYPE\n2\nCONTINUOUS\n70\n0\n3\nSolid line\n72\n65\n73\n0\n40\n0.0\n"
        << "0\nLTYPE\n2\nDASHED\n70\n0\n3\nDashed __ __ __\n72\n65\n73\n2\n40\n3.75\n49\n2.5\n49\n-1.25\n"
        << "0\nENDTAB\n"
        << "0\nTABLE\n2\nLAYER\n70\n2\n"
        << "0\nLAYER\n2\nVISIBLE\n70\n0\n62\n7\n6\nCONTINUOUS\n"
        << "0\nLAYER\n2\nHIDDEN\n70\n0\n62\n8\n6\nDASHED\n"
        << "0\nENDTAB\n0\nENDSEC\n0\nSECTION\n2\nENTITIES\n";
    for (const auto &s : res.segs) {
        if (std::hypot(s.x1 - s.x0, s.y1 - s.y0) <= 1e-9) continue;
        oss << "0\nLINE\n8\n" << (s.visible ? "VISIBLE" : "HIDDEN")
            << "\n10\n" << s.x0 << "\n20\n" << s.y0 << "\n30\n0.0\n"
            << "11\n" << s.x1 << "\n21\n" << s.y1 << "\n31\n0.0\n";
    }
    oss << "0\nENDSEC\n0\nEOF\n";
    const std::string text = oss.str();
    return write_bytes_atomic(path, reinterpret_cast<const uint8_t *>(text.data()), text.size(), err);
}
} // namespace dune3d::vkstrict
