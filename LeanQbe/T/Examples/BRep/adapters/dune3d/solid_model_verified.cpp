/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Standalone headless implementation of `dune3d::SolidModelVerified`.
 */
#include "solid_model_verified.hpp"
#include "verified_brep/brep_adapter_common.hpp"

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <unordered_map>

namespace dune3d {

SolidModelVerified::SolidModelVerified() = default;

SolidModelVerified::~SolidModelVerified()
{
    if (m_has_shell)
        brep_shell_free(&m_shell);
    if (m_has_acc)
        brep_shell_free(&m_shell_acc);
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_box(
        double x0, double y0, double z0, double x1, double y1, double z1, BrepNfKind nf, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    brep_make_box_f64_exact(&mod->m_shell, x0, y0, z0, x1, y1, z1);
    brep_common::tag_shell_faces(mod->m_shell, feature_tag, 0xB0C50001ULL, true);
    mod->m_has_shell = true;

    if (nf != BREP_NF_Q) {
        BrepNumField dst_nf{};
        nf_init_field(&dst_nf, nf);
        brep_common::lift_shell_to_field(&mod->m_shell_acc, &mod->m_shell, &dst_nf);
        nf_clear_field(&dst_nf);
    }
    else {
        brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    }
    mod->m_has_acc = true;
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_box_field(
        const BrepNumField &nf, const BrepNfElem &x0, const BrepNfElem &y0, const BrepNfElem &z0, const BrepNfElem &x1,
        const BrepNfElem &y1, const BrepNfElem &z1, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    u64 rc = brep_make_box_nf(&mod->m_shell, &nf, &x0, &y0, &z0, &x1, &y1, &z1);
    if (rc != BREP_OK) {
        brep_shell_free(&mod->m_shell);
        return nullptr;
    }
    brep_common::tag_shell_faces(mod->m_shell, feature_tag, 0xB0C50002ULL, true);
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_rotated_box(
        double cx, double cy, double z0, double z1, double half_w, int angle_deg, BrepNfKind nf, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepShell base{};
    brep_make_box_f64_exact(&base, -half_w, -half_w, z0, half_w, half_w, z1);
    brep_common::tag_shell_faces(base, feature_tag, (u64)(angle_deg + 360), true);

    BrepNumField dst_nf{};
    nf_init_field(&dst_nf, nf);
    const u32 deg = brep_common::field_deg(&dst_nf);

    BrepNfElem ca{}, sa{};
    nfe_init(&ca, deg);
    nfe_init(&sa, deg);
    brep_exact_angle_trig(nf, angle_deg / 15, &ca, &sa);

    BrepNfElem rot[3][3] = {};
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++) {
            nfe_init(&rot[r][c], deg);
            nfe_set_i64(&rot[r][c], deg, 0, 1);
        }
    nfe_copy(&rot[0][0], &ca);
    nfe_neg(&rot[0][1], &sa);
    nfe_copy(&rot[1][0], &sa);
    nfe_copy(&rot[1][1], &ca);
    nfe_set_i64(&rot[2][2], deg, 1, 1);

    BrepVec3Nf tr{};
    brep_common::init_double_exact_nfe(&tr.x, deg, cx);
    brep_common::init_double_exact_nfe(&tr.y, deg, cy);
    nfe_init(&tr.z, deg);
    nfe_set_i64(&tr.z, deg, 0, 1);

    brep_shell_transform_field(&mod->m_shell, &base, &dst_nf, rot, &tr);
    mod->m_has_shell = true;

    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&base);
    nf_clear_field(&dst_nf);
    nfe_clear(&ca);
    nfe_clear(&sa);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            nfe_clear(&rot[r][c]);
    nfe_clear(&tr.x);
    nfe_clear(&tr.y);
    nfe_clear(&tr.z);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_cylinder(
        double cx, double cy, double z0, double z1, double r, int axis, double tilt_rad, BrepNfKind nf,
        uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepNumField dst_nf{};
    nf_init_field(&dst_nf, nf);
    const u32 deg = brep_common::field_deg(&dst_nf);

    BrepNfElem ncx{}, ncy{}, nz0{}, nz1{}, nr{}, c1{}, s0{};
    brep_common::init_double_exact_nfe(&ncx, deg, cx);
    brep_common::init_double_exact_nfe(&ncy, deg, cy);
    brep_common::init_double_exact_nfe(&nz0, deg, z0);
    brep_common::init_double_exact_nfe(&nz1, deg, z1);
    brep_common::init_double_exact_nfe(&nr, deg, r);
    nfe_init(&c1, deg);
    nfe_init(&s0, deg);
    nfe_set_i64(&c1, deg, 1, 1);
    nfe_set_i64(&s0, deg, 0, 1);

    BrepShell cyl{};
    brep_make_cyl_z_nf(&cyl, nf, ncx, ncy, nz0, nz1, nr, c1, s0);
    brep_common::tag_shell_faces(cyl, feature_tag, 0xC1100001ULL, true);

    if (axis == 2 && tilt_rad == 0.0) {
        brep_common::copy_shell_identity(&mod->m_shell, &cyl);
    }
    else {
        BrepNfElem rot[3][3] = {};
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++) {
                nfe_init(&rot[a][b], deg);
                nfe_set_i64(&rot[a][b], deg, 0, 1);
            }
        if (axis == 0) {
            /* Rotate Z -> X (Ry(+90)): x' = z, y' = y, z' = -x */
            nfe_set_i64(&rot[0][2], deg, 1, 1);
            nfe_set_i64(&rot[1][1], deg, 1, 1);
            nfe_set_i64(&rot[2][0], deg, -1, 1);
        }
        else {
            /* Exact Cayley rational tilt around X by tan(tilt/2) */
            BrepBigRat t{};
            br_init(&t);
            br_set_double_exact(&t, std::tan(tilt_rad * 0.5));
            BrepNfElem ct{}, st{};
            nfe_init(&ct, deg);
            nfe_init(&st, deg);
            brep_cayley_angle_trig(nf, &t, &ct, &st);
            nfe_set_i64(&rot[0][0], deg, 1, 1);
            nfe_copy(&rot[1][1], &ct);
            nfe_neg(&rot[1][2], &st);
            nfe_copy(&rot[2][1], &st);
            nfe_copy(&rot[2][2], &ct);
            br_clear(&t);
            nfe_clear(&ct);
            nfe_clear(&st);
        }
        BrepVec3Nf tr{};
        nfe_init(&tr.x, deg);
        nfe_init(&tr.y, deg);
        nfe_init(&tr.z, deg);
        nfe_set_i64(&tr.x, deg, 0, 1);
        nfe_set_i64(&tr.y, deg, 0, 1);
        nfe_set_i64(&tr.z, deg, 0, 1);
        brep_shell_transform_field(&mod->m_shell, &cyl, &dst_nf, rot, &tr);
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                nfe_clear(&rot[a][b]);
        nfe_clear(&tr.x);
        nfe_clear(&tr.y);
        nfe_clear(&tr.z);
    }
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&cyl);
    nf_clear_field(&dst_nf);
    nfe_clear(&ncx);
    nfe_clear(&ncy);
    nfe_clear(&nz0);
    nfe_clear(&nz1);
    nfe_clear(&nr);
    nfe_clear(&c1);
    nfe_clear(&s0);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_cylinder_field(
        const BrepNumField &nf, const BrepNfElem &cx, const BrepNfElem &cy, const BrepNfElem &z0, const BrepNfElem &z1,
        const BrepNfElem &r, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    u64 rc = brep_make_cyl_z_nf_elem(&mod->m_shell, &nf, &cx, &cy, &z0, &z1, &r);
    if (rc != BREP_OK) {
        brep_shell_free(&mod->m_shell);
        return nullptr;
    }
    brep_common::tag_shell_faces(mod->m_shell, feature_tag, 0xC1100002ULL, true);
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_sphere(
        double cx, double cy, double cz, double r, BrepNfKind nf, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepNumField dst_nf{};
    nf_init_field(&dst_nf, nf);
    const u32 deg = brep_common::field_deg(&dst_nf);

    BrepNfElem ncx{}, ncy{}, ncz{}, nr{};
    brep_common::init_double_exact_nfe(&ncx, deg, cx);
    brep_common::init_double_exact_nfe(&ncy, deg, cy);
    brep_common::init_double_exact_nfe(&ncz, deg, cz);
    brep_common::init_double_exact_nfe(&nr, deg, r);

    brep_make_sphere_nf(&mod->m_shell, nf, ncx, ncy, ncz, nr);
    brep_common::tag_shell_faces(mod->m_shell, feature_tag, 0x594E0001ULL, true);
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    nf_clear_field(&dst_nf);
    nfe_clear(&ncx);
    nfe_clear(&ncy);
    nfe_clear(&ncz);
    nfe_clear(&nr);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_torus(
        double cx, double cy, double cz, double R_maj, double r_min, BrepNfKind nf, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepNumField dst_nf{};
    nf_init_field(&dst_nf, nf);
    const u32 deg = brep_common::field_deg(&dst_nf);

    BrepNfElem nR{}, nr{};
    brep_common::init_double_exact_nfe(&nR, deg, R_maj);
    brep_common::init_double_exact_nfe(&nr, deg, r_min);

    BrepShell tor{};
    brep_make_torus_nf(&tor, nf, nR, nr);
    brep_common::tag_shell_faces(tor, feature_tag, 0x70800001ULL, true);

    BrepNfElem rot[3][3] = {};
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++) {
            nfe_init(&rot[a][b], deg);
            nfe_set_i64(&rot[a][b], deg, (a == b) ? 1 : 0, 1);
        }
    BrepVec3Nf tr{};
    brep_common::init_double_exact_nfe(&tr.x, deg, cx);
    brep_common::init_double_exact_nfe(&tr.y, deg, cy);
    brep_common::init_double_exact_nfe(&tr.z, deg, cz);

    brep_shell_transform_field(&mod->m_shell, &tor, &dst_nf, rot, &tr);
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;

    brep_shell_free(&tor);
    nf_clear_field(&dst_nf);
    nfe_clear(&nR);
    nfe_clear(&nr);
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            nfe_clear(&rot[a][b]);
    nfe_clear(&tr.x);
    nfe_clear(&tr.y);
    nfe_clear(&tr.z);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_cylinder(
        double cx, double cy, double z0, double z1, double r, int axis, BrepNfKind nf, uint32_t feature_tag)
{
    /* Exact lathe/revolve of a rectangular profile around axis (0=X, 2=Z) */
    return create_extrude_cylinder(cx, cy, z0, z1, r, axis, 0.0, nf, feature_tag);
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_disjoint_grid(
        int nx, int ny, double pitch, double size, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepShell acc{};
    bool has = false;
    u64 cell_idx = 0ULL;
    for (int ix = 0; ix < nx; ix++) {
        for (int iy = 0; iy < ny; iy++) {
            BrepShell box{};
            double x0 = ix * pitch;
            double y0 = iy * pitch;
            brep_make_box_f64_exact(&box, x0, y0, 0.0, x0 + size, y0 + size, size);
            brep_common::tag_shell_faces(box, feature_tag, 0x681D0000ULL + (++cell_idx), true);
            if (!has) {
                acc = box;
                has = true;
            }
            else {
                BrepShell merged{};
                brep_shell_assemble(&merged, &acc, &box);
                brep_shell_free(&acc);
                brep_shell_free(&box);
                acc = merged;
            }
        }
    }
    mod->m_shell = acc;
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_extrude_profile(
        const BrepProfLoop2D *loops, u32 n_loops, double z0, double z1, BrepCtx &ctx, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepBigRat origin[3]{}, u_vec[3]{}, v_vec[3]{}, normal[3]{}, tbot[3]{}, ttop[3]{};
    for (int c = 0; c < 3; c++) {
        br_init(&origin[c]);
        br_init(&u_vec[c]);
        br_init(&v_vec[c]);
        br_init(&normal[c]);
        br_init(&tbot[c]);
        br_init(&ttop[c]);
        br_set_i64(&origin[c], 0, 1);
        br_set_i64(&u_vec[c], (c == 0) ? 1 : 0, 1);
        br_set_i64(&v_vec[c], (c == 1) ? 1 : 0, 1);
        br_set_i64(&normal[c], (c == 2) ? 1 : 0, 1);
        br_set_i64(&tbot[c], 0, 1);
        br_set_i64(&ttop[c], 0, 1);
    }
    br_snap_from_double(&tbot[2], z0, 1000000LL, 1e-9);
    br_snap_from_double(&ttop[2], z1, 1000000LL, 1e-9);

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_make_extrude_profile_rat(&mod->m_shell, origin, u_vec, v_vec, normal, tbot, ttop, loops, n_loops,
                                           0xB0700001ULL ^ (u64)feature_tag, 0x70900002ULL ^ (u64)feature_tag, 0u,
                                           feature_tag);
    auto t1 = std::chrono::steady_clock::now();
    for (int c = 0; c < 3; c++) {
        br_clear(&origin[c]);
        br_clear(&u_vec[c]);
        br_clear(&v_vec[c]);
        br_clear(&normal[c]);
        br_clear(&tbot[c]);
        br_clear(&ttop[c]);
    }
    if (rc != BREP_OK || mod->m_shell.n_faces == 0) {
        brep_shell_free(&mod->m_shell);
        return nullptr;
    }
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_rc = (int)BREP_OK;
    mod->triangulate_and_find_edges(ctx);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_revolve_profile(
        const BrepProfLoop2D *loops, u32 n_loops, double sweep_deg, BrepCtx &ctx, uint32_t feature_tag)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepBigRat origin[3]{}, r_vec[3]{}, t_vec[3]{}, ax_vec[3]{};
    for (int c = 0; c < 3; c++) {
        br_init(&origin[c]);
        br_init(&r_vec[c]);
        br_init(&t_vec[c]);
        br_init(&ax_vec[c]);
        br_set_i64(&origin[c], 0, 1);
        br_set_i64(&r_vec[c], (c == 0) ? 1 : 0, 1);
        br_set_i64(&t_vec[c], (c == 1) ? 1 : 0, 1);
        br_set_i64(&ax_vec[c], (c == 2) ? 1 : 0, 1);
    }
    BrepRevolveAngle ang{};
    brep_revolve_angle_init(&ang);
    if (sweep_deg >= 360.0 - 1e-6) {
        ang.kind = BREP_REVOLVE_FULL_360;
    }
    else if (!brep_revolve_angle_from_deg(&ang, sweep_deg, 1000000LL, 1e-9)) {
        brep_revolve_angle_clear(&ang);
        for (int c = 0; c < 3; c++) {
            br_clear(&origin[c]);
            br_clear(&r_vec[c]);
            br_clear(&t_vec[c]);
            br_clear(&ax_vec[c]);
        }
        return nullptr;
    }

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_make_revolve_profile_rat(&mod->m_shell, origin, r_vec, t_vec, ax_vec, loops, n_loops, &ang,
                                           0x57A87001ULL ^ (u64)feature_tag, 0xE11DCA02ULL ^ (u64)feature_tag, 0u,
                                           feature_tag);
    auto t1 = std::chrono::steady_clock::now();
    brep_revolve_angle_clear(&ang);
    for (int c = 0; c < 3; c++) {
        br_clear(&origin[c]);
        br_clear(&r_vec[c]);
        br_clear(&t_vec[c]);
        br_clear(&ax_vec[c]);
    }
    if (rc != BREP_OK || mod->m_shell.n_faces == 0) {
        brep_shell_free(&mod->m_shell);
        return nullptr;
    }
    mod->m_has_shell = true;
    brep_common::copy_shell_identity(&mod->m_shell_acc, &mod->m_shell);
    mod->m_has_acc = true;
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_rc = (int)BREP_OK;
    mod->triangulate_and_find_edges(ctx);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_linear_array(
        const SolidModelVerified &src, uint32_t count, double dx, double dy, double dz, BrepCtx &ctx, uint64_t flags)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepBigRat step[3]{};
    brep_common::init_coord_rat(&step[0], dx);
    brep_common::init_coord_rat(&step[1], dy);
    brep_common::init_coord_rat(&step[2], dz);

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_make_linear_array_rat(&ctx, &mod->m_shell_acc, &src.m_shell_acc, count, step, flags);
    auto t1 = std::chrono::steady_clock::now();
    for (int c = 0; c < 3; c++)
        br_clear(&step[c]);
    if (rc != BREP_OK || mod->m_shell_acc.n_faces == 0) {
        brep_shell_free(&mod->m_shell_acc);
        return nullptr;
    }
    mod->m_has_acc = true;
    brep_common::copy_shell_identity(&mod->m_shell, &mod->m_shell_acc);
    mod->m_has_shell = true;
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_rc = (int)BREP_OK;
    mod->triangulate_and_find_edges(ctx);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_polar_array(
        const SolidModelVerified &src, double px, double py, double pz, double ax, double ay, double az,
        uint32_t count, int32_t offset_num, int32_t step_num, uint32_t angle_den, BrepCtx &ctx, uint64_t flags)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepBigRat pt[3]{}, dir[3]{};
    brep_common::init_coord_rat(&pt[0], px);
    brep_common::init_coord_rat(&pt[1], py);
    brep_common::init_coord_rat(&pt[2], pz);
    brep_common::init_coord_rat(&dir[0], ax);
    brep_common::init_coord_rat(&dir[1], ay);
    brep_common::init_coord_rat(&dir[2], az);

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_make_polar_array_rat(&ctx, &mod->m_shell_acc, &src.m_shell_acc, pt, dir, count, offset_num, step_num,
                                       angle_den, flags);
    auto t1 = std::chrono::steady_clock::now();
    for (int c = 0; c < 3; c++) {
        br_clear(&pt[c]);
        br_clear(&dir[c]);
    }
    if (rc != BREP_OK || mod->m_shell_acc.n_faces == 0) {
        brep_shell_free(&mod->m_shell_acc);
        return nullptr;
    }
    mod->m_has_acc = true;
    brep_common::copy_shell_identity(&mod->m_shell, &mod->m_shell_acc);
    mod->m_has_shell = true;
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_rc = (int)BREP_OK;
    mod->triangulate_and_find_edges(ctx);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_mirror_plane(
        const SolidModelVerified &src, double px, double py, double pz, double nx, double ny, double nz,
        bool include_original, BrepCtx &ctx, uint64_t flags)
{
    auto mod = std::make_shared<SolidModelVerified>();
    BrepBigRat pt[3]{}, n[3]{};
    brep_common::init_coord_rat(&pt[0], px);
    brep_common::init_coord_rat(&pt[1], py);
    brep_common::init_coord_rat(&pt[2], pz);
    brep_common::init_coord_rat(&n[0], nx);
    brep_common::init_coord_rat(&n[1], ny);
    brep_common::init_coord_rat(&n[2], nz);

    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_make_mirror_plane_rat(&ctx, &mod->m_shell_acc, &src.m_shell_acc, pt, n, include_original, flags);
    auto t1 = std::chrono::steady_clock::now();
    for (int c = 0; c < 3; c++) {
        br_clear(&pt[c]);
        br_clear(&n[c]);
    }
    if (rc != BREP_OK || mod->m_shell_acc.n_faces == 0) {
        brep_shell_free(&mod->m_shell_acc);
        return nullptr;
    }
    mod->m_has_acc = true;
    brep_common::copy_shell_identity(&mod->m_shell, &mod->m_shell_acc);
    mod->m_has_shell = true;
    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_rc = (int)BREP_OK;
    mod->triangulate_and_find_edges(ctx);
    return mod;
}

std::shared_ptr<SolidModelVerified> SolidModelVerified::create_boolean(
        SolidOp op, const SolidModelVerified &arg, const SolidModelVerified &tool, BrepCtx &ctx)
{
    auto mod = std::make_shared<SolidModelVerified>();

    BrepBoolWitness wit{};
    brep_witness_init(&wit);

    u64 op_code = (op == SolidOp::UNION)          ? BREP_OP_UNION
                  : (op == SolidOp::INTERSECTION) ? BREP_OP_INTERSECTION
                                                  : BREP_OP_DIFFERENCE;

    /* NOTE: `brep_boolean_exec` joins `arg.m_shell_acc.nf` & `tool.m_shell_acc.nf`
     * and initializes `mod->m_shell_acc` itself — do NOT pre-init `m_shell_acc`! */
    auto t0 = std::chrono::steady_clock::now();
    u64 rc = brep_boolean_exec(&ctx, &mod->m_shell_acc, &wit, &arg.m_shell_acc, &tool.m_shell_acc, op_code);
    auto t1 = std::chrono::steady_clock::now();
    mod->m_has_acc = true;

    BrepCertReport rep{};
    auto tc0 = std::chrono::steady_clock::now();
    u64 crc = (rc == BREP_OK)
                      ? brep_cert_check(&ctx, &rep, &wit, &mod->m_shell_acc, &arg.m_shell_acc, &tool.m_shell_acc)
                      : BREP_ERR_CERT_FAIL;
    auto tc1 = std::chrono::steady_clock::now();

    mod->m_stats.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    mod->m_stats.cert_ms = std::chrono::duration<double, std::milli>(tc1 - tc0).count();
    mod->m_stats.cert_rc = (int)crc;
    mod->m_stats.wit_kind = (int)wit.kind;
    mod->m_stats.n_faces = mod->m_shell_acc.n_faces;
    mod->m_stats.n_sheets = mod->m_shell_acc.n_sheets;

    brep_witness_free(&wit);
    if (rc != BREP_OK || crc != BREP_OK) {
        return nullptr;
    }
    mod->triangulate_and_find_edges(ctx);
    return mod;
}

/* Exact quantized vertex key for topological watertightness verification on dune3d::face::Faces */
struct QVertKey {
    int64_t x, y, z;
    bool operator==(const QVertKey &o) const
    {
        return x == o.x && y == o.y && z == o.z;
    }
};
struct QVertHash {
    size_t operator()(const QVertKey &k) const
    {
        return ((size_t)k.x * 73856093ULL) ^ ((size_t)k.y * 19349663ULL) ^ ((size_t)k.z * 83492791ULL);
    }
};
struct DirEdgeKey {
    uint64_t a, b;
    bool operator==(const DirEdgeKey &o) const
    {
        return a == o.a && b == o.b;
    }
};
struct DirEdgeHash {
    size_t operator()(const DirEdgeKey &k) const
    {
        return (size_t)(k.a * 2654435761ULL ^ (k.b + 0x9e3779b97f4a7c15ULL));
    }
};

void SolidModelVerified::triangulate_and_find_edges(BrepCtx &ctx)
{
    m_faces.clear();
    m_edges.clear();
    m_edge_toponames.clear();

    BrepMeshOut mesh{};
    brep_mesh_init(&mesh);
    brep_export_mesh(&ctx, &mesh, &m_shell_acc, 8, 0);

    /* LIVE kernel-verified x86-64 watertightness certification on every exported STL mesh! */
    u64 wt_rc = brep_x64_verify_mesh_out_watertight(&ctx, &mesh);
    m_stats.x64_watertight_ok = (wt_rc == BREP_OK);

    m_stats.volume = brep_mesh_signed_volume(&mesh);
    m_stats.n_tris = mesh.n_tris;
    m_stats.n_faces = m_shell_acc.n_faces;
    m_stats.n_sheets = m_shell_acc.n_sheets;

    /* Group mesh triangles by face_id into Dune 3D `dune3d::face::Faces` */
    std::unordered_map<uint32_t, size_t> face_slot;
    std::unordered_map<QVertKey, uint64_t, QVertHash> vmap;
    std::unordered_map<DirEdgeKey, int, DirEdgeHash> edge_cnt;
    uint64_t next_vid = 0;

    auto get_vid = [&](double x, double y, double z) -> uint64_t {
        QVertKey k{(int64_t)std::llround(x * 1e7), (int64_t)std::llround(y * 1e7), (int64_t)std::llround(z * 1e7)};
        auto it = vmap.find(k);
        if (it != vmap.end())
            return it->second;
        uint64_t id = next_vid++;
        vmap.emplace(k, id);
        return id;
    };

    for (uint32_t t = 0; t < mesh.n_tris; t++) {
        const BrepTri &tr = mesh.tris[t];
        uint32_t fid = tr.face_id;
        auto it = face_slot.find(fid);
        size_t idx = 0;
        if (it == face_slot.end()) {
            idx = m_faces.size();
            face_slot.emplace(fid, idx);
            face::Face f;
            f.color = face::Color(0.75, 0.78, 0.82);
            m_faces.push_back(std::move(f));
        }
        else {
            idx = it->second;
        }
        auto &df = m_faces[idx];
        const double *p0 = tr.a;
        const double *p1 = tr.b;
        const double *p2 = tr.c;
        double nx = tr.n[0], ny = tr.n[1], nz = tr.n[2];

        size_t base = df.vertices.size();
        df.vertices.emplace_back((float)p0[0], (float)p0[1], (float)p0[2]);
        df.vertices.emplace_back((float)p1[0], (float)p1[1], (float)p1[2]);
        df.vertices.emplace_back((float)p2[0], (float)p2[1], (float)p2[2]);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.normals.emplace_back((float)nx, (float)ny, (float)nz);
        df.triangle_indices.emplace_back(base, base + 1, base + 2);

        uint64_t a = get_vid(p0[0], p0[1], p0[2]);
        uint64_t b = get_vid(p1[0], p1[1], p1[2]);
        uint64_t c = get_vid(p2[0], p2[1], p2[2]);
        if (a != b && b != c && c != a) {
            edge_cnt[{a, b}]++;
            edge_cnt[{b, c}]++;
            edge_cnt[{c, a}]++;
        }
    }

    int naked = 0;
    for (const auto &kv : edge_cnt) {
        DirEdgeKey rev{kv.first.b, kv.first.a};
        auto it = edge_cnt.find(rev);
        if (it == edge_cnt.end() || it->second != kv.second) {
            naked++;
        }
    }
    m_stats.naked_edges = naked;

    /* Extract TopoName-stabilized `m_edges` via verified x86-64 `brep_x64_toponame_*` */
    auto tn_tbl = brep_common::build_toponame_edge_table(ctx, m_shell_acc);
    m_stats.toponame_sorted_ok = tn_tbl.sorted_ok;
    m_stats.toponame_bsearch_ok = tn_tbl.bsearch_ok;
    m_edge_toponames.reserve(tn_tbl.edges.size());
    for (const auto &rec : tn_tbl.edges) {
        const auto &c = m_shell_acc.gcurves[rec.geom_curve_id];
        std::vector<DVec3> poly;
        poly.reserve(c.n_pts);
        for (uint32_t p = 0; p < c.n_pts; p++) {
            poly.push_back({c.pts_xyz[3 * p], c.pts_xyz[3 * p + 1], c.pts_xyz[3 * p + 2]});
        }
        m_edges.emplace(rec.edge_key, std::move(poly));
        m_edge_toponames.push_back(rec.name);
    }
    m_stats.n_edges = (uint32_t)m_edges.size();

    brep_mesh_free(&mesh);
}

void SolidModelVerified::export_stl(const std::filesystem::path &path) const
{
    std::ofstream out(path, std::ios::binary);
    char header[80] = "SolidModelVerified - Exact Algebraic B-Rep Kernel (Dune3D)";
    out.write(header, 80);
    uint32_t total_tris = 0;
    for (const auto &f : m_faces)
        total_tris += (uint32_t)f.triangle_indices.size();
    out.write(reinterpret_cast<const char *>(&total_tris), 4);
    uint16_t attr = 0;
    for (const auto &f : m_faces) {
        for (const auto &tri : f.triangle_indices) {
            auto [i0, i1, i2] = tri;
            float rec[12] = {
                    f.normals[i0].x,  f.normals[i0].y,  f.normals[i0].z,  f.vertices[i0].x,
                    f.vertices[i0].y, f.vertices[i0].z, f.vertices[i1].x, f.vertices[i1].y,
                    f.vertices[i1].z, f.vertices[i2].x, f.vertices[i2].y, f.vertices[i2].z,
            };
            out.write(reinterpret_cast<const char *>(rec), 48);
            out.write(reinterpret_cast<const char *>(&attr), 2);
        }
    }
}

bool SolidModelVerified::export_step(const std::filesystem::path &path, const char *part_name) const
{
    if (!m_has_acc)
        return false;
    return brep_common::export_step_ap214(&m_shell_acc, path.c_str(), part_name) == BREP_OK;
}

bool SolidModelVerified::export_step_ap242(const std::filesystem::path &path, const char *part_name) const
{
    if (!m_has_acc)
        return false;
    return brep_common::export_step_ap242(&m_shell_acc, path.c_str(), part_name) == BREP_OK;
}

} // namespace dune3d
