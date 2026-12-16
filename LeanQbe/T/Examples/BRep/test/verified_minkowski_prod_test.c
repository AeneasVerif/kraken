/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Phase 6 Wave P6-4 Kernel-Verified SysV x86-64 Silicon Unit Test Suite
 * (`verified_minkowski_prod_test.c`):
 *   Exercises ALL 14 exported kernel-verified symbols of `NativeBRepMinkowskiProd`
 *   (`verified_brep_minkowski_prod_x64.o`) directly on x86-64 silicon AND cross-checks
 *   every emitted `Bsp3D` tree with live verified `NativeBRepBsp3D` (`check_tree_wf` &
 *   `point_in_tree`) across dense 3D point grids plus adversarial/overflow/capacity cases!
 */
#define BREP_LINK_VERIFIED_X64_MINKP 1
#define BREP_LINK_VERIFIED_X64_BSP3D 1
#include "brep_minkowski_prod_proto.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BREP_OK           1ULL
#define BREP_ERR_CAPACITY 5ULL
#define BREP_ERR_CERT     6ULL

static int g_pass = 0;
static int g_total = 0;

static void chk(const char *name, bool cond) {
    g_total++;
    if (cond) {
        g_pass++;
        printf("[PASS] %s\n", name);
    } else {
        printf("[FAIL] %s\n", name);
    }
}

static void make_box_planes(BrepMinkPlane pls[6],
                            int64_t x0, int64_t x1,
                            int64_t y0, int64_t y1,
                            int64_t z0, int64_t z1) {
    pls[0] = (BrepMinkPlane){ -1,  0,  0,  x0 };
    pls[1] = (BrepMinkPlane){  1,  0,  0, -x1 };
    pls[2] = (BrepMinkPlane){  0, -1,  0,  y0 };
    pls[3] = (BrepMinkPlane){  0,  1,  0, -y1 };
    pls[4] = (BrepMinkPlane){  0,  0, -1,  z0 };
    pls[5] = (BrepMinkPlane){  0,  0,  1, -z1 };
}

/* Oracle: point inside intersection of planes (strictly inside=1, boundary=2, outside=0). */
static uint64_t oracle_hspace(const BrepMinkPlane *pls, size_t n,
                              int64_t x, int64_t y, int64_t z) {
    bool on_bndry = false;
    for (size_t i = 0; i < n; i++) {
        int64_t v = pls[i].a * x + pls[i].b * y + pls[i].c * z + pls[i].d;
        if (v > 0) return BREP_BSP3D_OUT;
        if (v == 0) on_bndry = true;
    }
    return on_bndry ? BREP_BSP3D_ON_BNDRY : BREP_BSP3D_IN;
}

static bool verify_grid_hspace(const BrepBsp3DNode *nodes, uint64_t n_nodes,
                               const BrepMinkPlane *pls, size_t n_pls,
                               int64_t lo, int64_t hi) {
    if (leanqbe_brep_bsp3d_check_tree_wf(nodes, n_nodes) != BREP_OK) return false;
    for (int64_t x = lo; x <= hi; x++) {
        for (int64_t y = lo; y <= hi; y++) {
            for (int64_t z = lo; z <= hi; z++) {
                uint64_t got = leanqbe_brep_bsp3d_point_in_tree(nodes, n_nodes, x, y, z);
                uint64_t exp = oracle_hspace(pls, n_pls, x, y, z);
                /* Note: Bsp3D stops at first boundary plane even if later plane is strictly > 0;
                 * for strict interior/exterior points (exp != ON_BNDRY && got != ON_BNDRY) must match! */
                if (exp == BREP_BSP3D_IN && got != BREP_BSP3D_IN) return false;
                if (got == BREP_BSP3D_IN && exp != BREP_BSP3D_IN) return false;
                if (exp == BREP_BSP3D_OUT && got == BREP_BSP3D_IN) return false;
            }
        }
    }
    return true;
}

int main(void) {
    printf("=== Phase 6 Wave P6-4 Verified x86-64 Silicon Unit Suite (14 Symbols) ===\n");

    /* 1. support_norm: L_inf, L_1, negative normals, zero normal, overflow, bad metric */
    {
        BrepMinkPlane p1 = { 3, -4, 12, -50 };
        BrepMinkPlane p_zero = { 0, 0, 0, 10 };
        BrepMinkPlane p_ovf = { BREP_MINKP_COORD_BOUND + 1, 0, 0, 0 };
        BrepMinkPlane p_dovf = { 1, 0, 0, BREP_MINKP_PLANE_D_BOUND + 1 };
        int64_t h_linf = leanqbe_brep_minkp_support_norm(&p1, BREP_MINKP_METRIC_LINF);
        int64_t h_l1   = leanqbe_brep_minkp_support_norm(&p1, BREP_MINKP_METRIC_L1);
        int64_t h_z    = leanqbe_brep_minkp_support_norm(&p_zero, BREP_MINKP_METRIC_LINF);
        int64_t h_ov   = leanqbe_brep_minkp_support_norm(&p_ovf, BREP_MINKP_METRIC_LINF);
        int64_t h_dov  = leanqbe_brep_minkp_support_norm(&p_dovf, BREP_MINKP_METRIC_LINF);
        int64_t h_badm = leanqbe_brep_minkp_support_norm(&p1, 2ULL);
        chk("S01: support_norm L_inf(3,-4,12)=19, L_1=12, fail-closed on zero/ovf/bad_mk",
            h_linf == 19 && h_l1 == 12 && h_z == -1 && h_ov == -1 && h_dov == -1 && h_badm == -1);
    }

    /* 2. offset_plane_linf: erode/dilate under L_inf & L_1, fail-closed on r<=0 / d_new ovf */
    {
        BrepMinkPlane in = { 1, 1, 1, -10 }, out = {0, 0, 0, 0};
        uint64_t r1 = leanqbe_brep_minkp_offset_plane_linf(&in, 2, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_ERODE, &out);
        bool ok1 = (r1 == BREP_OK && out.a == 1 && out.b == 1 && out.c == 1 && out.d == -4);
        uint64_t r2 = leanqbe_brep_minkp_offset_plane_linf(&in, 2, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_DILATE, &out);
        bool ok2 = (r2 == BREP_OK && out.d == -16);
        uint64_t r3 = leanqbe_brep_minkp_offset_plane_linf(&in, 2, BREP_MINKP_METRIC_L1, BREP_MINKP_DIR_ERODE, &out);
        bool ok3 = (r3 == BREP_OK && out.d == -8);
        BrepMinkPlane saved = out;
        uint64_t r4 = leanqbe_brep_minkp_offset_plane_linf(&in, 0, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_ERODE, &out);
        uint64_t r5 = leanqbe_brep_minkp_offset_plane_linf(&in, 2, 2ULL, BREP_MINKP_DIR_ERODE, &out);
        uint64_t r6 = leanqbe_brep_minkp_offset_plane_linf(&in, 2, BREP_MINKP_METRIC_LINF, 2ULL, &out);
        BrepMinkPlane near_ovf = { 100000, 100000, 100000, BREP_MINKP_PLANE_D_BOUND - 10 };
        uint64_t r7 = leanqbe_brep_minkp_offset_plane_linf(&near_ovf, 1000, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_ERODE, &out);
        bool unchanged = (memcmp(&out, &saved, sizeof(out)) == 0);
        chk("S02: offset_plane_linf erode/dilate L_inf+L_1 + fail-closed memory preservation",
            ok1 && ok2 && ok3 && r4 == BREP_ERR_CERT && r5 == BREP_ERR_CERT &&
            r6 == BREP_ERR_CERT && r7 == BREP_ERR_CERT && unchanged);
    }

    /* 3. check_offset_planes + 4. check_hspace_bounds + 5. build_hspace_bsp */
    {
        BrepMinkPlane pls[6];
        make_box_planes(pls, 0, 10, 0, 10, 0, 10);
        uint64_t rc_chk = leanqbe_brep_minkp_check_offset_planes(
            pls, 6ULL, 2, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_ERODE, 0ULL);
        uint64_t rc_n0 = leanqbe_brep_minkp_check_offset_planes(
            pls, 0ULL, 2, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_ERODE, 0ULL);
        BrepBsp3DVert wit_in  = { 5, 5, 5, 0 };
        BrepBsp3DVert wit_bd  = { 0, 5, 5, 0 };
        BrepBsp3DVert wit_out = { 11, 5, 5, 0 };
        uint64_t rc_wi = leanqbe_brep_minkp_check_hspace_bounds(pls, 6ULL, &wit_in);
        uint64_t rc_wb = leanqbe_brep_minkp_check_hspace_bounds(pls, 6ULL, &wit_bd);
        uint64_t rc_wo = leanqbe_brep_minkp_check_hspace_bounds(pls, 6ULL, &wit_out);

        BrepBsp3DNode nodes[16];
        BrepBsp3DBuf buf = { nodes, 7ULL, 0ULL, 0ULL };
        uint64_t rc_cap = leanqbe_brep_minkp_build_hspace_bsp(pls, 6ULL, &buf);
        buf.cap = 16ULL;
        uint64_t rc_bld = leanqbe_brep_minkp_build_hspace_bsp(pls, 6ULL, &buf);
        bool grid_ok = (rc_bld == BREP_OK && buf.count == 8ULL &&
                        verify_grid_hspace(nodes, buf.count, pls, 6u, -2, 12));
        chk("S03: check_offset_planes + check_hspace_bounds + build_hspace_bsp + Bsp3D grid",
            rc_chk == BREP_OK && rc_n0 == BREP_ERR_CERT &&
            rc_wi == BREP_OK && rc_wb == BREP_ERR_CERT && rc_wo == BREP_ERR_CERT &&
            rc_cap == BREP_ERR_CAPACITY && grid_ok);
    }

    /* 6. produce_erode_bsp (L_inf box + L_1 octahedron erosion of slanted simplex + open_mask) */
    {
        BrepMinkPlane boxp[6];
        make_box_planes(boxp, -6, 6, -6, 6, -6, 6);
        BrepBsp3DNode nodes[16];
        BrepBsp3DBuf buf = { nodes, 16ULL, 0ULL, 0ULL };
        uint64_t rc = leanqbe_brep_minkp_produce_erode_bsp(
            boxp, 6ULL, 2, BREP_MINKP_METRIC_LINF, 0ULL, &buf);
        BrepMinkPlane exp_p[6];
        make_box_planes(exp_p, -4, 4, -4, 4, -4, 4);
        bool g1 = (rc == BREP_OK && buf.count == 8ULL &&
                   verify_grid_hspace(nodes, buf.count, exp_p, 6u, -7, 7));

        /* Open top (+Z = bit 5) erosion: [-4,4]x[-4,4]x[-4,6] */
        uint64_t rc_op = leanqbe_brep_minkp_produce_erode_bsp(
            boxp, 6ULL, 2, BREP_MINKP_METRIC_LINF, 1ULL << 5, &buf);
        make_box_planes(exp_p, -4, 4, -4, 4, -4, 6);
        bool g2 = (rc_op == BREP_OK && buf.count == 8ULL &&
                   verify_grid_hspace(nodes, buf.count, exp_p, 6u, -7, 7));

        /* Tetrahedron {x>=0, y>=0, z>=0, x+y+z<=10} eroded by L_inf r=1 vs L_1 r=1 */
        BrepMinkPlane tet[4] = {
            { -1, 0, 0, 0 }, { 0, -1, 0, 0 }, { 0, 0, -1, 0 }, { 1, 1, 1, -10 }
        };
        uint64_t rc_ti = leanqbe_brep_minkp_produce_erode_bsp(
            tet, 4ULL, 1, BREP_MINKP_METRIC_LINF, 0ULL, &buf);
        /* For (1,1,1), h_linf = 3 -> d = -7; h_l1 = 1 -> d = -9! */
        bool ok_ti = (rc_ti == BREP_OK && buf.count == 6ULL && nodes[3].d == -7);
        uint64_t rc_t1 = leanqbe_brep_minkp_produce_erode_bsp(
            tet, 4ULL, 1, BREP_MINKP_METRIC_L1, 0ULL, &buf);
        bool ok_t1 = (rc_t1 == BREP_OK && buf.count == 6ULL && nodes[3].d == -9);
        chk("S04: produce_erode_bsp L_inf + open_mask + L_1 simplex exact shifts + Bsp3D grid",
            g1 && g2 && ok_ti && ok_t1);
    }

    /* 7. produce_dilate_box_bsp & 8. produce_dilate_conv_bsp */
    {
        BrepMinkBox b = { -2, 4, -1, 3, 0, 5 };
        BrepBsp3DNode nodes[16];
        BrepBsp3DBuf buf = { nodes, 7ULL, 0ULL, 0ULL };
        uint64_t rc_cap = leanqbe_brep_minkp_produce_dilate_box_bsp(&b, 2, &buf);
        buf.cap = 16ULL;
        uint64_t rc_ok = leanqbe_brep_minkp_produce_dilate_box_bsp(&b, 2, &buf);
        BrepMinkPlane exp_d[6];
        make_box_planes(exp_d, -4, 6, -3, 5, -2, 7);
        bool g_box = (rc_cap == BREP_ERR_CAPACITY && rc_ok == BREP_OK && buf.count == 8ULL &&
                      verify_grid_hspace(nodes, buf.count, exp_d, 6u, -6, 8));

        BrepMinkBox bad_b = { 5, 5, 0, 2, 0, 2 };
        BrepMinkBox ovf_b = { -BREP_MINKP_COORD_BOUND, 10, 0, 10, 0, 10 };
        uint64_t rc_deg = leanqbe_brep_minkp_produce_dilate_box_bsp(&bad_b, 1, &buf);
        uint64_t rc_ovf = leanqbe_brep_minkp_produce_dilate_box_bsp(&ovf_b, 1, &buf);

        BrepMinkPlane conv_p[6];
        make_box_planes(conv_p, -2, 4, -1, 3, 0, 5);
        uint64_t rc_conv = leanqbe_brep_minkp_produce_dilate_conv_bsp(
            conv_p, 6ULL, 2, BREP_MINKP_METRIC_LINF, &buf);
        bool g_conv = (rc_conv == BREP_OK && buf.count == 8ULL &&
                       verify_grid_hspace(nodes, buf.count, exp_d, 6u, -6, 8));
        chk("S05: produce_dilate_box_bsp + produce_dilate_conv_bsp + fail-closed degen/ovf/cap",
            g_box && rc_deg == BREP_ERR_CERT && rc_ovf == BREP_ERR_CERT && g_conv);
    }

    /* 9. make_edge_chamfer_plane, 10. make_corner_chamfer_plane, 11. produce_chamfer_bsp */
    {
        BrepMinkPlane boxp[6];
        make_box_planes(boxp, 0, 10, 0, 10, 0, 10);
        BrepMinkPlane ech = {0, 0, 0, 0}, cch = {0, 0, 0, 0};
        /* Edge (+X, +Z) with s1=1, s2=1, setback=3 -> x + z - 17 <= 0 */
        uint64_t re = leanqbe_brep_minkp_make_edge_chamfer_plane(&boxp[1], &boxp[5], 1, 1, 3, &ech);
        bool ok_e = (re == BREP_OK && ech.a == 1 && ech.b == 0 && ech.c == 1 && ech.d == -17);
        /* Opposite parallel faces (-X, +X) with s1=1, s2=1 cancel to normal (0,0,0) -> MUST FAIL CLOSED! */
        BrepMinkPlane bad_ch = {0, 0, 0, 0};
        uint64_t re_zero = leanqbe_brep_minkp_make_edge_chamfer_plane(&boxp[0], &boxp[1], 1, 1, 2, &bad_ch);
        /* Corner (+X, +Y, +Z) with setback=4 -> x + y + z - 26 <= 0 */
        uint64_t rc = leanqbe_brep_minkp_make_corner_chamfer_plane(&boxp[1], &boxp[3], &boxp[5], 4, &cch);
        bool ok_c = (rc == BREP_OK && cch.a == 1 && cch.b == 1 && cch.c == 1 && cch.d == -26);

        BrepMinkPlane ch_arr[2] = { ech, cch };
        BrepBsp3DNode nodes[16];
        BrepBsp3DBuf buf = { nodes, 16ULL, 0ULL, 0ULL };
        uint64_t rp = leanqbe_brep_minkp_produce_chamfer_bsp(boxp, 6ULL, ch_arr, 2ULL, &buf);
        BrepMinkPlane all8[8];
        memcpy(all8, boxp, sizeof(boxp));
        all8[6] = ech; all8[7] = cch;
        bool g_ch = (rp == BREP_OK && buf.count == 10ULL &&
                     verify_grid_hspace(nodes, buf.count, all8, 8u, -1, 11));
        /* Verify removed interior chamfer zone points (9,5,9) & (9,9,9) are strictly OUTSIDE,
         * while original edge/corner (10,5,10) & (10,10,10) lie on box splitting planes (not IN)! */
        uint64_t pt_e = leanqbe_brep_bsp3d_point_in_tree(nodes, buf.count, 9, 5, 9);
        uint64_t pt_c = leanqbe_brep_bsp3d_point_in_tree(nodes, buf.count, 9, 9, 9);
        uint64_t pt_v = leanqbe_brep_bsp3d_point_in_tree(nodes, buf.count, 10, 10, 10);
        uint64_t pt_in = leanqbe_brep_bsp3d_point_in_tree(nodes, buf.count, 5, 5, 5);
        chk("S06: make_edge/corner_chamfer_plane + produce_chamfer_bsp + zero-normal fail-closed",
            ok_e && re_zero == BREP_ERR_CERT && ok_c && g_ch &&
            pt_e == BREP_BSP3D_OUT && pt_c == BREP_BSP3D_OUT &&
            pt_v != BREP_BSP3D_IN && pt_in == BREP_BSP3D_IN);
    }

    /* 12. produce_shell_bsp (closed & open-top O(k) DAG!) + 13. check_pt_in_eroded + 14. check_shell_cavity_sep */
    {
        BrepMinkPlane boxp[6];
        make_box_planes(boxp, 0, 10, 0, 10, 0, 10);
        BrepBsp3DNode snodes[20];
        BrepBsp3DBuf sbuf = { snodes, 13ULL, 0ULL, 0ULL };
        uint64_t rcap = leanqbe_brep_minkp_produce_shell_bsp(
            boxp, 6ULL, 2, BREP_MINKP_METRIC_LINF, 0ULL, &sbuf);
        sbuf.cap = 20ULL;
        uint64_t rsh = leanqbe_brep_minkp_produce_shell_bsp(
            boxp, 6ULL, 2, BREP_MINKP_METRIC_LINF, 0ULL, &sbuf);
        bool wf_ok = (rcap == BREP_ERR_CAPACITY && rsh == BREP_OK && sbuf.count == 14ULL &&
                      leanqbe_brep_bsp3d_check_tree_wf(snodes, sbuf.count) == BREP_OK);

        /* Verify full 3D point grid against A \ (A (-) [-2,2]^3) = [0,10]^3 \ [2,8]^3 */
        bool grid_closed = wf_ok;
        for (int64_t x = -1; x <= 11 && grid_closed; x++) {
            for (int64_t y = -1; y <= 11 && grid_closed; y++) {
                for (int64_t z = -1; z <= 11 && grid_closed; z++) {
                    bool on_plane =
                        (x == 0 || x == 2 || x == 8 || x == 10 ||
                         y == 0 || y == 2 || y == 8 || y == 10 ||
                         z == 0 || z == 2 || z == 8 || z == 10);
                    if (on_plane) continue;
                    bool in_out = (x > 0 && x < 10 && y > 0 && y < 10 && z > 0 && z < 10);
                    bool in_cav = (x > 2 && x < 8 && y > 2 && y < 8 && z > 2 && z < 8);
                    uint64_t got = leanqbe_brep_bsp3d_point_in_tree(snodes, sbuf.count, x, y, z);
                    uint64_t exp = (in_out && !in_cav) ? BREP_BSP3D_IN : BREP_BSP3D_OUT;
                    if (got != exp) grid_closed = false;
                }
            }
        }

        /* Open-top (+Z = bit 5) shell: [0,10]^3 \ ([2,8]x[2,8]x[2,10]) */
        uint64_t rsh_op = leanqbe_brep_minkp_produce_shell_bsp(
            boxp, 6ULL, 2, BREP_MINKP_METRIC_LINF, 1ULL << 5, &sbuf);
        bool grid_open = (rsh_op == BREP_OK && sbuf.count == 14ULL &&
                          leanqbe_brep_bsp3d_check_tree_wf(snodes, sbuf.count) == BREP_OK);
        /* Point (5,5,9) is in the open top cavity -> MUST be OUTSIDE!
         * Point (5,5,1) is in the bottom wall -> MUST be INSIDE! */
        if (grid_open) {
            if (leanqbe_brep_bsp3d_point_in_tree(snodes, sbuf.count, 5, 5, 9) != BREP_BSP3D_OUT)
                grid_open = false;
            if (leanqbe_brep_bsp3d_point_in_tree(snodes, sbuf.count, 5, 5, 1) != BREP_BSP3D_IN)
                grid_open = false;
            if (leanqbe_brep_bsp3d_point_in_tree(snodes, sbuf.count, 1, 5, 9) != BREP_BSP3D_IN)
                grid_open = false;
        }

        /* 13. check_pt_in_eroded & 14. check_shell_cavity_sep */
        BrepMinkShellParams sp_non = { 2, BREP_MINKP_METRIC_LINF, 0ULL, 0ULL };
        BrepMinkShellParams sp_str = { 2, BREP_MINKP_METRIC_LINF, 0ULL, 1ULL };
        BrepBsp3DVert v_mid = { 5, 5, 5, 0 };
        BrepBsp3DVert v_cor = { 2, 2, 2, 0 };
        BrepBsp3DVert v_bad = { 1, 5, 5, 0 };
        uint64_t p_ms = leanqbe_brep_minkp_check_pt_in_eroded(boxp, 6ULL, &v_mid, &sp_str);
        uint64_t p_cs = leanqbe_brep_minkp_check_pt_in_eroded(boxp, 6ULL, &v_cor, &sp_str);
        uint64_t p_cn = leanqbe_brep_minkp_check_pt_in_eroded(boxp, 6ULL, &v_cor, &sp_non);
        uint64_t p_bn = leanqbe_brep_minkp_check_pt_in_eroded(boxp, 6ULL, &v_bad, &sp_non);

        BrepBsp3DVert cverts[8] = {
            {2,2,2,0}, {8,2,2,0}, {2,8,2,0}, {8,8,2,0},
            {2,2,8,0}, {8,2,8,0}, {2,8,8,0}, {8,8,8,0}
        };
        uint64_t sep_ok = leanqbe_brep_minkp_check_shell_cavity_sep(boxp, 6ULL, cverts, 8ULL, &sp_non);
        cverts[7].x = 9; /* Violates wall thickness on +X! */
        uint64_t sep_bad = leanqbe_brep_minkp_check_shell_cavity_sep(boxp, 6ULL, cverts, 8ULL, &sp_non);
        uint64_t sep_n0 = leanqbe_brep_minkp_check_shell_cavity_sep(boxp, 6ULL, cverts, 0ULL, &sp_non);

        chk("S07: produce_shell_bsp (closed+open-top 3D grid) + check_pt_in_eroded + cavity_sep",
            grid_closed && grid_open &&
            p_ms == BREP_OK && p_cs == BREP_ERR_CERT && p_cn == BREP_OK && p_bn == BREP_ERR_CERT &&
            sep_ok == BREP_OK && sep_bad == BREP_ERR_CERT && sep_n0 == BREP_ERR_CERT);
    }

    /* 8. Adversarial extreme inputs: INT64_MIN, UINT64_MAX, -(2^18+1), r<0, collapsing erosion, 12-edge chamfer */
    {
        BrepMinkPlane p_imin = { INT64_MIN, 0, 0, 0 };
        BrepMinkPlane p_nmin = { -(BREP_MINKP_COORD_BOUND + 1), 0, 0, 0 };
        BrepMinkPlane p_dmin = { 1, 0, 0, INT64_MIN };
        int64_t h1 = leanqbe_brep_minkp_support_norm(&p_imin, BREP_MINKP_METRIC_LINF);
        int64_t h2 = leanqbe_brep_minkp_support_norm(&p_nmin, BREP_MINKP_METRIC_L1);
        int64_t h3 = leanqbe_brep_minkp_support_norm(&p_dmin, BREP_MINKP_METRIC_LINF);
        int64_t h4 = leanqbe_brep_minkp_support_norm(&p_imin, UINT64_MAX);

        BrepMinkPlane boxp[6];
        make_box_planes(boxp, 0, 10, 0, 10, 0, 10);
        BrepMinkPlane out_p = { 7, 8, 9, 10 };
        uint64_t r_neg = leanqbe_brep_minkp_offset_plane_linf(
            &boxp[0], -1, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_ERODE, &out_p);
        uint64_t r_imin = leanqbe_brep_minkp_offset_plane_linf(
            &boxp[0], INT64_MIN, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_ERODE, &out_p);
        uint64_t r_umax = leanqbe_brep_minkp_check_offset_planes(
            boxp, UINT64_MAX, 1, BREP_MINKP_METRIC_LINF, BREP_MINKP_DIR_ERODE, 0ULL);

        /* Erosion collapsing [0,10]^3 to empty at r=6: center (5,5,5) MUST fail check_pt_in_eroded */
        BrepMinkShellParams sp_col = { 6, BREP_MINKP_METRIC_LINF, 0ULL, 0ULL };
        BrepBsp3DVert center = { 5, 5, 5, 0 };
        uint64_t r_col = leanqbe_brep_minkp_check_pt_in_eroded(boxp, 6ULL, &center, &sp_col);

        /* All 12 edges chamfered by setback=2 on [0,10]^3: 6+12+2 = 20 BSP nodes */
        static const int pairs[12][2] = {
            {0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,4},{1,5},{2,4},{2,5},{3,4},{3,5}
        };
        BrepMinkPlane ch12[12];
        bool mk12_ok = true;
        for (int i = 0; i < 12; i++) {
            if (leanqbe_brep_minkp_make_edge_chamfer_plane(
                    &boxp[pairs[i][0]], &boxp[pairs[i][1]], 1, 1, 2, &ch12[i]) != BREP_OK)
                mk12_ok = false;
        }
        BrepBsp3DNode nodes24[24];
        BrepBsp3DBuf buf24 = { nodes24, 19ULL, 0ULL, 0ULL };
        uint64_t r12_cap = leanqbe_brep_minkp_produce_chamfer_bsp(boxp, 6ULL, ch12, 12ULL, &buf24);
        buf24.cap = 24ULL;
        uint64_t r12_ok = leanqbe_brep_minkp_produce_chamfer_bsp(boxp, 6ULL, ch12, 12ULL, &buf24);
        BrepMinkPlane all18[18];
        memcpy(all18, boxp, sizeof(boxp));
        memcpy(all18 + 6, ch12, sizeof(ch12));
        bool g12 = (mk12_ok && r12_cap == BREP_ERR_CAPACITY && r12_ok == BREP_OK &&
                    buf24.count == 20ULL &&
                    verify_grid_hspace(nodes24, buf24.count, all18, 18u, -1, 11));

        chk("S08: adversarial INT64_MIN/UINT64_MAX/-(2^18+1)/r<0/collapse + 12-edge chamfer grid",
            h1 == -1 && h2 == -1 && h3 == -1 && h4 == -1 &&
            r_neg == BREP_ERR_CERT && r_imin == BREP_ERR_CERT && r_umax == BREP_ERR_CERT &&
            out_p.a == 7 && r_col == BREP_ERR_CERT && g12);
    }

    printf("==========================================================================\n");
    printf("VERIFIED MINKOWSKI PROD X86-64 SILICON SUITE: %d / %d PASS\n", g_pass, g_total);
    printf("==========================================================================\n");
    return (g_pass == g_total) ? 0 : 1;
}
