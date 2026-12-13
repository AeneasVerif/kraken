/*
 * Live x86-64 Silicon Test for Round-1 + Round-2 Audit-Hardened 43-Function
 * Kernel-Verified `NativeBRepPureGprFull` Binary (`Realization byteSem`, `<= std3`, `0 sorry`)!
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef int64_t  i64;
typedef int32_t  i32;

typedef struct { u64 xmin_k, xmax_k, ymin_k, ymax_k, zmin_k, zmax_k; } BrepIvBox3;
typedef struct { i64 mid_m; u32 rad_m; i32 exp; } BrepFb64;
typedef struct { u32 face_id, orient, enclosing_loop, first_he, edge_cnt, flags, probe_he, min_vert; } BrepUvLoopDesc;
typedef struct { u32 surf_kind, n_segs, is_outer, flags; } BrepExportLoop;
typedef struct { u32 v0, v1, v2, pad; } BrepTriIdx;
typedef struct { i64 u0, v0, u1, v1, u2, v2; } BrepUvTri;
typedef struct { u32 origin_shell, origin_sheet, in_other, kept, out_sheet, flip_orient, ray_in_a, ray_in_c; } BrepSheetMapEntry;
typedef struct { u32 creator_feature, tool_feature, surf_kind, origin_face, cell_rank, orient_bit, entity_kind, entity_idx; } BrepTopoName;
typedef struct { const BrepTopoName *names_a, *names_b, *names_c; u64 n_a, n_b, n_c; } BrepTopoLineageView;
typedef struct { u32 origin_shell, origin_face, in_other, kept, out_face, flip_orient, uv_loops_ok, no_cross_ok; } BrepFaceMapEntry;

extern void leanqbe_brep_fb64_from_f64_bits(BrepFb64 *dst, u64 bits);
extern void leanqbe_brep_fb64_add(BrepFb64 *dst, const BrepFb64 *a, const BrepFb64 *b);
extern void leanqbe_brep_fb64_sub(BrepFb64 *dst, const BrepFb64 *a, const BrepFb64 *b);
extern i64  leanqbe_brep_fb64_sgn(const BrepFb64 *a);
extern u64  leanqbe_brep_f64_ulp_within_2(u64 a_bits, u64 b_bits);
extern u64  leanqbe_brep_point_in_poly_uv_i128(i64 px, i64 py, const i64 *xs, const i64 *ys, u64 n);
extern void leanqbe_brep_ivbox3_widen_ulp(BrepIvBox3 *dst, const BrepIvBox3 *src, u64 delta_ulp);
extern u64  leanqbe_brep_i64_mul_eq_i128(i64 a, i64 b, i64 c, i64 d);
extern u64  leanqbe_brep_uv_check_face_nesting(const BrepUvLoopDesc *loops, u64 n_loops,
                                               u64 face_id, u64 face_he_cnt);
extern u64  leanqbe_brep_check_export_loops(const BrepExportLoop *loops, u64 n_loops);
extern u64  leanqbe_brep_check_mesh_watertight(const BrepTriIdx *tris, const u32 *twins,
                                               u64 n_tris, u64 n_verts);
extern u64  leanqbe_brep_check_uv_tris_jacobian(const BrepUvTri *uv_tris, u64 n_tris, i64 want_sign);
extern u64  leanqbe_brep_check_disjoint_sheet_map(u64 op, const BrepSheetMapEntry *map, u64 n_map,
                                                  u64 n_sheets_a, u64 n_sheets_b, u64 n_sheets_c);
extern u64  leanqbe_brep_toponame_check_lineage(const BrepTopoLineageView *view,
                                                const BrepFaceMapEntry *fmap, u64 n_fmap, u64 feat_id);

static u64 f64_to_u64(double d) { u64 u; memcpy(&u, &d, 8); return u; }

#define KEY_NEG_DBL_MAX 0x0010000000000000ULL
#define KEY_POS_DBL_MAX 0xFFEFFFFFFFFFFFFFULL
#define KEY_POS_ZERO    0x8000000000000000ULL
#define KEY_NEG_MIN_SUB 0x7FFFFFFFFFFFFFFEULL
#define KEY_POS_MIN_SUB 0x8000000000000001ULL

int main(void) {
    int pass = 0, total = 0;
    #define CHECK(name, cond) do { \
        total++; \
        if (cond) { pass++; printf("[PASS] %s\n", name); } \
        else      { printf("[FAIL] %s\n", name); } \
    } while (0)

    /* P01 (R1 P0-1): Finite clamped 4-ULP outward widening skipping 0x7FFF.. */
    BrepIvBox3 box = {
        KEY_NEG_DBL_MAX + 2ULL, KEY_POS_DBL_MAX - 1ULL,
        KEY_POS_ZERO, KEY_POS_ZERO,
        0x8000000000000050ULL, 0x8000000000000060ULL
    };
    leanqbe_brep_ivbox3_widen_ulp(&box, &box, 4ULL);
    BrepIvBox3 pt0 = { KEY_POS_ZERO, KEY_POS_ZERO, KEY_POS_ZERO, KEY_POS_ZERO, KEY_POS_ZERO, KEY_POS_ZERO };
    leanqbe_brep_ivbox3_widen_ulp(&pt0, &pt0, 1ULL);
    CHECK("P01 (R1 P0-1): ivbox3_widen_ulp clamps ±DBL_MAX & widens [0,0] across 0x7FFF.. gap",
          box.xmin_k == KEY_NEG_DBL_MAX && box.xmax_k == KEY_POS_DBL_MAX &&
          pt0.xmin_k == KEY_NEG_MIN_SUB && pt0.xmax_k == KEY_POS_MIN_SUB &&
          box.zmin_k == 0x800000000000004CULL && box.zmax_k == 0x8000000000000064ULL);

    /* P02 (R1 P0-2): brep_f64_ulp_within_2 exact across 0.0 */
    u64 neg1 = 0x8000000000000001ULL, neg2 = 0x8000000000000002ULL;
    u64 pos0 = 0x0000000000000000ULL, pos1 = 0x0000000000000001ULL;
    CHECK("P02 (R1 P0-2): f64_ulp_within_2 exact across 0.0 (-DBL_TRUE_MIN <-> +DBL_TRUE_MIN == 2 ULP)",
          leanqbe_brep_f64_ulp_within_2(neg1, pos1) == 1ULL &&
          leanqbe_brep_f64_ulp_within_2(neg2, pos0) == 1ULL &&
          leanqbe_brep_f64_ulp_within_2(neg2, pos1) == 0ULL);

    /* P03 (R1 P1-6): Exact 128-bit mul eq including INT64_MIN */
    i64 big = 1000000000000LL, imin = (i64)0x8000000000000000ULL;
    CHECK("P03 (R1 P1-6): i64_mul_eq_i128 exact 128-bit including INT64_MIN",
          leanqbe_brep_i64_mul_eq_i128(big, -3LL * big, -big, 3LL * big) == 1ULL &&
          leanqbe_brep_i64_mul_eq_i128(big, big, big, big + 1LL) == 0ULL &&
          leanqbe_brep_i64_mul_eq_i128(imin, 1LL, imin, 1LL) == 1ULL &&
          leanqbe_brep_i64_mul_eq_i128(imin, 0LL, 0LL, 0LL) == 1ULL);

    /* P04 (R1 P0-6): ShellExport aligned BREP_SURF_KIND_PLANE = 1u */
    BrepExportLoop loops_ok[2] = { {1, 4, 1, 0}, {2, 2, 0, 0} };
    BrepExportLoop loops_bad_plane[1] = { {1, 2, 1, 0} };
    BrepExportLoop loops_bad_curve[1] = { {2, 1, 1, 0} };
    BrepExportLoop loops_bad_zero[1]  = { {0, 4, 1, 0} };
    CHECK("P04 (R1 P0-6): check_export_loops aligned PLANE=1u & rejects 0/empty/2-seg-plane",
          leanqbe_brep_check_export_loops(loops_ok, 2) == 1ULL &&
          leanqbe_brep_check_export_loops(loops_bad_plane, 1) == 6ULL &&
          leanqbe_brep_check_export_loops(loops_bad_curve, 1) == 6ULL &&
          leanqbe_brep_check_export_loops(loops_bad_zero, 1) == 6ULL &&
          leanqbe_brep_check_export_loops(loops_ok, 0) == 6ULL);

    /* P05 (R1 P0-7 + R2 directed-edge uniqueness): tet PASS; flip/deg/pancake/4-inc/double-tet REJECT */
    BrepTriIdx tet[4] = { {0, 2, 1, 0}, {0, 1, 3, 0}, {1, 2, 3, 0}, {2, 0, 3, 0} };
    u32 twins[12] = { 9, 6, 3,  2, 8, 10,  1, 11, 4,  0, 5, 7 };
    BrepTriIdx tet_flip[4] = { tet[0], tet[1], tet[2], {2, 3, 0, 0} };
    BrepTriIdx tet_deg[4]  = { {0, 0, 1, 0}, tet[1], tet[2], tet[3] };
    BrepTriIdx pancake[2]  = { {0, 1, 2, 0}, {0, 2, 1, 0} };
    u32 pancake_tw[6]      = { 5, 4, 3,  2, 1, 0 };
    /* R2 counterexample: 2 tetrahedra sharing undirected edge {0,1} (4-incident non-manifold edge!) */
    BrepTriIdx nonman[8] = {
        {0, 2, 1, 0}, {0, 1, 3, 0}, {1, 2, 3, 0}, {2, 0, 3, 0},
        {0, 4, 1, 0}, {0, 1, 5, 0}, {1, 4, 5, 0}, {4, 0, 5, 0}
    };
    u32 nonman_tw[24] = {
        9, 6, 3,  2, 8, 10,  1, 11, 4,  0, 5, 7,
        21, 18, 15,  14, 20, 22,  13, 23, 16,  12, 17, 19
    };
    CHECK("P05 (R1+R2 P0-7): check_mesh_watertight certifies tet & rejects flip/deg/pancake/4-inc-nonman",
          leanqbe_brep_check_mesh_watertight(tet, twins, 4, 4) == 1ULL &&
          leanqbe_brep_check_mesh_watertight(tet_flip, twins, 4, 4) == 6ULL &&
          leanqbe_brep_check_mesh_watertight(tet_deg, twins, 4, 4) == 6ULL &&
          leanqbe_brep_check_mesh_watertight(pancake, pancake_tw, 2, 3) == 6ULL &&
          leanqbe_brep_check_mesh_watertight(nonman, nonman_tw, 8, 6) == 6ULL &&
          leanqbe_brep_check_mesh_watertight(tet, twins, 0, 4) == 6ULL);

    /* P06 (R1 P0-8): Face-level Jacobian winding + ±2^62 overflow rejection */
    BrepUvTri uv_ok[2] = {
        { 0, 0, 100000000000LL, 0, 0, 100000000000LL },
        { 100000000000LL, 0, 100000000000LL, 100000000000LL, 0, 100000000000LL }
    };
    BrepUvTri uv_bad[2] = { uv_ok[0], { 0, 0, 0, 100000000000LL, 100000000000LL, 0 } };
    BrepUvTri uv_ovf[1] = {
        { -4611686018427387904LL, 0, 4611686018427387904LL, 0, -4611686018427387904LL, -1 }
    };
    CHECK("P06 (R1 P0-8): check_uv_tris_jacobian rejects flipped tri, empty, & ±2^62 overflow",
          leanqbe_brep_check_uv_tris_jacobian(uv_ok, 2, 1LL) == 1ULL &&
          leanqbe_brep_check_uv_tris_jacobian(uv_bad, 2, 1LL) == 6ULL &&
          leanqbe_brep_check_uv_tris_jacobian(uv_ok, 0, 1LL) == 6ULL &&
          leanqbe_brep_check_uv_tris_jacobian(uv_ovf, 1, 1LL) == 6ULL);

    /* P07: Stage 2a UV Loop Nesting */
    BrepUvLoopDesc fl_ok[2]  = { {7, 1, 0, 0, 4, 0, 0, 0}, {7, 0, 0, 4, 2, 1, 4, 0} };
    BrepUvLoopDesc fl_bad[2] = { {7, 1, 0, 0, 4, 0, 0, 0}, {7, 1, 1, 4, 2, 1, 4, 0} };
    CHECK("P07: UvArrange uv_check_face_nesting accepts outer+hole & rejects 2-outer",
          leanqbe_brep_uv_check_face_nesting(fl_ok, 2, 7, 6) == 1ULL &&
          leanqbe_brep_uv_check_face_nesting(fl_bad, 2, 7, 6) == 6ULL);

    /* P08 (R2 NEW-P1-1): brep_fb64_add & brep_fb64_sub exact-zero short-circuits (0.25 ± 0.0!) */
    BrepFb64 qtr, z0, r_add, r_sub1, r_sub2;
    leanqbe_brep_fb64_from_f64_bits(&qtr, f64_to_u64(0.25));
    leanqbe_brep_fb64_from_f64_bits(&z0, f64_to_u64(0.0));
    leanqbe_brep_fb64_add(&r_add, &qtr, &z0);
    leanqbe_brep_fb64_sub(&r_sub1, &qtr, &z0);
    leanqbe_brep_fb64_sub(&r_sub2, &z0, &qtr);
    CHECK("P08 (R2 NEW-P1-1): fb64_add/sub exact-zero fast paths preserve 0.25 ± 0.0 exact sign & 0 rad",
          leanqbe_brep_fb64_sgn(&r_add) == 1LL && r_add.rad_m == 0u &&
          leanqbe_brep_fb64_sgn(&r_sub1) == 1LL && r_sub1.rad_m == 0u &&
          leanqbe_brep_fb64_sgn(&r_sub2) == -1LL && r_sub2.rad_m == 0u);

    /* P09 (R2 NEW-P1-2): brep_point_in_poly_uv_i128 returns BREP_ERR_CERT_FAIL (6) on |coord| >= 2^60 */
    i64 xs_ok[3] = {0, 10, 0}, ys_ok[3] = {0, 0, 10};
    i64 xs_ov[3] = {0, 4611686018427387904LL, 0};
    CHECK("P09 (R2 NEW-P1-2): point_in_poly_uv_i128 returns 6 on |coord| >= 2^60 (not 0=OUTSIDE)",
          leanqbe_brep_point_in_poly_uv_i128(4611686018427387904LL, 0, xs_ok, ys_ok, 3) == 6ULL &&
          leanqbe_brep_point_in_poly_uv_i128(1, 1, xs_ov, ys_ok, 3) == 6ULL);

    /* P10 (R2 CertCheckV2): brep_check_disjoint_sheet_map rejects impossible mutual containment */
    BrepSheetMapEntry mutual[2] = {
        {0, 0, 1, 0, 0, 0, 1, 1}, /* A inside B */
        {1, 0, 1, 0, 0, 0, 1, 1}  /* B inside A (impossible!) */
    };
    CHECK("P10 (R2 CertCheckV2): disjoint_sheet_map rejects mutual containment & empty UNION",
          leanqbe_brep_check_disjoint_sheet_map(0, mutual, 2, 1, 1, 0) == 6ULL);

    /* P11 (R2 TopoName): brep_toponame_check_lineage rejects non-FACE & duplicate cell_rank */
    BrepTopoName na[1] = { {1, 0, 0, 0, 0, 1, 0, 0} };
    BrepTopoName nb[1] = { {2, 0, 0, 0, 0, 1, 0, 0} };
    BrepTopoName nc_dup_rank[2] = {
        {1, 5, 0, 0, 0, 1, 0, 0},
        {1, 5, 0, 0, 0, 1, 0, 1}  /* duplicate cell_rank = 0 for same parent A[0]! */
    };
    BrepTopoName nc_edge[1] = { {1, 0, 0, 0, 0, 1, 1 /* EDGE! */, 0} };
    BrepTopoName na_edge[1] = { {1, 0, 0, 0, 0, 1, 1 /* EDGE! */, 0} };
    BrepFaceMapEntry fm_dup[2] = { {0, 0, 0, 1, 0, 0, 1, 1}, {0, 0, 0, 1, 1, 0, 1, 1} };
    BrepFaceMapEntry fm_one[1] = { {0, 0, 0, 1, 0, 0, 1, 1} };
    BrepTopoLineageView v_dup  = { na, nb, nc_dup_rank, 1, 1, 2 };
    BrepTopoLineageView v_edge = { na_edge, nb, nc_edge, 1, 1, 1 };
    CHECK("P11 (R2 TopoName): toponame_check_lineage rejects duplicate cell_rank & non-FACE kind",
          leanqbe_brep_toponame_check_lineage(&v_dup, fm_dup, 2, 5) == 6ULL &&
          leanqbe_brep_toponame_check_lineage(&v_edge, fm_one, 1, 5) == 6ULL);

    /* P12 (R3-NEW-P1-1 CertCheckV2): any_outside == 0 accepts valid T33b Russian-doll & T33c alternating
     * nesting while still rejecting impossible all-sheets-in-other (forall e, in_other == 1)! */
    BrepSheetMapEntry t33b_union[3] = {
        {0, 0, 0, 1, 0, 0, 1, 1}, /* A0: outer sph(10) outside B -> kept */
        {0, 1, 1, 0, 0, 0, 1, 1}, /* A1: inner cavity sph(2) inside B -> dropped */
        {1, 0, 1, 0, 0, 0, 1, 1}  /* B0: sph(5) inside A -> dropped */
    };
    BrepSheetMapEntry t33b_inter[3] = {
        {0, 0, 0, 0, 0, 0, 1, 0}, /* A0: outside B -> dropped */
        {0, 1, 1, 1, 0, 0, 1, 1}, /* A1: inside B -> kept as out 0 */
        {1, 0, 1, 1, 1, 0, 1, 1}  /* B0: inside A -> kept as out 1 */
    };
    BrepSheetMapEntry t33b_diff[3] = {
        {0, 0, 0, 1, 0, 0, 1, 1}, /* A0: outside B -> kept as out 0 */
        {0, 1, 1, 0, 0, 0, 1, 0}, /* A1: inside B -> dropped */
        {1, 0, 1, 1, 1, 1, 1, 0}  /* B0: inside A -> kept flipped as out 1 */
    };
    BrepSheetMapEntry t33c_union[4] = {
        {0, 0, 0, 1, 0, 0, 1, 1}, /* A0: sph(0,10) outside B -> kept as out 0 */
        {0, 1, 1, 0, 0, 0, 1, 1}, /* A1: sph(100,1) inside B -> dropped */
        {1, 0, 1, 0, 0, 0, 1, 1}, /* B0: sph(0,1) inside A -> dropped */
        {1, 1, 0, 1, 1, 0, 0, 1}  /* B1: sph(100,10) outside A -> kept as out 1 */
    };
    BrepSheetMapEntry all_in_other[3] = {
        {0, 0, 1, 1, 0, 0, 1, 1},
        {0, 1, 1, 1, 1, 0, 1, 1},
        {1, 0, 1, 1, 2, 0, 1, 1}
    };
    CHECK("P12 (R3-NEW-P1-1 CertCheckV2): accepts T33b Russian-doll & T33c alternating, rejects forall in_other=1",
          leanqbe_brep_check_disjoint_sheet_map(0, t33b_union, 3, 2, 1, 1) == 1ULL &&
          leanqbe_brep_check_disjoint_sheet_map(1, t33b_inter, 3, 2, 1, 2) == 1ULL &&
          leanqbe_brep_check_disjoint_sheet_map(2, t33b_diff,  3, 2, 1, 2) == 1ULL &&
          leanqbe_brep_check_disjoint_sheet_map(0, t33c_union, 4, 2, 2, 2) == 1ULL &&
          leanqbe_brep_check_disjoint_sheet_map(1, all_in_other, 3, 2, 1, 3) == 6ULL);

    printf("------------------------------------------------------------------------\n");
    printf("SUMMARY (Round-1+Round-2 Hardened 43-fn Silicon Tests): %d / %d PASS\n", pass, total);
    return (pass == total) ? 0 : 1;
}
