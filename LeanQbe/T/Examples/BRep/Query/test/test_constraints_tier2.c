/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

#include "../runtime/constraints_solve.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg)                                                      \
    do {                                                                      \
        if (!(cond)) {                                                        \
            fprintf(stderr, "  FAIL [%s:%d]: %s\n", __FILE__, __LINE__, msg); \
            return 0;                                                         \
        }                                                                     \
    } while (0)

static BqRat R(int64_t n, int64_t d) {
    return bq_rat_make(n, d);
}

static BqRat I(int64_t n) {
    return bq_rat_from_i64(n);
}

/* C01: Line cap Line exact rational intersection + parallel/coincident rejection */
static int test_c01_line_line(void) {
    /* 3x + 2y - 1 == 0 and 5x - 7y - 2 == 0 => x = 11/31, y = -1/31 */
    BqConstraint cs[2] = {
        bq_c_line_eq(I(3), I(2), I(-1)),
        bq_c_line_eq(I(5), I(-7), I(-2)),
    };
    BqPt2 pts[2];
    size_t n = 99U;
    CHECK(bq_solve_2d(cs, 2U, pts, 2U, &n) == 1, "C01 solve_2d well-posed");
    CHECK(n == 1U, "C01 unique intersection");
    CHECK(pts[0].d == 1ULL, "C01 pure Q");
    CHECK(bq_rat_eq(pts[0].x0, R(11, 31)) && bq_rat_eq(pts[0].x1, I(0)), "C01 x == 11/31");
    CHECK(bq_rat_eq(pts[0].y0, R(-1, 31)) && bq_rat_eq(pts[0].y1, I(0)), "C01 y == -1/31");

    BqPt2 the_pt;
    CHECK(bq_the_point_2d(cs, 2U, &the_pt) == 1, "C01 thePoint returns 1");
    CHECK(bq_pt2_eq(&the_pt, &pts[0]), "C01 thePoint matches solve_2d");

    /* Parallel distinct lines: x + y == 0 and x + y - 1 == 0 => rejected (0) */
    BqConstraint par[2] = {
        bq_c_line_eq(I(1), I(1), I(0)),
        bq_c_line_eq(I(1), I(1), I(-1)),
    };
    CHECK(bq_solve_2d(par, 2U, pts, 2U, &n) == 0, "C01 parallel lines rejected");
    CHECK(bq_the_point_2d(par, 2U, &the_pt) == 0, "C01 parallel thePoint == 0");

    /* Coincident lines: x + y - 1 == 0 and 2x + 2y - 2 == 0 => rejected (0) */
    BqConstraint coinc[2] = {
        bq_c_line_eq(I(1), I(1), I(-1)),
        bq_c_line_eq(I(2), I(2), I(-2)),
    };
    CHECK(bq_solve_2d(coinc, 2U, pts, 2U, &n) == 0, "C01 coincident lines rejected");
    CHECK(bq_the_point_2d(coinc, 2U, &the_pt) == 0, "C01 coincident thePoint == 0");
    return 1;
}

/* C02: Line cap Circle yielding 2 irrational roots in Q(sqrt(2)) */
static int test_c02_line_circle_sqrt2(void) {
    /* x^2 + y^2 == 400 and y - x == 0 => (-10*sqrt(2), -10*sqrt(2)), (+10*sqrt(2), +10*sqrt(2)) */
    BqConstraint cs[2] = {
        bq_c_circle_eq(I(0), I(0), I(400)),
        bq_c_line_eq(I(-1), I(1), I(0)),
    };
    BqPt2 pts[2];
    size_t n = 0U;
    CHECK(bq_solve_2d(cs, 2U, pts, 2U, &n) == 1, "C02 solve_2d ok");
    CHECK(n == 2U, "C02 yields 2 roots");
    CHECK(pts[0].d == 2ULL && pts[1].d == 2ULL, "C02 d == 2");
    CHECK(bq_rat_eq(pts[0].x0, I(0)) && bq_rat_eq(pts[0].x1, I(-10)), "C02 pt0.x == -10*sqrt(2)");
    CHECK(bq_rat_eq(pts[0].y0, I(0)) && bq_rat_eq(pts[0].y1, I(-10)), "C02 pt0.y == -10*sqrt(2)");
    CHECK(bq_rat_eq(pts[1].x0, I(0)) && bq_rat_eq(pts[1].x1, I(10)), "C02 pt1.x == +10*sqrt(2)");
    CHECK(bq_rat_eq(pts[1].y0, I(0)) && bq_rat_eq(pts[1].y1, I(10)), "C02 pt1.y == +10*sqrt(2)");
    CHECK(bq_pt2_cmp(&pts[0], &pts[1]) < 0, "C02 sorted lexicographically");
    return 1;
}

/* C03: Line cap Circle yielding 2 irrational roots in Q(sqrt(5)) + squarefree & cross-d cmp */
static int test_c03_line_circle_sqrt5(void) {
    uint64_t sq = 0ULL;
    CHECK(bq_squarefree_u64(20ULL, &sq) == 5ULL && sq == 2ULL, "C03 squarefree(20) == 5 * 2^2");
    CHECK(bq_squarefree_u64(400ULL, &sq) == 1ULL && sq == 20ULL, "C03 squarefree(400) == 1 * 20^2");
    CHECK(bq_squarefree_u64(2ULL * 1000000007ULL * 1000000007ULL, &sq) == 2ULL &&
              sq == 1000000007ULL,
          "C03 squarefree(2 * p^2) exact for large 64-bit");

    /* x^2 + y^2 == 400 and 2y - x == 0 => (-8*sqrt(5), -4*sqrt(5)), (+8*sqrt(5), +4*sqrt(5)) */
    BqConstraint cs[2] = {
        bq_c_circle_eq(I(0), I(0), I(400)),
        bq_c_line_eq(I(-1), I(2), I(0)),
    };
    BqPt2 pts[2];
    size_t n = 0U;
    CHECK(bq_solve_2d(cs, 2U, pts, 2U, &n) == 1, "C03 solve_2d ok");
    CHECK(n == 2U, "C03 yields 2 roots");
    CHECK(pts[0].d == 5ULL && pts[1].d == 5ULL, "C03 d == 5");
    CHECK(bq_rat_eq(pts[0].x0, I(0)) && bq_rat_eq(pts[0].x1, I(-8)), "C03 pt0.x == -8*sqrt(5)");
    CHECK(bq_rat_eq(pts[0].y0, I(0)) && bq_rat_eq(pts[0].y1, I(-4)), "C03 pt0.y == -4*sqrt(5)");
    CHECK(bq_rat_eq(pts[1].x0, I(0)) && bq_rat_eq(pts[1].x1, I(8)), "C03 pt1.x == +8*sqrt(5)");
    CHECK(bq_rat_eq(pts[1].y0, I(0)) && bq_rat_eq(pts[1].y1, I(4)), "C03 pt1.y == +4*sqrt(5)");

    /* Cross-d comparison: 10*sqrt(2) = sqrt(200) < 8*sqrt(5) = sqrt(320) */
    BqPt2 p_sqrt2 = {2ULL, I(0), I(10), I(0), I(10), 0.0, 0.0};
    CHECK(bq_pt2_cmp(&p_sqrt2, &pts[1]) < 0, "C03 10*sqrt(2) < 8*sqrt(5) across different d");
    CHECK(bq_quad_sgn(I(-10), I(7), 2ULL) == -1, "C03 -10 + 7*sqrt(2) < 0");
    CHECK(bq_quad_sgn(I(-10), I(8), 2ULL) == 1, "C03 -10 + 8*sqrt(2) > 0");
    CHECK(bq_quad_sgn(I(-6), I(3), 4ULL) == 0, "C03 -6 + 3*sqrt(4) == 0");
    return 1;
}

/* C04: thePoint disambiguating C02 / C03 via LEFT_OF, RIGHT_OF, SAME_SIDE */
static int test_c04_the_point_disambiguate(void) {
    /* Disambiguate C02 (y == x on circle r=20) using LEFT_OF (0,0) -> (-1,1):
     * orient2d(p, (0,0), (-1,1)) = (-1)*y - (1)*x = -(x + y) > 0 => selects (-10*sqrt(2), -10*sqrt(2)) */
    BqConstraint cs_left[3] = {
        bq_c_circle_eq(I(0), I(0), I(400)),
        bq_c_line_eq(I(-1), I(1), I(0)),
        bq_c_left_of(I(0), I(0), I(-1), I(1)),
    };
    BqPt2 pt;
    CHECK(bq_the_point_2d(cs_left, 3U, &pt) == 1, "C04 LEFT_OF selects unique point");
    CHECK(pt.d == 2ULL && bq_rat_eq(pt.x1, I(-10)) && bq_rat_eq(pt.y1, I(-10)),
          "C04 LEFT_OF selected (-10*sqrt(2), -10*sqrt(2))");

    /* RIGHT_OF the same directed line selects (+10*sqrt(2), +10*sqrt(2)) */
    cs_left[2] = bq_c_right_of(I(0), I(0), I(-1), I(1));
    CHECK(bq_the_point_2d(cs_left, 3U, &pt) == 1, "C04 RIGHT_OF selects unique point");
    CHECK(pt.d == 2ULL && bq_rat_eq(pt.x1, I(10)) && bq_rat_eq(pt.y1, I(10)),
          "C04 RIGHT_OF selected (+10*sqrt(2), +10*sqrt(2))");

    /* Disambiguate C03 (2y - x == 0 on circle r=20) using SAME_SIDE of y-axis as (5, 0) */
    BqConstraint cs_same[3] = {
        bq_c_circle_eq(I(0), I(0), I(400)),
        bq_c_line_eq(I(-1), I(2), I(0)),
        bq_c_same_side(I(0), I(0), I(0), I(1), I(5), I(0)),
    };
    CHECK(bq_the_point_2d(cs_same, 3U, &pt) == 1, "C04 SAME_SIDE selects unique point");
    CHECK(pt.d == 5ULL && bq_rat_eq(pt.x1, I(8)) && bq_rat_eq(pt.y1, I(4)),
          "C04 SAME_SIDE selected (+8*sqrt(5), +4*sqrt(5))");
    return 1;
}

/* C05: Negative thePoint tests (ambiguous, inconsistent, underconstrained) */
static int test_c05_negative_the_point(void) {
    BqPt2 pt;
    BqPt2 pts[2];
    size_t n = 99U;

    /* Ambiguous: 2 solutions without disambiguator */
    BqConstraint ambig[2] = {
        bq_c_circle_eq(I(0), I(0), I(400)),
        bq_c_line_eq(I(-1), I(1), I(0)),
    };
    CHECK(bq_solve_2d(ambig, 2U, pts, 2U, &n) == 1 && n == 2U, "C05 ambiguous solve_2d == 1, n=2");
    CHECK(bq_the_point_2d(ambig, 2U, &pt) == 0, "C05 ambiguous thePoint == 0");

    /* Inconsistent (0 solutions): line misses circle */
    BqConstraint miss[2] = {
        bq_c_circle_eq(I(0), I(0), I(400)),
        bq_c_line_eq(I(1), I(0), I(-30)),
    };
    CHECK(bq_solve_2d(miss, 2U, pts, 2U, &n) == 1 && n == 0U, "C05 miss solve_2d == 1, n=0");
    CHECK(bq_the_point_2d(miss, 2U, &pt) == 0, "C05 miss thePoint == 0");

    /* Inconsistent (0 solutions): contradicting halfspace */
    BqConstraint contra[3] = {
        bq_c_line_eq(I(1), I(0), I(0)),
        bq_c_line_eq(I(0), I(1), I(0)),
        bq_c_halfspace(BQ_C_HALFSPACE_GT, I(1), I(0), I(-1)), /* x > 1 contradicts (0, 0) */
    };
    CHECK(bq_solve_2d(contra, 3U, pts, 2U, &n) == 1 && n == 0U, "C05 contra solve_2d == 1, n=0");
    CHECK(bq_the_point_2d(contra, 3U, &pt) == 0, "C05 contra thePoint == 0");

    /* Underconstrained: 1 line only, 1 circle only, 0 constraints */
    BqConstraint one_line[1] = { bq_c_line_eq(I(1), I(-1), I(0)) };
    CHECK(bq_solve_2d(one_line, 1U, pts, 2U, &n) == 0, "C05 1 line underconstrained");
    CHECK(bq_the_point_2d(one_line, 1U, &pt) == 0, "C05 1 line thePoint == 0");

    BqConstraint one_circ[1] = { bq_c_circle_eq(I(0), I(0), I(100)) };
    CHECK(bq_solve_2d(one_circ, 1U, pts, 2U, &n) == 0, "C05 1 circle underconstrained");
    CHECK(bq_the_point_2d(one_circ, 1U, &pt) == 0, "C05 1 circle thePoint == 0");

    CHECK(bq_solve_2d(NULL, 0U, pts, 2U, &n) == 0, "C05 empty underconstrained");
    return 1;
}

/* C06: Circle cap Circle (Q(sqrt(3)) equilateral apexes + LEFT_OF + tangent + concentric) */
static int test_c06_circle_circle(void) {
    /* (0,0, r=10) cap (10,0, r=10) => (5, -5*sqrt(3)), (5, +5*sqrt(3)) */
    BqConstraint cs[2] = {
        bq_c_circle_eq(I(0), I(0), I(100)),
        bq_c_circle_eq(I(10), I(0), I(100)),
    };
    BqPt2 pts[2];
    size_t n = 0U;
    CHECK(bq_solve_2d(cs, 2U, pts, 2U, &n) == 1 && n == 2U, "C06 two apexes found");
    CHECK(pts[0].d == 3ULL && pts[1].d == 3ULL, "C06 d == 3");
    CHECK(bq_rat_eq(pts[0].x0, I(5)) && bq_rat_eq(pts[0].x1, I(0)) &&
              bq_rat_eq(pts[0].y0, I(0)) && bq_rat_eq(pts[0].y1, I(-5)),
          "C06 pt0 == (5, -5*sqrt(3))");
    CHECK(bq_rat_eq(pts[1].x0, I(5)) && bq_rat_eq(pts[1].x1, I(0)) &&
              bq_rat_eq(pts[1].y0, I(0)) && bq_rat_eq(pts[1].y1, I(5)),
          "C06 pt1 == (5, +5*sqrt(3))");

    /* Disambiguate with LEFT_OF (0,0) -> (10,0) => unique (5, +5*sqrt(3)) */
    BqConstraint cs_left[3] = {
        cs[0], cs[1], bq_c_left_of(I(0), I(0), I(10), I(0)),
    };
    BqPt2 apex;
    CHECK(bq_the_point_2d(cs_left, 3U, &apex) == 1, "C06 LEFT_OF unique apex");
    CHECK(bq_pt2_eq(&apex, &pts[1]), "C06 apex == (5, +5*sqrt(3))");

    /* Tangent single-point Circle cap Circle: (0,0, r=10) cap (20,0, r=10) => unique (10, 0) */
    BqConstraint tang[2] = {
        bq_c_circle_eq(I(0), I(0), I(100)),
        bq_c_circle_eq(I(20), I(0), I(100)),
    };
    BqPt2 tpt;
    CHECK(bq_the_point_2d(tang, 2U, &tpt) == 1, "C06 tangent unique point");
    CHECK(tpt.d == 1ULL && bq_rat_eq(tpt.x0, I(10)) && bq_rat_eq(tpt.y0, I(0)),
          "C06 tangent == (10, 0)");

    /* Concentric circles rejected */
    BqConstraint conc[2] = {
        bq_c_circle_eq(I(0), I(0), I(100)),
        bq_c_circle_eq(I(0), I(0), I(25)),
    };
    CHECK(bq_solve_2d(conc, 2U, pts, 2U, &n) == 0, "C06 concentric circles rejected");

    /* Disjoint non-concentric circles => well-posed empty set */
    BqConstraint disj[2] = {
        bq_c_circle_eq(I(0), I(0), I(100)),
        bq_c_circle_eq(I(30), I(0), I(100)),
    };
    CHECK(bq_solve_2d(disj, 2U, pts, 2U, &n) == 1 && n == 0U, "C06 disjoint circles empty");
    return 1;
}

/* C07: BQ_C_BETWEEN exact collinear segment test */
static int test_c07_between(void) {
    /* Segment (0, 0) -> (10, 10) intersected with x + y - 10 == 0 => interior (5, 5) passes */
    BqConstraint cs_in[2] = {
        bq_c_between(I(0), I(0), I(10), I(10)),
        bq_c_line_eq(I(1), I(1), I(-10)),
    };
    BqPt2 pt;
    CHECK(bq_the_point_2d(cs_in, 2U, &pt) == 1, "C07 interior (5,5) passes");
    CHECK(pt.d == 1ULL && bq_rat_eq(pt.x0, I(5)) && bq_rat_eq(pt.y0, I(5)), "C07 == (5,5)");

    /* Circle (0, 0, r^2 = 50) + BETWEEN((0,0), (10,10)) => unique (5, 5) via implicit line */
    BqConstraint cs_circ[2] = {
        bq_c_circle_eq(I(0), I(0), I(50)),
        bq_c_between(I(0), I(0), I(10), I(10)),
    };
    CHECK(bq_the_point_2d(cs_circ, 2U, &pt) == 1, "C07 circle + between selects (5,5)");
    CHECK(bq_rat_eq(pt.x0, I(5)) && bq_rat_eq(pt.y0, I(5)), "C07 circle+between == (5,5)");

    /* Endpoint (0, 0) rejected (strictly between) */
    BqConstraint cs_end0[3] = {
        bq_c_line_eq(I(1), I(0), I(0)),
        bq_c_line_eq(I(0), I(1), I(0)),
        bq_c_between(I(0), I(0), I(10), I(10)),
    };
    size_t n = 99U;
    CHECK(bq_solve_2d(cs_end0, 3U, &pt, 1U, &n) == 1 && n == 0U, "C07 endpoint (0,0) rejected");

    /* Endpoint (10, 10) rejected */
    BqConstraint cs_end1[3] = {
        bq_c_line_eq(I(1), I(0), I(-10)),
        bq_c_line_eq(I(0), I(1), I(-10)),
        bq_c_between(I(0), I(0), I(10), I(10)),
    };
    CHECK(bq_solve_2d(cs_end1, 3U, &pt, 1U, &n) == 1 && n == 0U, "C07 endpoint (10,10) rejected");

    /* Exterior collinear (15, 15) rejected */
    BqConstraint cs_ext[3] = {
        bq_c_line_eq(I(1), I(0), I(-15)),
        bq_c_line_eq(I(0), I(1), I(-15)),
        bq_c_between(I(0), I(0), I(10), I(10)),
    };
    CHECK(bq_solve_2d(cs_ext, 3U, &pt, 1U, &n) == 1 && n == 0U, "C07 exterior (15,15) rejected");

    /* Off-line (5, 6) rejected */
    BqConstraint cs_off[3] = {
        bq_c_line_eq(I(1), I(0), I(-5)),
        bq_c_line_eq(I(0), I(1), I(-6)),
        bq_c_between(I(0), I(0), I(10), I(10)),
    };
    CHECK(bq_solve_2d(cs_off, 3U, &pt, 1U, &n) == 1 && n == 0U, "C07 off-line (5,6) rejected");
    return 1;
}

/* ---- 1D #validRange Predicates ---- */

__extension__ typedef __int128 t_i128;

static int pred_open_0_20(int64_t num, int64_t den, void *user) {
    (void)user;
    return num > 0 && num < 20 * den;
}

static int pred_open_2_p2_5(int64_t num, int64_t den, void *user) {
    (void)user;
    t_i128 n2 = (t_i128)num * (t_i128)num;
    t_i128 d2 = (t_i128)den * (t_i128)den;
    return n2 > 2 * d2 && n2 < 5 * d2;
}

static int pred_open_0_20_punct5(int64_t num, int64_t den, void *user) {
    (void)user;
    return num > 0 && num < 20 * den && num != 5 * den;
}

static int pred_closed_0_20(int64_t num, int64_t den, void *user) {
    (void)user;
    return num >= 0 && num <= 20 * den;
}

static int pred_cubic_third_sqrt2(int64_t num, int64_t den, void *user) {
    (void)user;
    /* 1/3 <= p < sqrt(2) (for p > 0) */
    t_i128 n = (t_i128)num;
    t_i128 d = (t_i128)den;
    return (3 * n >= d) && (n > 0) && (n * n < 2 * d * d);
}

/* C08: Exact #validRange for Bracket: (0, 20) */
static int test_c08_valid_range_bracket(void) {
    static const int64_t b0[2] = {0, 1};   /* p */
    static const int64_t b1[2] = {-20, 1}; /* p - 20 */
    BqPolyI64 barriers[2] = { {b0, 1U}, {b1, 1U} };
    BqInterval ivs[8];
    size_t n = 0U;
    CHECK(bq_valid_range_1d(barriers, 2U, I(-5), I(25), pred_open_0_20, NULL, ivs, 8U, &n) == 1,
          "C08 valid_range_1d ok");
    CHECK(n == 1U, "C08 1 interval");
    CHECK(bq_rat_eq(ivs[0].lo, I(0)) && bq_rat_eq(ivs[0].hi, I(20)), "C08 endpoints 0, 20");
    CHECK(ivs[0].lo_closed == 0 && ivs[0].hi_closed == 0, "C08 open endpoints");
    char buf[128];
    bq_intervals_snprint(ivs, n, buf, sizeof(buf));
    CHECK(strcmp(buf, "(0, 20)") == 0, "C08 format == \"(0, 20)\"");
    return 1;
}

/* C09: Exact #validRange with irrational quadratic barriers: (-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5)) */
static int test_c09_valid_range_irrational(void) {
    static const int64_t b0[3] = {-2, 0, 1}; /* p^2 - 2 */
    static const int64_t b1[3] = {-5, 0, 1}; /* p^2 - 5 */
    /* Also include a squared duplicate factor (p^2 - 2)^2 = p^4 - 4p^2 + 4 to verify dedup/square-free */
    static const int64_t b2[5] = {4, 0, -4, 0, 1};
    BqPolyI64 barriers[3] = { {b0, 2U}, {b1, 2U}, {b2, 4U} };
    BqInterval ivs[8];
    size_t n = 0U;
    CHECK(bq_valid_range_1d(barriers, 3U, I(-3), I(3), pred_open_2_p2_5, NULL, ivs, 8U, &n) == 1,
          "C09 valid_range_1d ok");
    CHECK(n == 2U, "C09 finds 2 open intervals");

    /* Check disjoint isolating brackets & exact quadratic Q(sqrt(d)) descriptors */
    CHECK(!ivs[0].lo_closed && !ivs[0].hi_closed, "C09 iv0 open");
    CHECK(!ivs[1].lo_closed && !ivs[1].hi_closed, "C09 iv1 open");
    CHECK(ivs[0].lo_root.is_quad && ivs[0].lo_root.quad_d == 5ULL &&
              bq_rat_eq(ivs[0].lo_root.quad_r0, I(0)) &&
              bq_rat_eq(ivs[0].lo_root.quad_r1, I(-1)),
          "C09 iv0.lo == -sqrt(5)");
    CHECK(ivs[0].hi_root.is_quad && ivs[0].hi_root.quad_d == 2ULL &&
              bq_rat_eq(ivs[0].hi_root.quad_r0, I(0)) &&
              bq_rat_eq(ivs[0].hi_root.quad_r1, I(-1)),
          "C09 iv0.hi == -sqrt(2)");
    CHECK(ivs[1].lo_root.is_quad && ivs[1].lo_root.quad_d == 2ULL &&
              bq_rat_eq(ivs[1].lo_root.quad_r0, I(0)) &&
              bq_rat_eq(ivs[1].lo_root.quad_r1, I(1)),
          "C09 iv1.lo == +sqrt(2)");
    CHECK(ivs[1].hi_root.is_quad && ivs[1].hi_root.quad_d == 5ULL &&
              bq_rat_eq(ivs[1].hi_root.quad_r0, I(0)) &&
              bq_rat_eq(ivs[1].hi_root.quad_r1, I(1)),
          "C09 iv1.hi == +sqrt(5)");

    /* Verify strict disjointness of isolating brackets */
    CHECK(bq_rat_cmp(ivs[0].lo_root.hi, ivs[0].hi_root.lo) < 0, "C09 -sqrt(5) < -sqrt(2) brackets disjoint");
    CHECK(bq_rat_cmp(ivs[0].hi_root.hi, ivs[1].lo_root.lo) < 0, "C09 -sqrt(2) < +sqrt(2) brackets disjoint");
    CHECK(bq_rat_cmp(ivs[1].lo_root.hi, ivs[1].hi_root.lo) < 0, "C09 +sqrt(2) < +sqrt(5) brackets disjoint");

    char buf[128];
    bq_intervals_snprint(ivs, n, buf, sizeof(buf));
    CHECK(strcmp(buf, "(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))") == 0,
          "C09 format == \"(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))\"");
    return 1;
}

/* C10: Exact #validRange with lc(p) vanishing + interior puncture: (0, 5) U (5, 20) */
static int test_c10_valid_range_puncture(void) {
    static const int64_t b0[2] = {0, 1};   /* p */
    static const int64_t b1[2] = {-5, 1};  /* p - 5 (lc(p) vanishing puncture) */
    static const int64_t b2[2] = {-20, 1}; /* p - 20 */
    BqPolyI64 barriers[3] = { {b0, 1U}, {b1, 1U}, {b2, 1U} };
    BqInterval ivs[8];
    size_t n = 0U;
    CHECK(bq_valid_range_1d(barriers, 3U, I(-5), I(25), pred_open_0_20_punct5, NULL, ivs, 8U, &n) == 1,
          "C10 valid_range_1d ok");
    CHECK(n == 2U, "C10 2 punctured intervals");
    char buf[128];
    bq_intervals_snprint(ivs, n, buf, sizeof(buf));
    CHECK(strcmp(buf, "(0, 5) U (5, 20)") == 0, "C10 format == \"(0, 5) U (5, 20)\"");
    return 1;
}

/* C11: Exact #validRange with closed endpoints [0, 20] + non-dyadic cubic rational root 1/3 */
static int test_c11_valid_range_closed(void) {
    static const int64_t b0[2] = {0, 1};   /* p */
    static const int64_t b1[2] = {-5, 1};  /* spurious interior barrier p - 5 (should merge!) */
    static const int64_t b2[2] = {-20, 1}; /* p - 20 */
    BqPolyI64 barriers[3] = { {b0, 1U}, {b1, 1U}, {b2, 1U} };
    BqInterval ivs[8];
    size_t n = 0U;
    CHECK(bq_valid_range_1d(barriers, 3U, I(-5), I(25), pred_closed_0_20, NULL, ivs, 8U, &n) == 1,
          "C11 valid_range_1d ok");
    CHECK(n == 1U, "C11 merged across valid interior barrier to 1 interval");
    CHECK(ivs[0].lo_closed == 1 && ivs[0].hi_closed == 1, "C11 closed endpoints");
    CHECK(bq_rat_eq(ivs[0].lo, I(0)) && bq_rat_eq(ivs[0].hi, I(20)), "C11 endpoints 0, 20");
    char buf[128];
    bq_intervals_snprint(ivs, n, buf, sizeof(buf));
    CHECK(strcmp(buf, "[0, 20]") == 0, "C11 format == \"[0, 20]\"");

    /* Bonus degree-3 Sturm + Rational Root Theorem check: (3p - 1)(p^2 - 2) = 3p^3 - p^2 - 6p + 2 */
    static const int64_t cubic[4] = {2, -6, -1, 3};
    BqPolyI64 b_cub[1] = { {cubic, 3U} };
    CHECK(bq_valid_range_1d(b_cub, 1U, I(-2), I(2), pred_cubic_third_sqrt2, NULL, ivs, 8U, &n) == 1,
          "C11 cubic Sturm ok");
    CHECK(n == 1U, "C11 cubic yields 1 half-open interval");
    CHECK(ivs[0].lo_closed == 1 && ivs[0].lo_root.is_rational &&
              bq_rat_eq(ivs[0].lo, R(1, 3)),
          "C11 cubic exact non-dyadic rational root 1/3 recovered");
    CHECK(ivs[0].hi_closed == 0 && !ivs[0].hi_root.is_rational,
          "C11 cubic irrational upper bound sqrt(2) isolated");
    return 1;
}

/* C12: 10^-8 mm tight-clearance exact rational constraint (zero precision loss) */
static int test_c12_tight_clearance_1e8(void) {
    const BqRat x_tight = R(1000000001LL, 100000000LL); /* 10 + 10^-8 */
    const BqRat r2_tiny = R(1LL, 10000000000000000LL);  /* (10^-8)^2 = 10^-16 */

    /* 1. Line cap Line exact: x == 10 + 10^-8 and y == 0 */
    BqConstraint ll[2] = {
        bq_c_line_eq(I(1), I(0), R(-1000000001LL, 100000000LL)),
        bq_c_line_eq(I(0), I(1), I(0)),
    };
    BqPt2 pt;
    CHECK(bq_the_point_2d(ll, 2U, &pt) == 1, "C12 Line-Line 10^-8 solved");
    CHECK(pt.d == 1ULL && bq_rat_eq(pt.x0, x_tight) && bq_rat_eq(pt.y0, I(0)),
          "C12 Line-Line exact 1000000001/100000000");

    /* 2. Circle (10, 0, r = 10^-8) cap y == 0 cap (x > 10) => exact (10 + 10^-8, 0) */
    BqConstraint lc[3] = {
        bq_c_circle_eq(I(10), I(0), r2_tiny),
        bq_c_line_eq(I(0), I(1), I(0)),
        bq_c_halfspace(BQ_C_HALFSPACE_GT, I(1), I(0), I(-10)),
    };
    BqPt2 pt_c;
    CHECK(bq_the_point_2d(lc, 3U, &pt_c) == 1, "C12 Circle-Line 10^-8 solved");
    CHECK(bq_pt2_eq(&pt_c, &pt), "C12 Circle-Line matches exact 1000000001/100000000");

    /* 3. Tight halfspace discrimination at 10^-8 mm scale:
     * x > 10 + 1/(2*10^8) passes, x > 10 + 1/10^8 fails! */
    BqConstraint tight_ok[3] = {
        ll[0], ll[1],
        bq_c_halfspace(BQ_C_HALFSPACE_GT, I(1), I(0), R(-2000000001LL, 200000000LL)),
    };
    CHECK(bq_the_point_2d(tight_ok, 3U, &pt_c) == 1 && bq_pt2_eq(&pt_c, &pt),
          "C12 passes halfspace x > 10 + 0.5e-8");

    BqConstraint tight_fail[3] = {
        ll[0], ll[1],
        bq_c_halfspace(BQ_C_HALFSPACE_GT, I(1), I(0), R(-1000000001LL, 100000000LL)),
    };
    size_t n = 99U;
    CHECK(bq_solve_2d(tight_fail, 3U, &pt_c, 1U, &n) == 1 && n == 0U,
          "C12 strictly rejects x > 10 + 1e-8 at exact boundary");
    return 1;
}

typedef struct {
    const char *name;
    int (*fn)(void);
} TestCase;

int main(void) {
    static const TestCase kTests[] = {
        {"C01_line_line_and_degenerate",       test_c01_line_line},
        {"C02_line_circle_sqrt2",              test_c02_line_circle_sqrt2},
        {"C03_line_circle_sqrt5_and_cross_d",  test_c03_line_circle_sqrt5},
        {"C04_the_point_disambiguate",         test_c04_the_point_disambiguate},
        {"C05_negative_the_point",             test_c05_negative_the_point},
        {"C06_circle_circle_sqrt3_tangent",    test_c06_circle_circle},
        {"C07_between_collinear_segment",      test_c07_between},
        {"C08_valid_range_bracket",            test_c08_valid_range_bracket},
        {"C09_valid_range_irrational_quad",    test_c09_valid_range_irrational},
        {"C10_valid_range_lc_puncture",        test_c10_valid_range_puncture},
        {"C11_valid_range_closed_and_cubic",   test_c11_valid_range_closed},
        {"C12_tight_clearance_1e8_mm",         test_c12_tight_clearance_1e8},
    };
    const size_t n_tests = sizeof(kTests) / sizeof(kTests[0]);
    for (size_t i = 0; i < n_tests; i++) {
        if (kTests[i].fn()) {
            printf("PASS %s\n", kTests[i].name);
            g_pass++;
        } else {
            printf("FAIL %s\n", kTests[i].name);
            g_fail++;
        }
    }
    printf("Summary: %d/%zu passed, %d failed\n", g_pass, n_tests, g_fail);
    return (g_fail == 0) ? 0 : 1;
}
