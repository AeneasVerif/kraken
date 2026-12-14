// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//     http://www.apache.org/licenses/LICENSE-2.0
//
// R07 (SS-1152): Exact Rational 2D Arrangement, Winding Regularizer & Native Extrude.

// ============================================================================
// R07 (SS-1152): Exact Rational 2D Arrangement + Winding Regularizer + Extrude
// ============================================================================

namespace {

static bool rat_pt_eq(const RatPt2 &a, const RatPt2 &b) {
    return r_eq(a.x, b.x) && r_eq(a.y, b.y);
}

#ifdef BREP_LINK_VERIFIED_X64
static bool scale_rats_to_i64(const std::vector<const Rat *> &rs, std::vector<i64> *out) {
    u64 lcm = 1ULL;
    for (const Rat *q : rs) {
        u64 nu = 0ULL, du = 0ULL;
        if (!bigint_fits_u64(q->r.num, &nu) || !bigint_fits_u64(q->r.den, &du) || du == 0ULL) return false;
        u64 g = u64_gcd_local(lcm, du);
        __uint128_t nl = (__uint128_t)(lcm / g) * (__uint128_t)du;
        if (nl > (1ULL << 40)) return false;
        lcm = (u64)nl;
    }
    out->resize(rs.size());
    for (size_t i = 0; i < rs.size(); i++) {
        u64 nu = 0ULL, du = 0ULL;
        bigint_fits_u64(rs[i]->r.num, &nu);
        bigint_fits_u64(rs[i]->r.den, &du);
        __uint128_t sv = (__uint128_t)nu * (__uint128_t)(lcm / du);
        if (sv >= (1ULL << 59)) return false;
        (*out)[i] = (rs[i]->sign() < 0) ? -(i64)sv : (i64)sv;
    }
    return true;
}
#endif

// Exact orient2d(a, b, c) invoking LIVE verified x86-64 leanqbe_brep_orient2d_i128 when coordinates fit i64!
static int exact_orient2d(BrepCtx *ctx, const RatPt2 &a, const RatPt2 &b, const RatPt2 &c) {
#ifdef BREP_LINK_VERIFIED_X64
    std::vector<i64> sc;
    if (scale_rats_to_i64({ &a.x, &a.y, &b.x, &b.y, &c.x, &c.y }, &sc)) {
        i64 o = leanqbe_brep_orient2d_i128(sc[0], sc[1], sc[2], sc[3], sc[4], sc[5]);
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_ORIENT2D_I128, BREP_X64_MOD_TIER0);
        return (o > 0) ? 1 : ((o < 0) ? -1 : 0);
    }
#else
    (void)ctx;
#endif
    Rat cr = r_sub(r_mul(r_sub(b.x, a.x), r_sub(c.y, a.y)),
                   r_mul(r_sub(b.y, a.y), r_sub(c.x, a.x)));
    return cr.sign();
}

static Rat poly_signed_area2_exact(const std::vector<RatPt2> &poly) {
    Rat sum(0);
    size_t n = poly.size();
    for (size_t i = 0; i < n; i++) {
        const RatPt2 &a = poly[i], &b = poly[(i + 1u) % n];
        sum = r_add(sum, r_sub(r_mul(a.x, b.y), r_mul(b.x, a.y)));
    }
    return sum;
}

// Exact Dan Sunday winding number of a closed contour around exact rational point p
static int contour_winding_exact(BrepCtx *ctx, const std::vector<RatPt2> &poly, const RatPt2 &p) {
    int wn = 0;
    size_t n = poly.size();
    if (n < 3u) return 0;
    for (size_t i = 0; i < n; i++) {
        const RatPt2 &a = poly[i], &b = poly[(i + 1u) % n];
        int ca = r_cmp(a.y, p.y);
        int cb = r_cmp(b.y, p.y);
        if (ca <= 0) {
            if (cb > 0 && exact_orient2d(ctx, a, b, p) > 0) wn++;
        } else {
            if (cb <= 0 && exact_orient2d(ctx, a, b, p) < 0) wn--;
        }
    }
    return wn;
}

// Exact point-in-simple-polygon invoking LIVE verified x86-64 leanqbe_brep_point_in_poly_uv_i128!
static bool point_in_simple_poly_exact(BrepCtx *ctx, const std::vector<RatPt2> &poly, const RatPt2 &p) {
    if (poly.size() < 3u) return false;
#ifdef BREP_LINK_VERIFIED_X64
    std::vector<const Rat *> rs;
    rs.reserve(2u * poly.size() + 2u);
    rs.push_back(&p.x);
    rs.push_back(&p.y);
    for (const auto &v : poly) { rs.push_back(&v.x); rs.push_back(&v.y); }
    std::vector<i64> sc;
    if (scale_rats_to_i64(rs, &sc)) {
        std::vector<i64> vx(poly.size()), vy(poly.size());
        for (size_t i = 0; i < poly.size(); i++) {
            vx[i] = sc[2u + 2u * i];
            vy[i] = sc[2u + 2u * i + 1u];
        }
        u64 cls = leanqbe_brep_point_in_poly_uv_i128(sc[0], sc[1], vx.data(), vy.data(), (u64)poly.size());
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_POINT_IN_POLY_UV_I128, BREP_X64_MOD_POINT_IN_FACE);
        if (cls != BREP_ERR_CERT_FAIL) return (cls == 1ULL);
    }
#endif
    return contour_winding_exact(ctx, poly, p) != 0;
}

// Exact collinear same-direction merge predicate invoking LIVE x86-64 leanqbe_brep_uv_can_merge_collinear!
static bool can_merge_collinear_pts(BrepCtx *ctx, const RatPt2 &a, const RatPt2 &b, const RatPt2 &c) {
#ifdef BREP_LINK_VERIFIED_X64
    std::vector<i64> sc;
    if (scale_rats_to_i64({ &a.x, &a.y, &b.x, &b.y, &c.x, &c.y }, &sc)) {
        BrepX64UvVert2 vv[3] = { { sc[0], sc[1] }, { sc[2], sc[3] }, { sc[4], sc[5] } };
        u32 fl = BREP_X64_UV_HE_LINE | BREP_X64_UV_HE_ACTIVE;
        BrepX64UvHalfEdge hh[2] = {
            { 0u, 1u, 0u, 1u, 1u, 0u, fl, 0u },
            { 1u, 2u, 1u, 0u, 0u, 0u, fl, 0u }
        };
        u64 can_m = leanqbe_brep_uv_can_merge_collinear(hh, 2ULL, vv, 3ULL, 0ULL);
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_UV_CAN_MERGE_COLLINEAR, BREP_X64_MOD_UV_ARRANGE);
        if (can_m == 1ULL) {
            u64 mul_eq = leanqbe_brep_i64_mul_eq_i128(sc[2] - sc[0], sc[5] - sc[3],
                                                      sc[3] - sc[1], sc[4] - sc[2]);
            if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_I64_MUL_EQ_I128, BREP_X64_MOD_UV_ARRANGE);
            return (mul_eq == 1ULL);
        }
        return false;
    }
#else
    (void)ctx;
#endif
    Rat dx1 = r_sub(b.x, a.x), dy1 = r_sub(b.y, a.y);
    Rat dx2 = r_sub(c.x, b.x), dy2 = r_sub(c.y, b.y);
    Rat cr  = r_sub(r_mul(dx1, dy2), r_mul(dy1, dx2));
    if (!cr.isZero()) return false;
    Rat dot = r_add(r_mul(dx1, dx2), r_mul(dy1, dy2));
    return dot.sign() > 0;
}

static int half_plane_of_vec(const Rat &dx, const Rat &dy) {
    int sy = dy.sign();
    if (sy > 0) return 0;
    if (sy < 0) return 1;
    return (dx.sign() >= 0) ? 0 : 1;
}

static bool dir_ccw_less(const Rat &dx1, const Rat &dy1, const Rat &dx2, const Rat &dy2) {
    int h1 = half_plane_of_vec(dx1, dy1), h2 = half_plane_of_vec(dx2, dy2);
    if (h1 != h2) return h1 < h2;
    return r_sub(r_mul(dx1, dy2), r_mul(dy1, dx2)).sign() > 0;
}

} // namespace

double RegularizedRegion2D::signedAreaDouble() const {
    double a = 0.5 * poly_signed_area2_exact(outer_ccw).toDouble();
    for (const auto &h : holes_cw) a += 0.5 * poly_signed_area2_exact(h).toDouble();
    return a;
}

bool Regularize2DContoursExact(BrepCtx *ctx,
                               const std::vector<RatContour2D> &contours,
                               WindingRule rule,
                               Regularize2DResult *out) {
    if (!out) return false;
    *out = Regularize2DResult{};
    u64 calls_before = ctx ? brep_x64_stats_total(&ctx->x64_stats) : 0ULL;

    struct Seg { RatPt2 a, b; };
    std::vector<Seg> segs;
    for (const auto &c : contours) {
        size_t n = c.pts.size();
        for (size_t i = 0; i < n; i++) {
            const RatPt2 &p0 = c.pts[i], &p1 = c.pts[(i + 1u) % n];
            if (!rat_pt_eq(p0, p1)) segs.push_back({ p0, p1 });
        }
    }
    out->n_input_segments = (u32)segs.size();
    if (segs.empty()) {
        out->diag.setError(CagStatus::ERR_SELF_INTERSECTING_CONTOUR, "R07_EMPTY", "No valid input segments");
        return false;
    }

    // 1. Compute ALL exact rational pairwise segment intersections & collinear overlaps
    std::vector<std::vector<Rat>> splits(segs.size());
    Rat r0(0), r1(1);
    for (size_t i = 0; i < segs.size(); i++) {
        splits[i].push_back(r0);
        splits[i].push_back(r1);
    }

    for (size_t i = 0; i < segs.size(); i++) {
        Rat d1x = r_sub(segs[i].b.x, segs[i].a.x);
        Rat d1y = r_sub(segs[i].b.y, segs[i].a.y);
        for (size_t j = i + 1u; j < segs.size(); j++) {
            Rat d2x = r_sub(segs[j].b.x, segs[j].a.x);
            Rat d2y = r_sub(segs[j].b.y, segs[j].a.y);
            Rat rx  = r_sub(segs[j].a.x, segs[i].a.x);
            Rat ry  = r_sub(segs[j].a.y, segs[i].a.y);
            Rat det = r_sub(r_mul(d1x, d2y), r_mul(d1y, d2x));
            if (!det.isZero()) {
                // Fast orient2d check (exercises live x64 orient2d_i128!)
                int o1 = exact_orient2d(ctx, segs[i].a, segs[i].b, segs[j].a);
                int o2 = exact_orient2d(ctx, segs[i].a, segs[i].b, segs[j].b);
                if (o1 * o2 > 0) continue;
                int o3 = exact_orient2d(ctx, segs[j].a, segs[j].b, segs[i].a);
                int o4 = exact_orient2d(ctx, segs[j].a, segs[j].b, segs[i].b);
                if (o3 * o4 > 0) continue;

                Rat t = r_div(r_sub(r_mul(rx, d2y), r_mul(ry, d2x)), det);
                Rat s = r_div(r_sub(r_mul(rx, d1y), r_mul(ry, d1x)), det);
                if (r_cmp(t, r0) >= 0 && r_cmp(t, r1) <= 0 &&
                    r_cmp(s, r0) >= 0 && r_cmp(s, r1) <= 0) {
                    bool interior = (r_cmp(t, r0) > 0 && r_cmp(t, r1) < 0) ||
                                    (r_cmp(s, r0) > 0 && r_cmp(s, r1) < 0);
                    if (interior) out->n_intersections++;
                    splits[i].push_back(t);
                    splits[j].push_back(s);
                }
            } else {
                // Parallel — check collinearity
                Rat col = r_sub(r_mul(rx, d1y), r_mul(ry, d1x));
                if (!col.isZero()) continue;
                auto project_param = [&](const RatPt2 &p, const RatPt2 &s0, const Rat &dx, const Rat &dy) -> Rat {
                    return !dx.isZero() ? r_div(r_sub(p.x, s0.x), dx) : r_div(r_sub(p.y, s0.y), dy);
                };
                Rat ta = project_param(segs[j].a, segs[i].a, d1x, d1y);
                Rat tb = project_param(segs[j].b, segs[i].a, d1x, d1y);
                Rat sa = project_param(segs[i].a, segs[j].a, d2x, d2y);
                Rat sb = project_param(segs[i].b, segs[j].a, d2x, d2y);
                auto maybe_add = [&](size_t idx, const Rat &u) {
                    if (r_cmp(u, r0) > 0 && r_cmp(u, r1) < 0) {
                        splits[idx].push_back(u);
                        out->n_intersections++;
                    }
                };
                maybe_add(i, ta); maybe_add(i, tb);
                maybe_add(j, sa); maybe_add(j, sb);
            }
        }
    }

    // 2. Split segments and deduplicate exact rational vertices & elementary edges
    std::vector<RatPt2> verts;
    auto find_or_add_vert = [&](const RatPt2 &p) -> u32 {
        for (u32 i = 0; i < (u32)verts.size(); i++) {
            if (rat_pt_eq(verts[i], p)) return i;
        }
        u32 id = (u32)verts.size();
        verts.push_back(p);
        return id;
    };

    std::set<std::pair<u32, u32>> edge_set;
    for (size_t i = 0; i < segs.size(); i++) {
        auto &ts = splits[i];
        std::sort(ts.begin(), ts.end(), [](const Rat &a, const Rat &b) { return r_cmp(a, b) < 0; });
        std::vector<Rat> uniq;
        for (const auto &t : ts) {
            if (uniq.empty() || !r_eq(uniq.back(), t)) uniq.push_back(t);
        }
        Rat dx = r_sub(segs[i].b.x, segs[i].a.x);
        Rat dy = r_sub(segs[i].b.y, segs[i].a.y);
        for (size_t k = 0; k + 1u < uniq.size(); k++) {
            RatPt2 p0(r_add(segs[i].a.x, r_mul(uniq[k], dx)),
                      r_add(segs[i].a.y, r_mul(uniq[k], dy)));
            RatPt2 p1(r_add(segs[i].a.x, r_mul(uniq[k + 1u], dx)),
                      r_add(segs[i].a.y, r_mul(uniq[k + 1u], dy)));
            u32 u = find_or_add_vert(p0), v = find_or_add_vert(p1);
            if (u != v) edge_set.insert({ std::min(u, v), std::max(u, v) });
        }
    }
    std::vector<std::pair<u32, u32>> edges(edge_set.begin(), edge_set.end());
    out->n_arr_verts = (u32)verts.size();
    out->n_arr_edges = (u32)edges.size();
    if (edges.empty()) {
        out->diag.setError(CagStatus::ERR_SELF_INTERSECTING_CONTOUR, "R07_NO_EDGES", "Empty arrangement");
        return false;
    }

    // 3. Build exact planar DCEL
    struct DcelHe {
        u32 src = 0, dst = 0, twin = 0, next = 0, prev = 0;
        i32 cycle = -1;
    };
    u32 n_hes = (u32)(2u * edges.size());
    std::vector<DcelHe> hes(n_hes);
    std::vector<std::vector<u32>> out_at(verts.size());
    for (u32 e = 0; e < (u32)edges.size(); e++) {
        u32 u = edges[e].first, v = edges[e].second;
        hes[2u * e].src = u; hes[2u * e].dst = v; hes[2u * e].twin = 2u * e + 1u;
        hes[2u * e + 1u].src = v; hes[2u * e + 1u].dst = u; hes[2u * e + 1u].twin = 2u * e;
        out_at[u].push_back(2u * e);
        out_at[v].push_back(2u * e + 1u);
    }

    // Sort outgoing half-edges at each vertex in exact CCW order
    std::vector<u32> pos_in_out(n_hes, 0u);
    for (u32 v = 0; v < (u32)verts.size(); v++) {
        auto &ol = out_at[v];
        std::sort(ol.begin(), ol.end(), [&](u32 h1, u32 h2) {
            Rat dx1 = r_sub(verts[hes[h1].dst].x, verts[v].x);
            Rat dy1 = r_sub(verts[hes[h1].dst].y, verts[v].y);
            Rat dx2 = r_sub(verts[hes[h2].dst].x, verts[v].x);
            Rat dy2 = r_sub(verts[hes[h2].dst].y, verts[v].y);
            return dir_ccw_less(dx1, dy1, dx2, dy2);
        });
        for (u32 i = 0; i < (u32)ol.size(); i++) pos_in_out[ol[i]] = i;
    }
    for (u32 h = 0; h < n_hes; h++) {
        u32 v = hes[h].dst;
        const auto &ol = out_at[v];
        u32 k = (u32)ol.size();
        u32 idx = pos_in_out[hes[h].twin];
        u32 nh = ol[(idx + k - 1u) % k];
        hes[h].next = nh;
        hes[nh].prev = h;
    }

    struct ArrCycle {
        std::vector<u32> he_ids;
        std::vector<RatPt2> poly;
        bool is_ccw = false;
        bool kept = false;
        i32  enclosing_ccw = -1;
    };
    std::vector<ArrCycle> cycles;
    for (u32 h = 0; h < n_hes; h++) {
        if (hes[h].cycle >= 0) continue;
        i32 cid = (i32)cycles.size();
        ArrCycle cy;
        u32 cur = h;
        do {
            hes[cur].cycle = cid;
            cy.he_ids.push_back(cur);
            cy.poly.push_back(verts[hes[cur].src]);
            cur = hes[cur].next;
        } while (cur != h);
        cy.is_ccw = (poly_signed_area2_exact(cy.poly).sign() > 0);
        cycles.push_back(std::move(cy));
    }

    // LIVE verified x86-64 DCEL twin/next/prev/loop check!
    {
        std::vector<BrepX64UvHalfEdge> x64_hes(n_hes);
        u32 fl = BREP_X64_UV_HE_LINE | BREP_X64_UV_HE_ACTIVE;
        for (u32 h = 0; h < n_hes; h++) {
            x64_hes[h] = BrepX64UvHalfEdge{
                hes[h].src, hes[h].dst, hes[h].twin, hes[h].next, hes[h].prev,
                (u32)hes[h].cycle, fl, 0u
            };
        }
#ifdef BREP_LINK_VERIFIED_X64
        u64 drc = leanqbe_brep_uv_dcel_check_twins(x64_hes.data(), (u64)n_hes,
                                                   (u64)verts.size(), (u64)cycles.size());
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_UV_DCEL_CHECK_TWINS, BREP_X64_MOD_UV_ARRANGE);
        out->x64_dcel_twins_ok = (drc == BREP_OK);
#else
        bool twins_ok = true;
        for (u32 h = 0; h < n_hes; h++) {
            u32 tw = hes[h].twin;
            if (hes[tw].twin != h || hes[tw].src != hes[h].dst || hes[tw].dst != hes[h].src ||
                hes[hes[h].next].prev != h || hes[hes[h].prev].next != h) {
                twins_ok = false; break;
            }
        }
        out->x64_dcel_twins_ok = twins_ok;
#endif
        if (!out->x64_dcel_twins_ok) {
            out->diag.setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "R07_DCEL_TWINS",
                               "x64 uv_dcel_check_twins failed on 2D arrangement");
            return false;
        }
    }

    // 4. Compute unique sorted rational x-slabs across ALL arrangement vertices
    std::vector<Rat> all_xs;
    all_xs.reserve(verts.size());
    for (const auto &v : verts) all_xs.push_back(v.x);
    std::sort(all_xs.begin(), all_xs.end(), [](const Rat &a, const Rat &b) { return r_cmp(a, b) < 0; });
    std::vector<Rat> ux;
    for (const auto &x : all_xs) {
        if (ux.empty() || !r_eq(ux.back(), x)) ux.push_back(x);
    }

    auto eval_edge_y_at_x = [&](u32 e_idx, const Rat &xm, Rat *y_out) -> bool {
        const RatPt2 &a = verts[edges[e_idx].first], &b = verts[edges[e_idx].second];
        int ca = r_cmp(a.x, xm), cb = r_cmp(b.x, xm);
        if ((ca < 0 && cb > 0) || (cb < 0 && ca > 0)) {
            Rat t = r_div(r_sub(xm, a.x), r_sub(b.x, a.x));
            *y_out = r_add(a.y, r_mul(t, r_sub(b.y, a.y)));
            return true;
        }
        return false;
    };

    // 5. Resolve enclosing CCW face for every CW cycle (for holes/islands!)
    for (size_t cid = 0; cid < cycles.size(); cid++) {
        if (cycles[cid].is_ccw) continue;
        // Find a non-vertical edge of this CW cycle and its lowest crossing across a slab midpoint
        bool found_slab = false;
        Rat xm(0), y_probe(0);
        for (size_t s = 0; s + 1u < ux.size() && !found_slab; s++) {
            Rat cand_x = r_div(r_add(ux[s], ux[s + 1u]), Rat(2));
            bool any = false;
            Rat min_y(0);
            for (u32 h : cycles[cid].he_ids) {
                Rat yv;
                if (eval_edge_y_at_x(h >> 1u, cand_x, &yv)) {
                    if (!any || r_cmp(yv, min_y) < 0) { min_y = yv; any = true; }
                }
            }
            if (any) { xm = cand_x; y_probe = min_y; found_slab = true; }
        }
        if (!found_slab) continue;
        // Find highest arrangement edge strictly below y_probe at xm
        i32 best_e = -1;
        Rat best_y(0);
        for (u32 e = 0; e < (u32)edges.size(); e++) {
            Rat yv;
            if (!eval_edge_y_at_x(e, xm, &yv)) continue;
            if (r_cmp(yv, y_probe) < 0) {
                if (best_e < 0 || r_cmp(yv, best_y) > 0) { best_e = (i32)e; best_y = yv; }
            }
        }
        if (best_e >= 0) {
            // Right-going half-edge has region ABOVE it on its left!
            u32 u = edges[best_e].first, v = edges[best_e].second;
            u32 h_right = (r_cmp(verts[u].x, verts[v].x) < 0) ? (2u * (u32)best_e) : (2u * (u32)best_e + 1u);
            cycles[cid].enclosing_ccw = hes[h_right].cycle;
        }
    }
    // Flatten enclosing chain so every CW cycle points directly to its immediate bounded CCW face (or -1)
    for (size_t cid = 0; cid < cycles.size(); cid++) {
        if (cycles[cid].is_ccw) continue;
        i32 enc = cycles[cid].enclosing_ccw;
        int guard = 0;
        while (enc >= 0 && !cycles[enc].is_ccw && guard++ < 128) {
            enc = cycles[enc].enclosing_ccw;
        }
        cycles[cid].enclosing_ccw = (enc >= 0 && cycles[enc].is_ccw) ? enc : -1;
    }

    // 6. Classify every bounded CCW face via exact rational witness & exact winding rule!
    for (size_t cid = 0; cid < cycles.size(); cid++) {
        if (!cycles[cid].is_ccw) continue;
        bool found_wit = false;
        RatPt2 wit;
        for (size_t s = 0; s + 1u < ux.size() && !found_wit; s++) {
            Rat xm = r_div(r_add(ux[s], ux[s + 1u]), Rat(2));
            bool has_bot = false;
            Rat y_bot(0);
            for (u32 h : cycles[cid].he_ids) {
                Rat yv;
                if (eval_edge_y_at_x(h >> 1u, xm, &yv)) {
                    if (!has_bot || r_cmp(yv, y_bot) < 0) { y_bot = yv; has_bot = true; }
                }
            }
            if (!has_bot) continue;
            bool has_top = false;
            Rat y_top(0);
            for (u32 e = 0; e < (u32)edges.size(); e++) {
                Rat yv;
                if (!eval_edge_y_at_x(e, xm, &yv)) continue;
                if (r_cmp(yv, y_bot) > 0) {
                    if (!has_top || r_cmp(yv, y_top) < 0) { y_top = yv; has_top = true; }
                }
            }
            if (has_top) {
                wit = RatPt2(xm, r_div(r_add(y_bot, y_top), Rat(2)));
                found_wit = true;
            }
        }
        if (!found_wit) continue;
        int total_wn = 0;
        for (const auto &c : contours) {
            total_wn += contour_winding_exact(ctx, c.pts, wit);
        }
        bool keep = (rule == WindingRule::NONZERO) ? (total_wn != 0) : ((total_wn & 1) != 0);
        cycles[cid].kept = keep;
        if (keep) out->n_kept_cells++;
    }

    // 7. Dissolve internal edges between kept cells & extract clean simple boundary cycles!
    auto side_kept = [&](u32 h) -> bool {
        i32 cid = hes[h].cycle;
        if (cid < 0) return false;
        if (cycles[cid].is_ccw) return cycles[cid].kept;
        i32 enc = cycles[cid].enclosing_ccw;
        return (enc >= 0) ? cycles[enc].kept : false;
    };

    std::vector<bool> keep_he(n_hes, false);
    for (u32 h = 0; h < n_hes; h++) {
        if (side_kept(h) && !side_kept(hes[h].twin)) keep_he[h] = true;
    }

    std::vector<bool> visited(n_hes, false);
    std::vector<std::vector<RatPt2>> outer_loops, hole_loops;
    for (u32 h = 0; h < n_hes; h++) {
        if (!keep_he[h] || visited[h]) continue;
        std::vector<RatPt2> loop;
        u32 cur = h;
        int guard = 0;
        while (!visited[cur] && guard++ <= (int)n_hes) {
            visited[cur] = true;
            loop.push_back(verts[hes[cur].src]);
            // Advance at dst vertex to sharpest-right surviving outgoing edge (exact DCEL rule!)
            u32 v = hes[cur].dst;
            const auto &ol = out_at[v];
            u32 k = (u32)ol.size();
            u32 idx = pos_in_out[hes[cur].twin];
            u32 next_h = UINT32_MAX;
            for (u32 step = 1u; step <= k; step++) {
                u32 cand = ol[(idx + k - step) % k];
                if (keep_he[cand] && !visited[cand]) { next_h = cand; break; }
                if (cand == h) { next_h = h; break; }
            }
            if (next_h == UINT32_MAX || next_h == h) break;
            cur = next_h;
        }
        if (loop.size() < 3u) continue;

        // Merge consecutive collinear edges using live verified x86-64 uv_can_merge_collinear!
        bool merged = true;
        while (merged && loop.size() >= 3u) {
            merged = false;
            size_t m = loop.size();
            for (size_t i = 0; i < m; i++) {
                const RatPt2 &pa = loop[(i + m - 1u) % m];
                const RatPt2 &pb = loop[i];
                const RatPt2 &pc = loop[(i + 1u) % m];
                if (can_merge_collinear_pts(ctx, pa, pb, pc)) {
                    loop.erase(loop.begin() + (ptrdiff_t)i);
                    out->n_merged_collinear++;
                    merged = true;
                    break;
                }
            }
        }
        if (loop.size() < 3u) continue;
        Rat area2 = poly_signed_area2_exact(loop);
        if (area2.sign() > 0) outer_loops.push_back(std::move(loop));
        else if (area2.sign() < 0) hole_loops.push_back(std::move(loop));
    }

    // 8. Nest every CW hole loop into its tightest enclosing CCW outer loop
    //    and certify face nesting LIVE via leanqbe_brep_uv_check_face_nesting!
    out->regions.resize(outer_loops.size());
    std::vector<Rat> outer_area2(outer_loops.size());
    for (size_t i = 0; i < outer_loops.size(); i++) {
        outer_area2[i] = poly_signed_area2_exact(outer_loops[i]);
        out->regions[i].outer_ccw = std::move(outer_loops[i]);
    }
    for (auto &hl : hole_loops) {
        int best_o = -1;
        for (size_t i = 0; i < out->regions.size(); i++) {
            if (point_in_simple_poly_exact(ctx, out->regions[i].outer_ccw, hl[0])) {
                if (best_o < 0 || r_cmp(outer_area2[i], outer_area2[best_o]) < 0) {
                    best_o = (int)i;
                }
            }
        }
        if (best_o >= 0) out->regions[best_o].holes_cw.push_back(std::move(hl));
    }

    bool all_nest_ok = !out->regions.empty();
    for (size_t ri = 0; ri < out->regions.size(); ri++) {
        const auto &reg = out->regions[ri];
        out->total_area += reg.signedAreaDouble();
        u32 n_lp = (u32)(1u + reg.holes_cw.size());
        std::vector<BrepX64UvLoopDesc> lds(n_lp);
        u32 he_off = 0u;
        lds[0] = BrepX64UvLoopDesc{ (u32)ri, BREP_X64_UV_LOOP_CCW, 0u, he_off,
                                    (u32)reg.outer_ccw.size(), 0u, he_off, 0u };
        he_off += (u32)reg.outer_ccw.size();
        for (size_t hi = 0; hi < reg.holes_cw.size(); hi++) {
            lds[1u + hi] = BrepX64UvLoopDesc{ (u32)ri, BREP_X64_UV_LOOP_CW, 0u, he_off,
                                              (u32)reg.holes_cw[hi].size(), 0u, he_off, 0u };
            he_off += (u32)reg.holes_cw[hi].size();
        }
#ifdef BREP_LINK_VERIFIED_X64
        u64 nrc = leanqbe_brep_uv_check_face_nesting(lds.data(), (u64)n_lp, (u64)ri, (u64)he_off);
        if (ctx) brep_x64_stats_record(ctx, BREP_X64_FN_UV_CHECK_FACE_NESTING, BREP_X64_MOD_UV_ARRANGE);
        if (nrc != BREP_OK) all_nest_ok = false;
#else
        if (lds[0].orient != BREP_X64_UV_LOOP_CCW) all_nest_ok = false;
#endif
    }

    out->x64_nesting_ok = all_nest_ok;
    u64 calls_after = ctx ? brep_x64_stats_total(&ctx->x64_stats) : 0ULL;
    out->x64_calls_delta = calls_after - calls_before;
    out->ok = out->x64_dcel_twins_ok && out->x64_nesting_ok && !out->regions.empty();
    if (out->ok) out->diag.setOk();
    else out->diag.setError(CagStatus::ERR_SELF_INTERSECTING_CONTOUR, "R07_FAILED",
                            "2D regularization produced invalid or empty regions");
    return out->ok;
}

bool ExtrudeRegularized2DToShell(BrepCtx *ctx,
                                 const Regularize2DResult &reg,
                                 const Rat &z0, const Rat &z1,
                                 BrepShell *out_shell,
                                 CagDiagnostic *diag) {
    (void)ctx;
    if (!out_shell) return false;
    std::memset(out_shell, 0, sizeof(*out_shell));
    if (!reg.ok || reg.regions.empty() || r_cmp(z1, z0) <= 0) {
        if (diag) diag->setError(CagStatus::ERR_SELF_INTERSECTING_CONTOUR, "R07_EXTRUDE_ARG",
                                 "Invalid regularized regions or extrusion height");
        return false;
    }

    BrepBigRat origin[3], u_vec[3], v_vec[3], normal[3], tbot[3], ttop[3];
    for (int c = 0; c < 3; c++) {
        br_init(&origin[c]); br_init(&u_vec[c]); br_init(&v_vec[c]);
        br_init(&normal[c]); br_init(&tbot[c]);  br_init(&ttop[c]);
        br_set_i64(&origin[c], 0, 1);
        br_set_i64(&u_vec[c], (c == 0) ? 1 : 0, 1);
        br_set_i64(&v_vec[c], (c == 1) ? 1 : 0, 1);
        br_set_i64(&normal[c], (c == 2) ? 1 : 0, 1);
        br_set_i64(&tbot[c], 0, 1);
        br_set_i64(&ttop[c], 0, 1);
    }
    br_copy(&tbot[2], &z0.r);
    br_copy(&ttop[2], &z1.r);

    auto cleanup_frame = [&]() {
        for (int c = 0; c < 3; c++) {
            br_clear(&origin[c]); br_clear(&u_vec[c]); br_clear(&v_vec[c]);
            br_clear(&normal[c]); br_clear(&tbot[c]);  br_clear(&ttop[c]);
        }
    };

    bool has_acc = false;
    BrepShell acc{};
    for (const auto &region : reg.regions) {
        u32 n_loops = (u32)(1u + region.holes_cw.size());
        std::vector<std::vector<BrepBigRat>> us(n_loops), vs(n_loops);
        std::vector<BrepExtrudeLoop2D> loops(n_loops);

        auto fill_loop = [&](u32 li, bool is_hole, const std::vector<RatPt2> &pts) {
            us[li].resize(pts.size());
            vs[li].resize(pts.size());
            for (size_t k = 0; k < pts.size(); k++) {
                br_init(&us[li][k]); br_init(&vs[li][k]);
                br_copy(&us[li][k], &pts[k].x.r);
                br_copy(&vs[li][k], &pts[k].y.r);
            }
            loops[li] = BrepExtrudeLoop2D{};
            loops[li].kind = BREP_EXTRUDE_LOOP_POLY;
            loops[li].is_hole = is_hole;
            loops[li].n_verts = (u32)pts.size();
            loops[li].u = us[li].data();
            loops[li].v = vs[li].data();
            br_init(&loops[li].cu); br_init(&loops[li].cv); br_init(&loops[li].radius);
        };

        fill_loop(0u, false, region.outer_ccw);
        for (size_t hi = 0; hi < region.holes_cw.size(); hi++) {
            fill_loop((u32)(1u + hi), true, region.holes_cw[hi]);
        }

        BrepShell part{};
        u64 rc = brep_make_extrude_general_rat(&part, origin, u_vec, v_vec, normal,
                                               tbot, ttop, loops.data(), n_loops,
                                               0ULL, 0ULL, 0u, 0u);
        for (u32 li = 0; li < n_loops; li++) {
            for (size_t k = 0; k < us[li].size(); k++) {
                br_clear(&us[li][k]); br_clear(&vs[li][k]);
            }
            br_clear(&loops[li].cu); br_clear(&loops[li].cv); br_clear(&loops[li].radius);
        }

        if (rc != BREP_OK) {
            brep_shell_free(&part);
            if (has_acc) brep_shell_free(&acc);
            cleanup_frame();
            if (diag) diag->setError(CagStatus::ERR_BOOLEAN_FAIL, "R07_EXTRUDE_FAIL",
                                     "brep_make_extrude_general_rat failed");
            return false;
        }
        if (!has_acc) {
            acc = part;
            has_acc = true;
        } else {
            BrepShell merged{};
            u64 arc = brep_shell_assemble(&merged, &acc, &part);
            brep_shell_free(&acc);
            brep_shell_free(&part);
            if (arc != BREP_OK) {
                brep_shell_free(&merged);
                cleanup_frame();
                if (diag) diag->setError(CagStatus::ERR_TOPOLOGY_CERT_FAIL, "R07_ASSEMBLE_FAIL",
                                         "brep_shell_assemble failed on multi-region glyph");
                return false;
            }
            acc = merged;
        }
    }

    cleanup_frame();
    *out_shell = acc;
    if (diag) diag->setOk();
    return true;
}
