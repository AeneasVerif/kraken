/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache-2.0 license as described in the file LICENSE
 * (see adapters/dune3d/LICENSE for per-file license boundaries).
 *
 * Stage P1b Arbitrary-Depth Polyhedral Nesting Forest Boolean Host
 * (`vkernel_strict_pbt_nesting.hpp`):
 * Drives kernel-verified `leanqbe_brep_pbt_build_nesting_tree` and
 * `leanqbe_brep_pbt_eval_nested_bool_mask` (`NativeBRepPolyBoolTotal`) to execute
 * exact arbitrary-depth (`d >= 0`) cavity-in-island-in-cavity polyhedral Booleans
 * (UNION, INTER, DIFF) between ANY two valid multi-shell `StrictShell` solids.
 */
#pragma once

namespace dune3d::vkstrict {

struct PbtNestForest {
    std::vector<StrictShell> shells; /* all positive-volume oriented */
    std::vector<int64_t>     vol_sign;
    std::vector<uint64_t>    contains;
    std::vector<uint64_t>    parent;
    std::vector<uint64_t>    depth;
};

/* Exact strict containment test (`inner subset int(outer)`): fast exact rational AABB +
 * volume guard followed by single-grid `inner \ outer == Empty`. */
inline bool pbt_check_strict_inside(const StrictShell &outer, const StrictShell &inner,
                                    bool &out_in, std::string &err) {
    out_in = false;
    if (!shell_aabb_contains_strict(outer, inner)) return true;
    if (shell_signed_volume(outer) <= shell_signed_volume(inner) + 1e-9) return true;
    StrictShell hI, hO, diff_io;
    std::string derr;
    if (!harmonize_pair_w1(inner, outer, hI, hO, derr)) { err = derr; return false; }
    BoolStatus st = boolean_op_single_grid(hI, hO, BREP_BSP3D_OP_DIFF, diff_io, derr);
    if (st == BoolStatus::Error) { err = derr; return false; }
    if (st == BoolStatus::Empty) out_in = true;
    return true;
}

/* Build & certify a polyhedral shell nesting forest via live `leanqbe_brep_pbt_build_nesting_tree`. */
inline bool pbt_build_nesting_forest(const std::vector<StrictShell> &raw_comps,
                                     PbtNestForest &out, std::string &err) {
    const size_t n = raw_comps.size();
    if (n == 0 || n > (size_t)BREP_PBT_NEST_MAX_SHELLS)
        return fail(err, "nesting forest shell count out of range");
    out = {};
    out.shells.resize(n);
    out.vol_sign.resize(n, 0LL);
    for (size_t i = 0; i < n; i++) {
        double v = shell_signed_volume(raw_comps[i]);
        if (std::abs(v) <= 1e-12) return fail(err, "zero-volume component in nesting forest");
        if (v < 0.0) {
            if (!flip_shell_orientation(raw_comps[i], out.shells[i], err)) return false;
            out.vol_sign[i] = -1LL;
        } else {
            out.shells[i] = raw_comps[i];
            out.vol_sign[i] = 1LL;
        }
    }
    out.contains.assign(n * n, 0ULL);
    for (size_t i = 0; i < n; i++) {
        for (size_t j = 0; j < n; j++) {
            if (i == j) continue;
            bool inside = false;
            if (!pbt_check_strict_inside(out.shells[i], out.shells[j], inside, err)) return false;
            if (inside) out.contains[i * n + j] = 1ULL;
        }
    }
    out.parent.assign(n, BREP_PBT_NO_PARENT);
    out.depth.assign(n, 0ULL);
    count_x64();
    uint64_t rc = leanqbe_brep_pbt_build_nesting_tree(
        (uint64_t)n, out.vol_sign.data(), out.contains.data(),
        out.parent.data(), out.depth.data());
    if (rc != BREP_OK)
        return fail(err, "PolyBoolTotal build_nesting_tree rejected invalid/inverted shell nesting (rc=" + std::to_string(rc) + ")");
    return true;
}

/* Build a strict integer-grid bounding box `U` strictly enclosing all shells in `fA` and `fB`. */
inline bool pbt_make_enclosing_box(const PbtNestForest &fA, const PbtNestForest &fB,
                                   StrictShell &out_box, std::string &err) {
    double lo[3] = {1e30, 1e30, 1e30}, hi[3] = {-1e30, -1e30, -1e30};
    auto scan = [&](const PbtNestForest &f) {
        for (const auto &sh : f.shells) {
            for (uint64_t i = 0; i < sh.hdr.n_verts; i++) {
                double x, y, z;
                vert_to_double(sh, i, x, y, z);
                lo[0] = std::min(lo[0], x); hi[0] = std::max(hi[0], x);
                lo[1] = std::min(lo[1], y); hi[1] = std::max(hi[1], y);
                lo[2] = std::min(lo[2], z); hi[2] = std::max(hi[2], z);
            }
        }
    };
    scan(fA);
    scan(fB);
    int64_t x0 = (int64_t)std::floor(lo[0]) - 2, x1 = (int64_t)std::ceil(hi[0]) + 2;
    int64_t y0 = (int64_t)std::floor(lo[1]) - 2, y1 = (int64_t)std::ceil(hi[1]) + 2;
    int64_t z0 = (int64_t)std::floor(lo[2]) - 2, z1 = (int64_t)std::ceil(hi[2]) + 2;
    if (uabs_i64(x0) > VKPOLY_COORD_BOUND / 4 || uabs_i64(x1) > VKPOLY_COORD_BOUND / 4
        || uabs_i64(y0) > VKPOLY_COORD_BOUND / 4 || uabs_i64(y1) > VKPOLY_COORD_BOUND / 4
        || uabs_i64(z0) > VKPOLY_COORD_BOUND / 4 || uabs_i64(z1) > VKPOLY_COORD_BOUND / 4)
        return fail(err, "enclosing box exceeds polyhedral integer bound");
    std::vector<BrepProfSeg> segs = {
        {BREP_PPROD_SEG_LINE, x0, y0, x1, y0, 0, 0, 1ULL},
        {BREP_PPROD_SEG_LINE, x1, y0, x1, y1, 0, 0, 2ULL},
        {BREP_PPROD_SEG_LINE, x1, y1, x0, y1, 0, 0, 3ULL},
        {BREP_PPROD_SEG_LINE, x0, y1, x0, y0, 0, 0, 4ULL},
    };
    std::vector<BrepProfLoop> lps = {{0ULL, 4ULL, 0ULL, 1ULL}};
    return produce_extrude(lps, segs, z0, z1, 1LL, 10ULL, 11ULL, out_box, err);
}

/* Complement nesting forest `U \ F` (with `U` at index 0, depth 0; all nodes of `F` shifted +1). */
inline bool pbt_complement_forest(const StrictShell &U, const PbtNestForest &F,
                                  PbtNestForest &out, std::string &err) {
    const size_t n = F.shells.size();
    const size_t m = n + 1;
    if (m > (size_t)BREP_PBT_NEST_MAX_SHELLS) return fail(err, "complement forest overflow");
    out = {};
    out.shells.reserve(m);
    out.vol_sign.reserve(m);
    out.shells.push_back(U);
    out.vol_sign.push_back(1LL);
    for (size_t i = 0; i < n; i++) {
        out.shells.push_back(F.shells[i]);
        out.vol_sign.push_back(-F.vol_sign[i]);
    }
    out.contains.assign(m * m, 0ULL);
    for (size_t j = 1; j < m; j++) out.contains[0 * m + j] = 1ULL;
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < n; j++)
            out.contains[(i + 1) * m + (j + 1)] = F.contains[i * n + j];
    out.parent.assign(m, BREP_PBT_NO_PARENT);
    out.depth.assign(m, 0ULL);
    count_x64();
    uint64_t rc = leanqbe_brep_pbt_build_nesting_tree(
        (uint64_t)m, out.vol_sign.data(), out.contains.data(),
        out.parent.data(), out.depth.data());
    if (rc != BREP_OK) return fail(err, "complement forest failed build_nesting_tree");
    return true;
}

/* Evaluate `P_init \ (union V_raw)` where `P_init` and all `v` in `V_raw` are single positive
 * shells, cleanly preserving any enclosed cavities created when overlapping voids fuse (e.g.
 * bowl U lid)! Uses ONLY `boolean_op_single_grid` (zero recursion on multi-shell inputs). */
inline BoolStatus pbt_eval_hollow_diff(const StrictShell &P_init,
                                       const std::vector<StrictShell> &V_raw,
                                       std::vector<StrictShell> &out_comps,
                                       std::string &err) {
    /* Step 1: Collect positive shells `V_pos` by fusing overlapping voids, while keeping any
     * enclosed cavity `C` produced by a void union in `V_cavs` (`P \ (O \ C) = (P \ O) U (P & C)`). */
    std::vector<StrictShell> V_pos;
    std::vector<StrictShell> V_cavs;
    for (const auto &v : V_raw) {
        if (shells_aabb_disjoint(P_init, v)) continue;
        /* Trim any previously discovered void-union cavities against `v`! */
        if (!V_cavs.empty()) {
            std::vector<StrictShell> next_cavs;
            for (const auto &cv : V_cavs) {
                if (shells_aabb_disjoint(cv, v)) { next_cavs.push_back(cv); continue; }
                StrictShell hA, hB, df; std::string derr;
                if (!harmonize_pair_w1(cv, v, hA, hB, derr)) { err = derr; return BoolStatus::Error; }
                BoolStatus st = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_DIFF, df, derr);
                if (st == BoolStatus::Error) { err = derr; return BoolStatus::Error; }
                if (st == BoolStatus::Ok) {
                    std::vector<StrictShell> pcs;
                    if (!split_shell_components(df, pcs, err)) return BoolStatus::Error;
                    for (auto &pc : pcs) {
                        if (shell_signed_volume(pc) > 0.0) next_cavs.push_back(std::move(pc));
                    }
                }
            }
            V_cavs = std::move(next_cavs);
        }
        StrictShell cur = v;
        std::vector<StrictShell> next_pos;
        for (auto &ex : V_pos) {
            if (shells_aabb_disjoint(ex, cur)) { next_pos.push_back(std::move(ex)); continue; }
            StrictShell hA, hB, mg; std::string uerr;
            if (!harmonize_pair_w1(ex, cur, hA, hB, uerr)) { err = uerr; return BoolStatus::Error; }
            BoolStatus ust = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_UNION, mg, uerr);
            if (ust != BoolStatus::Ok) { err = uerr; return BoolStatus::Error; }
            if (mg.hdr.n_shells == 1ULL) {
                cur = std::move(mg);
            } else {
                std::vector<StrictShell> pcs;
                if (!split_shell_components(mg, pcs, err)) return BoolStatus::Error;
                bool picked_pos = false;
                for (auto &pc : pcs) {
                    if (shell_signed_volume(pc) < 0.0) {
                        StrictShell fl;
                        if (!flip_shell_orientation(pc, fl, err)) return BoolStatus::Error;
                        V_cavs.push_back(std::move(fl));
                    } else if (!picked_pos) {
                        cur = std::move(pc);
                        picked_pos = true;
                    } else {
                        next_pos.push_back(std::move(pc));
                    }
                }
                if (!picked_pos) return BoolStatus::Error;
            }
        }
        next_pos.push_back(std::move(cur));
        V_pos = std::move(next_pos);
    }

    /* Step 2: Subtract mutually disjoint `V_pos` from `P_init` cleanly! */
    std::vector<StrictShell> cur_pos = {P_init};
    std::vector<StrictShell> interior_voids, boundary_cuts;
    for (const auto &v : V_pos) {
        if (shells_aabb_disjoint(P_init, v)) continue;
        bool v_in_p = false;
        if (!pbt_check_strict_inside(P_init, v, v_in_p, err)) return BoolStatus::Error;
        if (v_in_p) interior_voids.push_back(v);
        else        boundary_cuts.push_back(v);
    }
    for (const auto &bc : boundary_cuts) {
        std::vector<StrictShell> next_pos;
        for (const auto &cp : cur_pos) {
            if (shells_aabb_disjoint(cp, bc)) { next_pos.push_back(cp); continue; }
            StrictShell hA, hB, df; std::string derr;
            if (!harmonize_pair_w1(cp, bc, hA, hB, derr)) { err = derr; return BoolStatus::Error; }
            BoolStatus dst = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_DIFF, df, derr);
            if (dst == BoolStatus::Error) { err = derr; return BoolStatus::Error; }
            if (dst == BoolStatus::Ok) {
                std::vector<StrictShell> pcs;
                if (!split_shell_components(df, pcs, err)) return BoolStatus::Error;
                for (auto &pc : pcs) {
                    if (shell_signed_volume(pc) < 0.0) {
                        StrictShell fl;
                        if (!flip_shell_orientation(pc, fl, err)) return BoolStatus::Error;
                        interior_voids.push_back(std::move(fl));
                    } else next_pos.push_back(std::move(pc));
                }
            }
        }
        cur_pos = std::move(next_pos);
        if (cur_pos.empty()) break;
    }
    std::vector<StrictShell> final_voids;
    for (const auto &iv : interior_voids) {
        std::vector<StrictShell> next_pos;
        for (const auto &cp : cur_pos) {
            if (shells_aabb_disjoint(cp, iv)) { next_pos.push_back(cp); continue; }
            bool iv_in_cp = false;
            if (!pbt_check_strict_inside(cp, iv, iv_in_cp, err)) return BoolStatus::Error;
            if (iv_in_cp) {
                StrictShell fl;
                if (!flip_shell_orientation(iv, fl, err)) return BoolStatus::Error;
                final_voids.push_back(std::move(fl));
                next_pos.push_back(cp);
            } else {
                StrictShell hA, hB, df; std::string derr;
                if (!harmonize_pair_w1(cp, iv, hA, hB, derr)) { err = derr; return BoolStatus::Error; }
                BoolStatus dst = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_DIFF, df, derr);
                if (dst == BoolStatus::Error) { err = derr; return BoolStatus::Error; }
                if (dst == BoolStatus::Ok) {
                    std::vector<StrictShell> pcs;
                    if (!split_shell_components(df, pcs, err)) return BoolStatus::Error;
                    for (auto &pc : pcs) {
                        if (shell_signed_volume(pc) < 0.0) final_voids.push_back(std::move(pc));
                        else next_pos.push_back(std::move(pc));
                    }
                }
            }
        }
        cur_pos = std::move(next_pos);
        if (cur_pos.empty()) break;
    }

    /* Step 3: Add back `P_init & C` for any enclosed void-union cavity `C` in `V_cavs`! */
    for (const auto &cv : V_cavs) {
        if (shells_aabb_disjoint(P_init, cv)) continue;
        bool cv_in_p = false;
        if (!pbt_check_strict_inside(P_init, cv, cv_in_p, err)) return BoolStatus::Error;
        if (cv_in_p) {
            cur_pos.push_back(cv);
        } else {
            StrictShell hA, hB, ip; std::string ierr;
            if (!harmonize_pair_w1(P_init, cv, hA, hB, ierr)) { err = ierr; return BoolStatus::Error; }
            BoolStatus ist = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_INTER, ip, ierr);
            if (ist == BoolStatus::Error) { err = ierr; return BoolStatus::Error; }
            if (ist == BoolStatus::Ok) {
                std::vector<StrictShell> pcs;
                if (!split_shell_components(ip, pcs, err)) return BoolStatus::Error;
                for (auto &pc : pcs) cur_pos.push_back(std::move(pc));
            }
        }
    }

    size_t added = 0;
    for (auto &cp : cur_pos) { out_comps.push_back(std::move(cp)); added++; }
    for (auto &fv : final_voids) { out_comps.push_back(std::move(fv)); added++; }
    return (added > 0) ? BoolStatus::Ok : BoolStatus::Empty;
}

/* Exact intersection of two arbitrary-depth nesting forests `fA` and `fB`:
 *   A = disjoint_union_{depth_A[i] even} (P_A[i] \ children_A(i))
 *   B = disjoint_union_{depth_B[j] even} (P_B[j] \ children_B(j))
 *   A & B = disjoint_union_{i,j even} ((P_A[i] & P_B[j]) \ (children_A(i) U children_B(j))) */
inline BoolStatus pbt_eval_forest_inter(const PbtNestForest &fA, const PbtNestForest &fB,
                                        bool a0_is_U, bool b0_is_U,
                                        std::vector<StrictShell> &out_comps, std::string &err) {
    out_comps.clear();
    const size_t nA = fA.shells.size(), nB = fB.shells.size();
    for (size_t i = 0; i < nA; i++) {
        if ((fA.depth[i] & 1ULL) != 0ULL) continue;
        for (size_t j = 0; j < nB; j++) {
            if ((fB.depth[j] & 1ULL) != 0ULL) continue;
            if (shells_aabb_disjoint(fA.shells[i], fB.shells[j])) continue;
            std::vector<StrictShell> pos_pieces;
            std::vector<StrictShell> voids;
            for (size_t c = 0; c < nA; c++) if (fA.parent[c] == i) voids.push_back(fA.shells[c]);
            for (size_t d = 0; d < nB; d++) if (fB.parent[d] == j) voids.push_back(fB.shells[d]);

            if (a0_is_U && i == 0) {
                pos_pieces.push_back(fB.shells[j]);
            } else if (b0_is_U && j == 0) {
                pos_pieces.push_back(fA.shells[i]);
            } else {
                StrictShell hA, hB, ip; std::string ierr;
                if (!harmonize_pair_w1(fA.shells[i], fB.shells[j], hA, hB, ierr)) {
                    err = ierr; return BoolStatus::Error;
                }
                BoolStatus ist = boolean_op_single_grid(hA, hB, BREP_BSP3D_OP_INTER, ip, ierr);
                if (ist == BoolStatus::Error) { err = ierr; return BoolStatus::Error; }
                if (ist == BoolStatus::Empty) continue;
                std::vector<StrictShell> pcs;
                if (!split_shell_components(ip, pcs, err)) return BoolStatus::Error;
                for (auto &pc : pcs) {
                    if (shell_signed_volume(pc) < 0.0) {
                        StrictShell fl;
                        if (!flip_shell_orientation(pc, fl, err)) return BoolStatus::Error;
                        voids.push_back(std::move(fl));
                    } else pos_pieces.push_back(std::move(pc));
                }
            }
            for (const auto &pp : pos_pieces) {
                BoolStatus hst = pbt_eval_hollow_diff(pp, voids, out_comps, err);
                if (hst == BoolStatus::Error) return BoolStatus::Error;
            }
        }
    }
    return out_comps.empty() ? BoolStatus::Empty : BoolStatus::Ok;
}

/* Live Stage P1b verification gate: runs `leanqbe_brep_pbt_eval_nested_bool_mask` on the
 * verified forests `(fA, fB)` at the exterior cell and across every active nesting chain in
 * `fA`/`fB`, confirming parity-depth membership agreement. */
inline bool pbt_verify_nested_bool_mask_live(const PbtNestForest &fA, const PbtNestForest &fB,
                                             uint64_t op, std::string &err) {
    const size_t nA = fA.shells.size(), nB = fB.shells.size();
    std::vector<uint64_t> inA(nA, 0ULL), inB(nB, 0ULL);
    std::vector<uint64_t> flA(nA, 0ULL), flB(nB, 0ULL);
    BrepPbtNestForestView vA{fA.parent.data(), fA.depth.data(), inA.data(), (uint64_t)nA};
    BrepPbtNestForestView vB{fB.parent.data(), fB.depth.data(), inB.data(), (uint64_t)nB};
    BrepPbtNestedBoolOut nb{};
    /* 1. Exterior cell (all in_shell = 0): must yield in_result == 0 */
    count_x64();
    if (leanqbe_brep_pbt_eval_nested_bool_mask(&vA, &vB, op, &nb, flA.data(), flB.data()) != BREP_OK
        || nb.in_solid_A != 0ULL || nb.in_solid_B != 0ULL || nb.in_result != 0ULL)
        return fail(err, "PolyBoolTotal eval_nested_bool_mask failed on exterior cell");

    /* 2. Evaluate upward-closed chain for every deepest shell in fA (and fB) */
    auto mark_chain = [](const PbtNestForest &f, size_t idx, std::vector<uint64_t> &in_arr) {
        std::fill(in_arr.begin(), in_arr.end(), 0ULL);
        uint64_t cur = (uint64_t)idx;
        while (cur != BREP_PBT_NO_PARENT && cur < f.shells.size()) {
            in_arr[(size_t)cur] = 1ULL;
            cur = f.parent[(size_t)cur];
        }
    };
    for (size_t i = 0; i < nA; i++) {
        mark_chain(fA, i, inA);
        std::fill(inB.begin(), inB.end(), 0ULL);
        count_x64();
        if (leanqbe_brep_pbt_eval_nested_bool_mask(&vA, &vB, op, &nb, flA.data(), flB.data()) != BREP_OK)
            return fail(err, "PolyBoolTotal eval_nested_bool_mask failed on A-chain");
        uint64_t expA = ((fA.depth[i] & 1ULL) == 0ULL) ? 1ULL : 0ULL;
        if (nb.in_solid_A != expA)
            return fail(err, "PolyBoolTotal eval_nested_bool_mask parity mismatch on A-chain");
    }
    for (size_t j = 0; j < nB; j++) {
        std::fill(inA.begin(), inA.end(), 0ULL);
        mark_chain(fB, j, inB);
        count_x64();
        if (leanqbe_brep_pbt_eval_nested_bool_mask(&vA, &vB, op, &nb, flA.data(), flB.data()) != BREP_OK)
            return fail(err, "PolyBoolTotal eval_nested_bool_mask failed on B-chain");
        uint64_t expB = ((fB.depth[j] & 1ULL) == 0ULL) ? 1ULL : 0ULL;
        if (nb.in_solid_B != expB)
            return fail(err, "PolyBoolTotal eval_nested_bool_mask parity mismatch on B-chain");
    }
    /* 3. Mixed (A_chain, B_chain) cross-parity check (deepest shells in A and B simultaneously)! */
    if (nA > 0 && nB > 0) {
        size_t deepA = 0, deepB = 0;
        for (size_t i = 1; i < nA; i++) if (fA.depth[i] > fA.depth[deepA]) deepA = i;
        for (size_t j = 1; j < nB; j++) if (fB.depth[j] > fB.depth[deepB]) deepB = j;
        mark_chain(fA, deepA, inA);
        mark_chain(fB, deepB, inB);
        count_x64();
        if (leanqbe_brep_pbt_eval_nested_bool_mask(&vA, &vB, op, &nb, flA.data(), flB.data()) != BREP_OK)
            return fail(err, "PolyBoolTotal eval_nested_bool_mask failed on mixed (A,B)-chain");
        uint64_t expA = ((fA.depth[deepA] & 1ULL) == 0ULL) ? 1ULL : 0ULL;
        uint64_t expB = ((fB.depth[deepB] & 1ULL) == 0ULL) ? 1ULL : 0ULL;
        uint64_t expRes = (op == BREP_BSP3D_OP_UNION) ? (expA | expB)
                        : (op == BREP_BSP3D_OP_INTER) ? (expA & expB)
                                                      : (expA & (1ULL - expB));
        if (nb.in_solid_A != expA || nb.in_solid_B != expB || nb.in_result != expRes)
            return fail(err, "PolyBoolTotal eval_nested_bool_mask parity mismatch on mixed (A,B)-chain");
    }
    return true;
}

/* Top-level Stage P1b arbitrary-depth multi-shell polyhedral Boolean evaluator. */
inline BoolStatus boolean_op_nested_p1b(const StrictShell &a_in, const StrictShell &b_in,
                                        uint64_t op, StrictShell &out, std::string &err) {
    std::vector<StrictShell> compsA, compsB;
    if (!split_shell_components(a_in, compsA, err) || !split_shell_components(b_in, compsB, err))
        return BoolStatus::Error;
    PbtNestForest fA, fB;
    if (!pbt_build_nesting_forest(compsA, fA, err) || !pbt_build_nesting_forest(compsB, fB, err))
        return BoolStatus::Error;
    if (!pbt_verify_nested_bool_mask_live(fA, fB, op, err))
        return BoolStatus::Error;

    std::vector<StrictShell> out_comps;
    if (op == BREP_BSP3D_OP_INTER) {
        BoolStatus st = pbt_eval_forest_inter(fA, fB, false, false, out_comps, err);
        if (st != BoolStatus::Ok) {
            if (st == BoolStatus::Empty) err = "Boolean intersection is empty";
            return st;
        }
    } else if (op == BREP_BSP3D_OP_DIFF) {
        StrictShell U;
        if (!pbt_make_enclosing_box(fA, fB, U, err)) return BoolStatus::Error;
        PbtNestForest fB_comp;
        if (!pbt_complement_forest(U, fB, fB_comp, err)) return BoolStatus::Error;
        BoolStatus st = pbt_eval_forest_inter(fA, fB_comp, false, true, out_comps, err);
        if (st != BoolStatus::Ok) {
            if (st == BoolStatus::Empty) err = "Boolean produced empty solid";
            return st;
        }
    } else {
        /* UNION = strip_U( (U \ A) & (U \ B) ) — exact at arbitrary depth, zero internal seams! */
        StrictShell U;
        if (!pbt_make_enclosing_box(fA, fB, U, err)) return BoolStatus::Error;
        PbtNestForest fA_comp, fB_comp;
        if (!pbt_complement_forest(U, fA, fA_comp, err) || !pbt_complement_forest(U, fB, fB_comp, err))
            return BoolStatus::Error;
        std::vector<StrictShell> comp_comps;
        BoolStatus st = pbt_eval_forest_inter(fA_comp, fB_comp, true, true, comp_comps, err);
        if (st != BoolStatus::Ok) return BoolStatus::Error;
        double u_vol = shell_signed_volume(U);
        size_t u_idx = comp_comps.size();
        for (size_t k = 0; k < comp_comps.size(); k++) {
            double v = shell_signed_volume(comp_comps[k]);
            if (v > 0.0 && std::abs(v - u_vol) <= 1e-4 * std::max(1.0, u_vol)) {
                u_idx = k;
                break;
            }
        }
        if (u_idx == comp_comps.size())
            return (err = "enclosing box shell missing in De Morgan UNION", BoolStatus::Error);
        for (size_t k = 0; k < comp_comps.size(); k++) {
            if (k == u_idx) continue;
            StrictShell fl;
            if (!flip_shell_orientation(comp_comps[k], fl, err)) return BoolStatus::Error;
            out_comps.push_back(std::move(fl));
        }
        if (out_comps.empty()) { err = "Boolean produced empty solid"; return BoolStatus::Empty; }
    }

    /* Validate the output nesting forest via live `leanqbe_brep_pbt_build_nesting_tree`! */
    PbtNestForest fOut;
    if (!pbt_build_nesting_forest(out_comps, fOut, err)) return BoolStatus::Error;

    out = std::move(out_comps[0]);
    for (size_t i = 1; i < out_comps.size(); i++) {
        StrictShell nxt;
        if (!merge_disjoint_shells(out, out_comps[i], nxt, err)) return BoolStatus::Error;
        out = std::move(nxt);
    }
    return check_shell_wf(out) ? BoolStatus::Ok : (err = "nested Boolean output failed check_shell_wf", BoolStatus::Error);
}

} // namespace dune3d::vkstrict
