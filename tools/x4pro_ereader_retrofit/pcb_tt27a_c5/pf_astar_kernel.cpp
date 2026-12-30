// Fast C++17 4-Layer HVH PathFinder A* Kernel for TTInk-X4P Rev E PCB Routing.
// Zero-allocation generation-stamped arrays + closed-set guard + 16-landmark ALT
// geodesic heuristic on the exact non-convex MagSafe-cutout BOARD_POLY.

#include <cmath>
#include <cstdint>
#include <queue>
#include <vector>
#include <algorithm>

struct PQNode {
    float f;
    float g;
    int32_t k;
    bool operator>(const PQNode& o) const { return f > o.f; }
};

struct AStarWorkspace {
    int32_t total = 0;
    uint32_t gen = 1;
    std::vector<uint32_t> seen_gen;
    std::vector<uint32_t> closed_gen;
    std::vector<float> g_score;
    std::vector<int32_t> parent;
    std::vector<uint32_t> goal_gen;
    uint32_t cur_goal_gen = 1;

    void ensure(int32_t sz) {
        if (total != sz) {
            total = sz;
            seen_gen.assign(sz, 0);
            closed_gen.assign(sz, 0);
            g_score.assign(sz, 1e30f);
            parent.assign(sz, -1);
            goal_gen.assign(sz, 0);
            gen = 1;
            cur_goal_gen = 1;
        }
        if (++gen == 0) {
            std::fill(seen_gen.begin(), seen_gen.end(), 0);
            std::fill(closed_gen.begin(), closed_gen.end(), 0);
            gen = 1;
        }
        if (++cur_goal_gen == 0) {
            std::fill(goal_gen.begin(), goal_gen.end(), 0);
            cur_goal_gen = 1;
        }
    }
};

static AStarWorkspace g_ws;

extern "C" int32_t pf_astar_solve(
    int32_t nx, int32_t ny, float res,
    const int32_t* hard_occ,       // [4 * ny * nx]
    const int32_t* route_occ,      // [4 * ny * nx]
    const float*   hist_occ,       // [4 * ny * nx]
    const uint8_t* static_blocked, // [4 * ny * nx]
    const uint8_t* hard_via_blk,   // [ny * nx]
    const int32_t* route_via_occ,  // [ny * nx]
    const float*   hist_via,       // [ny * nx]
    const float*   congestion,     // [4 * ny * nx]
    const uint8_t* rf_ch_mask,     // [ny * nx]
    const float*   lm_dist,        // [n_lm * ny * nx] exact 2D geodesic landmark distances (or nullptr)
    int32_t        n_lm,
    const int32_t* starts_lxy,     // [3 * n_starts]
    int32_t n_starts,
    const int32_t* goals_lxy,      // [3 * n_goals]
    int32_t n_goals,
    int32_t gx_t, int32_t gy_t,
    float present_fac,
    int32_t strict,
    int32_t fcu_only,
    int32_t allow_rf_channel,
    const float* layer_bias,       // [4]
    float via_base_cost,
    int32_t max_expansions,
    int32_t* out_lxy,              // [3 * out_cap]
    int32_t out_cap
) {
    (void)res;
    if (n_starts <= 0 || n_goals <= 0) return -1;
    const int32_t stride_y = nx;
    const int32_t stride_l = nx * ny;
    const int32_t total = 4 * stride_l;
    g_ws.ensure(total);

    const uint32_t cur_gen = g_ws.gen;
    const uint32_t ggen = g_ws.cur_goal_gen;

    for (int32_t i = 0; i < n_goals; ++i) {
        int32_t li = goals_lxy[3 * i];
        int32_t gx = goals_lxy[3 * i + 1];
        int32_t gy = goals_lxy[3 * i + 2];
        if (li >= 0 && li < 4 && gx >= 0 && gx < nx && gy >= 0 && gy < ny) {
            g_ws.goal_gen[li * stride_l + gy * stride_y + gx] = ggen;
        }
    }

    // Pre-extract landmark distances at goal center (use nearest valid goal cell if gx_t/gy_t is blocked)
    float goal_lm[32];
    int32_t eff_lm = (lm_dist != nullptr && n_lm > 0) ? std::min<int32_t>(n_lm, 32) : 0;
    int32_t goal_cell2d = gy_t * stride_y + gx_t;
    bool goal_lm_valid = (eff_lm > 0 && gx_t >= 0 && gx_t < nx && gy_t >= 0 && gy_t < ny && lm_dist[goal_cell2d] < 1e7f);
    if (!goal_lm_valid && eff_lm > 0) {
        for (int32_t i = 0; i < n_goals; ++i) {
            int32_t gx = goals_lxy[3 * i + 1];
            int32_t gy = goals_lxy[3 * i + 2];
            if (gx >= 0 && gx < nx && gy >= 0 && gy < ny) {
                int32_t c2 = gy * stride_y + gx;
                if (lm_dist[c2] < 1e7f) {
                    goal_cell2d = c2;
                    goal_lm_valid = true;
                    break;
                }
            }
        }
    }
    if (goal_lm_valid) {
        for (int32_t k = 0; k < eff_lm; ++k) {
            goal_lm[k] = lm_dist[k * stride_l + goal_cell2d];
        }
    }

    // Gentle consistent-friendly ALT weight (closed_gen guarantees <= 1 expansion per state!)
    const float h_wt = strict ? 1.18f : 1.15f;

    auto heuristic = [&](int32_t gx_v, int32_t gy_v, int32_t cell2d) -> float {
        float h = float(std::abs(gx_v - gx_t) + std::abs(gy_v - gy_t));
        if (allow_rf_channel) {
            h = std::hypot(float(gx_v - gx_t), float(gy_v - gy_t));
        } else if (goal_lm_valid) {
            // Check landmark 0 validity for cell2d
            float d0 = lm_dist[cell2d];
            if (d0 < 1e7f) {
                float alt = std::fabs(d0 - goal_lm[0]);
                for (int32_t k = 1; k < eff_lm; ++k) {
                    float dk = std::fabs(lm_dist[k * stride_l + cell2d] - goal_lm[k]);
                    if (dk > alt) alt = dk;
                }
                if (alt > h) h = alt;
            }
        }
        return h * h_wt;
    };

    std::priority_queue<PQNode, std::vector<PQNode>, std::greater<PQNode>> pq;
    for (int32_t i = 0; i < n_starts; ++i) {
        int32_t li = starts_lxy[3 * i];
        int32_t gx = starts_lxy[3 * i + 1];
        int32_t gy = starts_lxy[3 * i + 2];
        if (li < 0 || li >= 4 || gx < 0 || gx >= nx || gy < 0 || gy >= ny) continue;
        int32_t cell2d = gy * stride_y + gx;
        int32_t k = li * stride_l + cell2d;
        if (g_ws.goal_gen[k] == ggen) {
            if (out_cap >= 1) { out_lxy[0] = li; out_lxy[1] = gx; out_lxy[2] = gy; }
            return 1;
        }
        g_ws.seen_gen[k] = cur_gen;
        g_ws.g_score[k] = 0.0f;
        g_ws.parent[k] = -1;
        pq.push({heuristic(gx, gy, cell2d), 0.0f, k});
    }

    static const int32_t DX[8] = {1, -1, 0, 0, 1, 1, -1, -1};
    static const int32_t DY[8] = {0, 0, 1, -1, 1, -1, 1, -1};
    static const float SC[8] = {1.0f, 1.0f, 1.0f, 1.0f, 1.41421356f, 1.41421356f, 1.41421356f, 1.41421356f};

    int32_t exp = 0;
    while (!pq.empty() && exp < max_expansions) {
        PQNode cur = pq.top();
        pq.pop();
        if (g_ws.closed_gen[cur.k] == cur_gen) continue;
        g_ws.closed_gen[cur.k] = cur_gen;

        if (g_ws.goal_gen[cur.k] == ggen) {
            std::vector<int32_t> rev;
            int32_t k = cur.k;
            while (k != -1) { rev.push_back(k); k = g_ws.parent[k]; }
            int32_t plen = static_cast<int32_t>(rev.size());
            if (plen > out_cap) return -2;
            for (int32_t i = 0; i < plen; ++i) {
                int32_t pk = rev[plen - 1 - i];
                int32_t li = pk / stride_l;
                int32_t rem = pk - li * stride_l;
                out_lxy[3 * i]     = li;
                out_lxy[3 * i + 1] = rem % stride_y;
                out_lxy[3 * i + 2] = rem / stride_y;
            }
            return plen;
        }

        ++exp;
        const int32_t li = cur.k / stride_l;
        const int32_t rem = cur.k - li * stride_l;
        const int32_t gy = rem / stride_y;
        const int32_t gx = rem - gy * stride_y;
        const float lb = layer_bias[li];
        const int32_t layer_off = li * stride_l;
        // Pure Manhattan (4-way) on non-RF layers eliminates 0.141mm diagonal clearance traps!
        const int n_moves = allow_rf_channel ? 8 : 4;

        for (int m = 0; m < n_moves; ++m) {
            const int32_t nx_g = gx + DX[m];
            const int32_t ny_g = gy + DY[m];
            if (nx_g < 0 || nx_g >= nx || ny_g < 0 || ny_g >= ny) continue;
            const int32_t cell2d = ny_g * stride_y + nx_g;
            const int32_t nk = layer_off + cell2d;
            if (g_ws.closed_gen[nk] == cur_gen) continue;
            int32_t ro = 0;
            if (g_ws.goal_gen[nk] != ggen) {
                if (hard_occ[nk] > 0) continue;
                if (static_blocked[nk]) {
                    if (!(allow_rf_channel && li == 0 && rf_ch_mask[cell2d])) continue;
                }
                ro = route_occ[nk];
                if (strict && ro > 0) continue;
            }
            float dir_pen = 0.0f;
            if (li == 1 && DY[m] != 0) dir_pen = 0.35f;
            else if (li == 2 && DX[m] != 0) dir_pen = 0.35f;
            float hc = hist_occ[nk];
            float ov_pen = (ro > 0) ? std::min(1200.0f, present_fac * ro * (1.0f + hc)) : 0.0f;
            float ng = cur.g + SC[m] * lb + dir_pen + congestion[nk] * 0.14f + hc * 0.35f + ov_pen;
            if (g_ws.seen_gen[nk] != cur_gen || ng < g_ws.g_score[nk]) {
                g_ws.seen_gen[nk] = cur_gen;
                g_ws.g_score[nk] = ng;
                g_ws.parent[nk] = cur.k;
                pq.push({ng + heuristic(nx_g, ny_g, cell2d), ng, nk});
            }
        }

        if (!fcu_only) {
            const int32_t cell2d = gy * stride_y + gx;
            if (!hard_via_blk[cell2d]) {
                const int32_t rvo = route_via_occ[cell2d];
                if (!(strict && rvo > 0)) {
                    const float hvc = hist_via[cell2d];
                    const float v_pen = (rvo > 0) ? std::min(2400.0f, present_fac * 2.5f * rvo * (1.0f + hvc)) : 0.0f;
                    for (int32_t nli = 0; nli < 4; ++nli) {
                        if (nli == li) continue;
                        const int32_t nk = nli * stride_l + cell2d;
                        if (g_ws.closed_gen[nk] == cur_gen) continue;
                        int32_t ro2 = 0;
                        if (g_ws.goal_gen[nk] != ggen) {
                            if (hard_occ[nk] > 0 || static_blocked[nk]) continue;
                            ro2 = route_occ[nk];
                            if (strict && ro2 > 0) continue;
                        }
                        float ng = cur.g + via_base_cost + v_pen + hvc + ((ro2 > 0) ? (present_fac * ro2) : 0.0f);
                        if (g_ws.seen_gen[nk] != cur_gen || ng < g_ws.g_score[nk]) {
                            g_ws.seen_gen[nk] = cur_gen;
                            g_ws.g_score[nk] = ng;
                            g_ws.parent[nk] = cur.k;
                            pq.push({ng + heuristic(gx, gy, cell2d), ng, nk});
                        }
                    }
                }
            }
        }
    }
    return -1;
}

// Fast C++17 2D BFS from seed (sx, sy) on walkable grid (!blocked[y*nx + x]) -> writes float32 distances!
extern "C" void pf_compute_bfs2d(
    int32_t nx, int32_t ny,
    const uint8_t* blocked,
    int32_t sx, int32_t sy,
    float* out_dist
) {
    const int32_t n = nx * ny;
    std::fill(out_dist, out_dist + n, 1e9f);
    if (sx < 0 || sx >= nx || sy < 0 || sy >= ny) return;
    const int32_t s = sy * nx + sx;
    if (blocked[s]) return;
    std::vector<int32_t> q;
    q.reserve(n);
    out_dist[s] = 0.0f;
    q.push_back(s);
    size_t head = 0;
    static const int32_t DX[4] = {1, -1, 0, 0};
    static const int32_t DY[4] = {0, 0, 1, -1};
    while (head < q.size()) {
        int32_t cur = q[head++];
        int32_t cy = cur / nx;
        int32_t cx = cur - cy * nx;
        float nd = out_dist[cur] + 1.0f;
        for (int m = 0; m < 4; ++m) {
            int32_t nx_g = cx + DX[m];
            int32_t ny_g = cy + DY[m];
            if (nx_g < 0 || nx_g >= nx || ny_g < 0 || ny_g >= ny) continue;
            int32_t nk = ny_g * nx + nx_g;
            if (!blocked[nk] && out_dist[nk] > 1e8f) {
                out_dist[nk] = nd;
                q.push_back(nk);
            }
        }
    }
}
