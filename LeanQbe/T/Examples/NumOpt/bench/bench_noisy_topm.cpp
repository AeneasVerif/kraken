#include "bwen_l0_card_fast.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr double INF_D = 1e300;

inline double dot_f(const double *a, const double *b, int n) {
  double s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
  int i = 0, n4 = n & ~3;
  for (; i < n4; i += 4) {
    s0 += a[i] * b[i];
    s1 += a[i + 1] * b[i + 1];
    s2 += a[i + 2] * b[i + 2];
    s3 += a[i + 3] * b[i + 3];
  }
  double s = (s0 + s1) + (s2 + s3);
  for (; i < n; ++i) s += a[i] * b[i];
  return s;
}

inline void axpy_f(double *dst, const double *src, double sc, int n) {
  int i = 0, n4 = n & ~3;
  for (; i < n4; i += 4) {
    dst[i] += sc * src[i];
    dst[i + 1] += sc * src[i + 1];
    dst[i + 2] += sc * src[i + 2];
    dst[i + 3] += sc * src[i + 3];
  }
  for (; i < n; ++i) dst[i] += sc * src[i];
}

struct Prob {
  int n = 0, p = 0;
  const std::vector<double> *Xp = nullptr;
  std::vector<double> y, rho, col_norm2, XTy;
  double y2 = 0.0;
  const double *Xdata() const { return Xp->data(); }
};

bool cholesky_solve(const std::vector<double> &G, const std::vector<double> &b,
                    int m, std::vector<double> &x) {
  if (m == 0) { x.clear(); return true; }
  std::vector<double> L((size_t)m * m, 0.0);
  for (int i = 0; i < m; ++i) {
    for (int j = 0; j <= i; ++j) {
      double sum = G[(size_t)i * m + j];
      for (int k = 0; k < j; ++k) sum -= L[(size_t)i * m + k] * L[(size_t)j * m + k];
      if (i == j) {
        if (!(sum > 1e-18)) return false;
        L[(size_t)i * m + j] = std::sqrt(sum);
      } else {
        L[(size_t)i * m + j] = sum / L[(size_t)j * m + j];
      }
    }
  }
  x.resize(m);
  for (int i = 0; i < m; ++i) {
    double sum = b[i];
    for (int k = 0; k < i; ++k) sum -= L[(size_t)i * m + k] * x[k];
    x[i] = sum / L[(size_t)i * m + i];
  }
  for (int i = m - 1; i >= 0; --i) {
    double sum = x[i];
    for (int k = i + 1; k < m; ++k) sum -= L[(size_t)k * m + i] * x[k];
    x[i] = sum / L[(size_t)i * m + i];
  }
  return true;
}

double solve_active_nnls(const Prob &pr, const std::vector<int> &S,
                         std::vector<double> &u_out, std::vector<double> *r_out = nullptr) {
  int m = (int)S.size();
  u_out.assign(m, 0.0);
  if (m == 0) { if (r_out) *r_out = pr.y; return 0.5 * pr.y2; }
  const double *X = pr.Xdata();
  std::vector<double> G((size_t)m * m, 0.0), b(m, 0.0);
  for (int i = 0; i < m; ++i) {
    int ci = S[i];
    const double *xi = X + (size_t)ci * pr.n;
    b[i] = pr.XTy[ci];
    G[(size_t)i * m + i] = pr.col_norm2[ci] + pr.rho[ci];
    for (int j = i + 1; j < m; ++j) {
      int cj = S[j];
      double gij = dot_f(xi, X + (size_t)cj * pr.n, pr.n);
      G[(size_t)i * m + j] = gij;
      G[(size_t)j * m + i] = gij;
    }
  }
  std::vector<uint8_t> in_pass(m, 1);
  for (int iter = 0; iter < 4 * m + 16; ++iter) {
    std::vector<int> P;
    for (int i = 0; i < m; ++i) if (in_pass[i]) P.push_back(i);
    int mp = (int)P.size();
    std::vector<double> s_P(mp, 0.0);
    if (mp > 0) {
      std::vector<double> GP((size_t)mp * mp, 0.0), bP(mp, 0.0);
      for (int i = 0; i < mp; ++i) {
        bP[i] = b[P[i]];
        for (int j = 0; j < mp; ++j) GP[(size_t)i * mp + j] = G[(size_t)P[i] * m + P[j]];
      }
      if (!cholesky_solve(GP, bP, mp, s_P)) break;
    }
    bool all_pos = true;
    for (int i = 0; i < mp; ++i) if (s_P[i] <= 0.0) { all_pos = false; break; }
    if (all_pos) {
      std::fill(u_out.begin(), u_out.end(), 0.0);
      for (int i = 0; i < mp; ++i) u_out[P[i]] = s_P[i];
      int best_add = -1; double min_grad = -1e-11;
      for (int i = 0; i < m; ++i) {
        if (in_pass[i]) continue;
        double grad = -b[i];
        for (int j = 0; j < m; ++j) grad += G[(size_t)i * m + j] * u_out[j];
        if (grad < min_grad) { min_grad = grad; best_add = i; }
      }
      if (best_add < 0) break;
      in_pass[best_add] = 1;
    } else {
      double alpha = INF_D; int drop_idx = -1;
      for (int i = 0; i < mp; ++i) {
        if (s_P[i] <= 0.0) {
          double denom = u_out[P[i]] - s_P[i];
          double a = (denom > 1e-18) ? (u_out[P[i]] / denom) : 0.0;
          if (a < alpha) { alpha = a; drop_idx = P[i]; }
        }
      }
      alpha = std::clamp(alpha, 0.0, 1.0);
      for (int i = 0; i < mp; ++i) {
        int idx = P[i];
        u_out[idx] = std::max(0.0, u_out[idx] + alpha * (s_P[i] - u_out[idx]));
        if (u_out[idx] <= 1e-15) { u_out[idx] = 0.0; in_pass[idx] = 0; }
      }
      if (drop_idx >= 0) { u_out[drop_idx] = 0.0; in_pass[drop_idx] = 0; }
    }
  }
  std::vector<double> r_loc = pr.y;
  double reg = 0.0;
  for (int i = 0; i < m; ++i) {
    if (u_out[i] > 0.0) {
      int ci = S[i];
      axpy_f(r_loc.data(), X + (size_t)ci * pr.n, -u_out[i], pr.n);
      reg += 0.5 * pr.rho[ci] * u_out[i] * u_out[i];
    }
  }
  double obj = 0.5 * dot_f(r_loc.data(), r_loc.data(), pr.n) + reg;
  if (r_out) *r_out = std::move(r_loc);
  return obj;
}

struct CandSol {
  std::vector<int> supp;
  std::vector<double> vals;
  double obj = INF_D;
};

struct RunRes {
  std::vector<CandSol> pool;
  double lb = -INF_D;
  double ub = INF_D;
  double gap = 1.0;
  double ms = 0.0;
  bool optimal = false;
  std::vector<double> arrival_ms; /* optional per-pool timestamps */
};

/* OMP_NNLS */
RunRes run_omp_nnls(const Prob &pr, int K) {
  auto t0 = std::chrono::steady_clock::now();
  std::vector<int> A;
  std::vector<uint8_t> in_A(pr.p, 0);
  std::vector<double> r = pr.y, u;
  double obj = 0.5 * pr.y2;
  for (int q = 1; q <= std::min(K, pr.p); ++q) {
    int best_j = -1; double best_sc = -1.0;
    const double *X = pr.Xdata();
    for (int j = 0; j < pr.p; ++j) {
      if (in_A[j]) continue;
      double c = dot_f(X + (size_t)j * pr.n, r.data(), pr.n);
      if (c > 0.0) {
        double sc = (c * c) / (pr.col_norm2[j] + pr.rho[j]);
        if (sc > best_sc) { best_sc = sc; best_j = j; }
      }
    }
    if (best_j < 0) {
      for (int j = 0; j < pr.p; ++j) if (!in_A[j]) { best_j = j; break; }
    }
    A.push_back(best_j);
    in_A[best_j] = 1;
    obj = solve_active_nnls(pr, A, u, &r);
  }
  CandSol cs;
  for (size_t i = 0; i < A.size(); ++i) {
    if (u[i] > 1e-12) { cs.supp.push_back(A[i]); cs.vals.push_back(u[i]); }
  }
  cs.obj = obj;
  RunRes res;
  res.pool.push_back(std::move(cs));
  res.ub = obj;
  res.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
  return res;
}

/* ABESS + 1-swap beam collecting up to M distinct supports */
RunRes run_abess_beam(const Prob &pr, int K, int M, double max_sec) {
  auto t0 = std::chrono::steady_clock::now();
  std::map<std::vector<int>, CandSol> seen;
  const double *X = pr.Xdata();

  auto offer = [&](std::vector<int> A) {
    std::vector<double> u;
    double obj = solve_active_nnls(pr, A, u);
    CandSol cs;
    for (size_t i = 0; i < A.size(); ++i) {
      if (u[i] > 1e-12) { cs.supp.push_back(A[i]); cs.vals.push_back(u[i]); }
    }
    std::vector<int> idx(cs.supp.size());
    std::iota(idx.begin(), idx.end(), 0);
    std::sort(idx.begin(), idx.end(), [&](int a, int b) { return cs.supp[a] < cs.supp[b]; });
    CandSol sorted_cs;
    sorted_cs.obj = obj;
    for (int id : idx) { sorted_cs.supp.push_back(cs.supp[id]); sorted_cs.vals.push_back(cs.vals[id]); }
    if (!sorted_cs.supp.empty() && !seen.count(sorted_cs.supp)) {
      seen[sorted_cs.supp] = std::move(sorted_cs);
    }
  };

  /* Run ABESS from cold top-K and from several random/diverse marginal seeds */
  int q = std::min(K, pr.p);
  std::vector<std::pair<double, int>> marg(pr.p);
  for (int j = 0; j < pr.p; ++j) {
    double pos = std::max(0.0, pr.XTy[j]);
    marg[j] = {0.5 * pos * pos / (pr.col_norm2[j] + pr.rho[j]), j};
  }
  std::sort(marg.begin(), marg.end(), [](const auto &a, const auto &b) { return a.first > b.first; });

  int n_starts = std::min(6, std::max(1, pr.p - q + 1));
  std::vector<int> best_A; double best_obj = INF_D;
  for (int st = 0; st < n_starts; ++st) {
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (el > max_sec) break;
    std::vector<int> A(q);
    for (int i = 0; i < q; ++i) A[i] = marg[std::min(pr.p - 1, i + (st > 0 ? st : 0))].second;
    std::sort(A.begin(), A.end());
    A.erase(std::unique(A.begin(), A.end()), A.end());
    for (int j = 0; j < pr.p && (int)A.size() < q; ++j) {
      if (std::find(A.begin(), A.end(), marg[j].second) == A.end()) A.push_back(marg[j].second);
    }
    std::vector<uint8_t> in_A(pr.p, 0);
    for (int c : A) in_A[c] = 1;
    std::vector<double> u, r;
    double obj = solve_active_nnls(pr, A, u, &r);
    offer(A);
    int s_max = std::min({q, pr.p - q, 4});
    for (int it = 0; it < 20; ++it) {
      el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
      if (el > max_sec) break;
      std::vector<std::pair<double, int>> bw(q), fw;
      for (int i = 0; i < q; ++i) {
        int ci = A[i];
        bw[i] = {0.5 * (pr.col_norm2[ci] + pr.rho[ci]) * u[i] * u[i], ci};
      }
      std::sort(bw.begin(), bw.end());
      for (int j = 0; j < pr.p; ++j) {
        if (in_A[j]) continue;
        double pos = std::max(0.0, dot_f(X + (size_t)j * pr.n, r.data(), pr.n));
        fw.push_back({0.5 * pos * pos / (pr.col_norm2[j] + pr.rho[j]), j});
      }
      if ((int)fw.size() < s_max) break;
      std::partial_sort(fw.begin(), fw.begin() + s_max, fw.end(),
                        [](const auto &a, const auto &b) { return a.first > b.first; });
      bool imp = false;
      for (int ks = 1; ks <= s_max; ++ks) {
        std::vector<uint8_t> drp(pr.p, 0);
        for (int t = 0; t < ks; ++t) drp[bw[t].second] = 1;
        std::vector<int> cand;
        for (int ci : A) if (!drp[ci]) cand.push_back(ci);
        for (int t = 0; t < ks; ++t) cand.push_back(fw[t].second);
        std::vector<double> uc, rc;
        double oc = solve_active_nnls(pr, cand, uc, &rc);
        offer(cand);
        if (oc < obj - 1e-11 * std::max(1.0, obj)) {
          for (int ci : A) in_A[ci] = 0;
          A = std::move(cand);
          for (int ci : A) in_A[ci] = 1;
          u = std::move(uc); r = std::move(rc); obj = oc; imp = true; break;
        }
      }
      if (!imp) break;
    }
    if (obj < best_obj) { best_obj = obj; best_A = A; }
  }
  /* 1-swap neighbor diversity around best_A */
  for (int drop_i = 0; drop_i < (int)best_A.size(); ++drop_i) {
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (el > max_sec || (int)seen.size() >= M * 2) break;
    std::vector<uint8_t> in_b(pr.p, 0);
    for (int c : best_A) in_b[c] = 1;
    std::vector<int> base;
    for (int i = 0; i < (int)best_A.size(); ++i) if (i != drop_i) base.push_back(best_A[i]);
    std::vector<double> bu, br;
    solve_active_nnls(pr, base, bu, &br);
    std::vector<std::pair<double, int>> cands;
    for (int j = 0; j < pr.p; ++j) {
      if (in_b[j]) continue;
      double pos = std::max(0.0, dot_f(X + (size_t)j * pr.n, br.data(), pr.n));
      cands.push_back({0.5 * pos * pos / (pr.col_norm2[j] + pr.rho[j]), j});
    }
    int lim = std::min(6, (int)cands.size());
    std::partial_sort(cands.begin(), cands.begin() + lim, cands.end(),
                      [](const auto &a, const auto &b) { return a.first > b.first; });
    for (int t = 0; t < lim; ++t) {
      auto S = base; S.push_back(cands[t].second); offer(S);
    }
  }
  RunRes res;
  for (auto &kv : seen) res.pool.push_back(std::move(kv.second));
  std::sort(res.pool.begin(), res.pool.end(), [](const CandSol &a, const CandSol &b) { return a.obj < b.obj; });
  if ((int)res.pool.size() > M) res.pool.resize(M);
  if (!res.pool.empty()) res.ub = res.pool[0].obj;
  res.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
  return res;
}

/* Perspective CD BnB competitor (El0ps_card, L0BnB, SeqNoGood_BnB) */
inline double persp_prox_nn(double c, double a, double lam0, double rho_j, int st) {
  if (st == 1 || c <= 0.0) return 0.0;
  double denom = a + rho_j;
  if (st == 2) return c / denom;
  double tau = (rho_j > 0.0) ? std::sqrt(2.0 * lam0 / rho_j) : INF_D;
  double gamma = (rho_j > 0.0) ? std::sqrt(2.0 * lam0 * rho_j) : 0.0;
  if (c <= gamma) return 0.0;
  double b_lin = (c - gamma) / a;
  if (b_lin <= tau) return b_lin;
  double b_quad = c / denom;
  return (b_quad < tau) ? tau : b_quad;
}

double eval_card_dual_lb(const Prob &pr, const std::vector<int> &st,
                         const std::vector<double> &r, int K_rem) {
  double r2 = dot_f(r.data(), r.data(), pr.n);
  double yr = dot_f(pr.y.data(), r.data(), pr.n);
  if (yr <= 0.0) return 0.0;
  double fixed_conj = 0.0;
  std::vector<double> free_g;
  const double *X = pr.Xdata();
  for (int j = 0; j < pr.p; ++j) {
    if (st[j] == 1) continue;
    double v = dot_f(X + (size_t)j * pr.n, r.data(), pr.n);
    if (v <= 0.0) continue;
    double g = 0.5 * v * v / pr.rho[j];
    if (st[j] == 2) fixed_conj += g; else free_g.push_back(g);
  }
  double top_free = 0.0;
  if (K_rem > 0 && !free_g.empty()) {
    int take = std::min(K_rem, (int)free_g.size());
    std::nth_element(free_g.begin(), free_g.begin() + take, free_g.end(), std::greater<double>());
    for (int i = 0; i < take; ++i) top_free += free_g[i];
  }
  double G_sum = fixed_conj + top_free;
  double denom = r2 + 2.0 * G_sum;
  double ray_lb = (denom > 1e-30) ? (0.5 * yr * yr / denom) : 0.0;
  return std::max({0.0, ray_lb, yr - 0.5 * r2 - G_sum});
}

struct CompNode {
  double lb = -INF_D;
  std::vector<int> st;
  std::vector<double> beta_warm;
  bool operator>(const CompNode &o) const { return lb > o.lb; }
};

double eval_prune_nnls(const Prob &pr, const std::vector<double> &beta, int K,
                       std::vector<int> &supp_out, std::vector<double> &vals_out,
                       const std::vector<std::vector<int>> *forbidden) {
  std::vector<std::pair<double, int>> nz;
  for (int j = 0; j < pr.p; ++j) {
    if (beta[j] > 1e-12) nz.push_back({0.5 * (pr.col_norm2[j] + pr.rho[j]) * beta[j] * beta[j], j});
  }
  if ((int)nz.size() > K) {
    std::partial_sort(nz.begin(), nz.begin() + K, nz.end(),
                      [](const auto &a, const auto &b) { return a.first > b.first; });
    nz.resize(K);
  }
  std::vector<int> S;
  for (auto &kv : nz) S.push_back(kv.second);
  std::sort(S.begin(), S.end());
  if (forbidden) for (auto &f : *forbidden) if (S == f) return INF_D;
  double obj = solve_active_nnls(pr, S, vals_out);
  supp_out.clear(); std::vector<double> cv;
  for (size_t i = 0; i < S.size(); ++i) {
    if (vals_out[i] > 1e-12) { supp_out.push_back(S[i]); cv.push_back(vals_out[i]); }
  }
  vals_out = std::move(cv);
  if (forbidden) for (auto &f : *forbidden) if (supp_out == f) return INF_D;
  return obj;
}

RunRes run_bnb_comp(const Prob &pr, int K, bool use_ws_cd, double tol_rel, double max_sec,
                    const std::vector<std::vector<int>> *forbidden = nullptr) {
  auto t0 = std::chrono::steady_clock::now();
  RunRes res;
  std::vector<double> gains(pr.p);
  for (int j = 0; j < pr.p; ++j) {
    double pos = std::max(0.0, pr.XTy[j]);
    gains[j] = 0.5 * pos * pos / (pr.col_norm2[j] + pr.rho[j]);
  }
  std::sort(gains.begin(), gains.end(), std::greater<double>());
  double lam0 = (K < pr.p) ? std::max(1e-8, 0.25 * gains[K]) : 1e-6;

  RunRes ab = run_abess_beam(pr, K, 8, std::min(0.3, max_sec * 0.3));
  double ub = INF_D;
  std::vector<int> best_supp; std::vector<double> best_vals;
  for (auto &c : ab.pool) {
    bool forb = false;
    if (forbidden) for (auto &f : *forbidden) if (c.supp == f) { forb = true; break; }
    if (!forb && c.obj < ub) { ub = c.obj; best_supp = c.supp; best_vals = c.vals; }
  }

  auto relax_node = [&](const std::vector<int> &st, std::vector<double> &beta, int K_rem,
                        int &bvar, std::vector<int> &ls, std::vector<double> &lv, double &lo) -> double {
    bvar = -1; lo = INF_D;
    std::vector<int> f1;
    for (int j = 0; j < pr.p; ++j) { if (st[j] == 2) f1.push_back(j); if (st[j] == 1) beta[j] = 0.0; }
    if (K_rem < 0) return INF_D;
    if (K_rem == 0) {
      std::sort(f1.begin(), f1.end());
      if (forbidden) for (auto &f : *forbidden) if (f1 == f) return INF_D;
      lo = solve_active_nnls(pr, f1, lv); ls = std::move(f1); return lo;
    }
    const double *X = pr.Xdata();
    std::vector<double> r = pr.y;
    for (int j = 0; j < pr.p; ++j) if (beta[j] > 0.0) axpy_f(r.data(), X + (size_t)j * pr.n, -beta[j], pr.n);
    double lb = -INF_D;
    if (use_ws_cd) {
      std::vector<int> ws;
      for (int j = 0; j < pr.p; ++j) if (st[j] == 2 || beta[j] > 0.0) ws.push_back(j);
      for (int out = 0; out < 8; ++out) {
        for (int sw = 0; sw < 12; ++sw) {
          double md = 0.0;
          for (int j : ws) {
            const double *xj = X + (size_t)j * pr.n;
            double ob = beta[j], lj2 = pr.col_norm2[j];
            double nb = persp_prox_nn(dot_f(xj, r.data(), pr.n) + lj2 * ob, lj2, lam0, pr.rho[j], st[j]);
            double d = nb - ob;
            if (d != 0.0) { beta[j] = nb; axpy_f(r.data(), xj, -d, pr.n); md = std::max(md, std::fabs(d)); }
          }
          if (md < 1e-8) break;
        }
        lb = std::max(lb, eval_card_dual_lb(pr, st, r, K_rem));
        if (lb >= ub - 1e-8) break;
        bool added = false;
        for (int j = 0; j < pr.p; ++j) {
          if (st[j] == 1) continue;
          const double *xj = X + (size_t)j * pr.n;
          double ob = beta[j], lj2 = pr.col_norm2[j];
          double nb = persp_prox_nn(dot_f(xj, r.data(), pr.n) + lj2 * ob, lj2, lam0, pr.rho[j], st[j]);
          double d = nb - ob;
          if (std::fabs(d) > 1e-7) {
            beta[j] = nb; axpy_f(r.data(), xj, -d, pr.n);
            if (std::find(ws.begin(), ws.end(), j) == ws.end()) { ws.push_back(j); added = true; }
          }
        }
        if (!added) { lb = std::max(lb, eval_card_dual_lb(pr, st, r, K_rem)); break; }
      }
    } else {
      for (int sw = 0; sw < 50; ++sw) {
        double md = 0.0;
        for (int j = 0; j < pr.p; ++j) {
          if (st[j] == 1) continue;
          const double *xj = X + (size_t)j * pr.n;
          double ob = beta[j], lj2 = pr.col_norm2[j];
          double nb = persp_prox_nn(dot_f(xj, r.data(), pr.n) + lj2 * ob, lj2, lam0, pr.rho[j], st[j]);
          double d = nb - ob;
          if (d != 0.0) { beta[j] = nb; axpy_f(r.data(), xj, -d, pr.n); md = std::max(md, std::fabs(d)); }
        }
        if ((sw + 1) % 10 == 0 || md < 1e-8) {
          lb = std::max(lb, eval_card_dual_lb(pr, st, r, K_rem));
          if (lb >= ub - 1e-8 || md < 1e-8) break;
        }
      }
    }
    double best_sc = -1.0;
    for (int j = 0; j < pr.p; ++j) {
      if (st[j] != 0) continue;
      double sc = (beta[j] > 0.0) ? (1e3 + beta[j]) : std::max(0.0, dot_f(X + (size_t)j * pr.n, r.data(), pr.n));
      if (sc > best_sc) { best_sc = sc; bvar = j; }
    }
    return lb;
  };

  std::priority_queue<CompNode, std::vector<CompNode>, std::greater<CompNode>> pq;
  CompNode root; root.st.assign(pr.p, 0); root.beta_warm.assign(pr.p, 0.0);
  int rbv = -1; std::vector<int> rls; std::vector<double> rlv; double rlo = INF_D;
  root.lb = relax_node(root.st, root.beta_warm, K, rbv, rls, rlv, rlo);
  if (rlo < ub) { ub = rlo; best_supp = rls; best_vals = rlv; }
  double global_lb = root.lb;
  if (root.lb < ub - tol_rel * std::max(1.0, std::fabs(ub)) && rbv >= 0) pq.push(std::move(root));

  uint64_t nodes = 1;
  bool timed_out = false;
  while (!pq.empty()) {
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (el > max_sec || nodes >= 150000ULL) { timed_out = true; break; }
    CompNode cur = std::move(const_cast<CompNode &>(pq.top())); pq.pop();
    global_lb = std::max(global_lb, cur.lb);
    if (ub - global_lb <= tol_rel * std::max(1.0, std::fabs(ub))) break;
    if (cur.lb >= ub - tol_rel * std::max(1.0, std::fabs(ub))) continue;
    int n1 = 0; for (int v : cur.st) if (v == 2) n1++;
    int Kr = K - n1; if (Kr <= 0) continue;
    int bv = -1; double bsc = -1.0;
    for (int j = 0; j < pr.p; ++j) if (cur.st[j] == 0) {
      double sc = cur.beta_warm[j] > 0.0 ? (1e3 + cur.beta_warm[j]) : std::max(0.0, pr.XTy[j]);
      if (sc > bsc) { bsc = sc; bv = j; }
    }
    if (bv < 0) continue;
    for (int bval : {2, 1}) {
      CompNode ch; ch.st = cur.st; ch.st[bv] = bval;
      int cn1 = n1 + (bval == 2 ? 1 : 0), cKr = K - cn1;
      if (cKr < 0) continue;
      ch.beta_warm = cur.beta_warm; if (bval == 1) ch.beta_warm[bv] = 0.0;
      int nbv = -1; std::vector<int> cls; std::vector<double> clv; double clo = INF_D;
      ch.lb = std::max(cur.lb, relax_node(ch.st, ch.beta_warm, cKr, nbv, cls, clv, clo));
      nodes++;
      if (clo < ub) { ub = clo; best_supp = cls; best_vals = clv; }
      std::vector<int> ps; std::vector<double> pv;
      double po = eval_prune_nnls(pr, ch.beta_warm, K, ps, pv, forbidden);
      if (po < ub) { ub = po; best_supp = std::move(ps); best_vals = std::move(pv); }
      if (cKr > 0 && ch.lb < ub - tol_rel * std::max(1.0, std::fabs(ub)) && nbv >= 0) pq.push(std::move(ch));
    }
  }
  if (pq.empty() && !timed_out) global_lb = ub;
  if (!best_supp.empty()) res.pool.push_back({best_supp, best_vals, ub});
  res.lb = global_lb; res.ub = ub;
  res.gap = (ub < INF_D * 0.5 && global_lb > -INF_D * 0.5) ? std::max(0.0, ub - global_lb) / std::max(1.0, std::fabs(ub)) : 1.0;
  res.optimal = (!timed_out && ub < INF_D * 0.5 && res.gap <= tol_rel);
  res.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
  return res;
}

RunRes run_seq_nogood(const Prob &pr, int K, int M, double tol_rel, double max_sec) {
  auto t0 = std::chrono::steady_clock::now();
  RunRes res;
  std::vector<std::vector<int>> forbidden;
  bool all_opt = true;
  for (int m = 0; m < M; ++m) {
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    double rem = max_sec - el;
    if (rem <= 0.002) { all_opt = false; break; }
    RunRes sm = run_bnb_comp(pr, K, true, tol_rel, rem, &forbidden);
    if (!sm.optimal) all_opt = false;
    if (sm.pool.empty()) { all_opt = false; break; }
    std::vector<int> ss = sm.pool[0].supp;
    std::sort(ss.begin(), ss.end());
    forbidden.push_back(std::move(ss));
    res.pool.push_back(std::move(sm.pool[0]));
    res.arrival_ms.push_back(std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count());
    if (m == 0) { res.ub = sm.ub; res.lb = sm.lb; res.gap = sm.gap; }
  }
  res.optimal = all_opt && ((int)res.pool.size() == M);
  res.ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
  return res;
}

} /* namespace */

struct NoisyTask {
  std::string tier, ds, tag, noise_model, x_path, y_path, comp_path;
  u64 n, p, k_true, snr_db;
  f64 eff_snr_db, y_clean_norm;
  std::vector<u32> supp_true, comp_true;
  std::vector<f64> coeffs_true;
};

static std::vector<u32> parse_u32_csv(const std::string &s) {
  std::vector<u32> out; std::stringstream ss(s); std::string it;
  while (std::getline(ss, it, ',')) if (!it.empty()) out.push_back((u32)std::stoul(it));
  return out;
}
static std::vector<f64> parse_f64_csv(const std::string &s) {
  std::vector<f64> out; std::stringstream ss(s); std::string it;
  while (std::getline(ss, it, ',')) if (!it.empty()) out.push_back(std::stod(it));
  return out;
}

static std::vector<u8> build_bwn1(u64 n, u64 p, const f64 *X, const f64 *y) {
  u64 sz = bwen_prob_bytes_size(n, p, 0ULL);
  std::vector<u8> buf(sz, 0);
  bwen_wr_u64(buf.data(), 0ULL, BWEN_WIRE_MAGIC);
  bwen_wr_u64(buf.data(), 8ULL, BWEN_WIRE_VERSION);
  bwen_wr_u64(buf.data(), 16ULL, n);
  bwen_wr_u64(buf.data(), 24ULL, p);
  bwen_wr_u64(buf.data(), 32ULL, 0ULL);
  bwen_wr_u64(buf.data(), 40ULL, 0ULL);
  bwen_wr_u64(buf.data(), 48ULL, 0ULL);
  bwen_wr_u64(buf.data(), 56ULL, sz);
  size_t off = BWEN_WIRE_HDR_BYTES;
  std::memcpy(buf.data() + off, X, (size_t)n * p * 8ULL); off += (size_t)n * p * 8ULL;
  std::memcpy(buf.data() + off, y, (size_t)n * 8ULL); off += (size_t)n * 8ULL;
  off += 2ULL * (size_t)p * 8ULL; /* lam_pos, lam_neg = 0 */
  f64 *rho = (f64 *)(buf.data() + off);
  for (u64 j = 0; j < p; ++j) rho[j] = 1e-4;
  off += (size_t)p * 8ULL;
  off += (size_t)p * 8ULL; /* lo = 0 */
  f64 *hi = (f64 *)(buf.data() + off);
  for (u64 j = 0; j < p; ++j) hi[j] = iv_pinf();
  return buf;
}

static RunRes run_ours_pool(const std::vector<u8> &pbuf, const std::vector<u32> *comp_ids,
                            u64 n, u64 p, u64 K, u64 M, f64 tol_rel, u64 budget_us,
                            std::vector<u8> &work) {
  u64 wb = bwen_l0_card_fast_work_bytes(n, p, K, M);
  if (work.size() < wb) work.resize(wb, 0);
  bool use_comp = (comp_ids != nullptr);
  u64 flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL | L0_CARD_FAST_FLAG_GRAM |
              L0_CARD_FAST_FLAG_STRONG | (use_comp ? L0_CARD_FAST_FLAG_COMP_DISTINCT : 0ULL);
  size_t cfg_sz = L0_CARD_FAST_CFG_HDR + (use_comp ? (size_t)p * 8ULL + (size_t)bwen_align8(p * 4ULL) : 0);
  std::vector<u8> cfg(cfg_sz, 0);
  bwen_wr_f64(cfg.data(), 0ULL, tol_rel);
  bwen_wr_u64(cfg.data(), 8ULL, 200000ULL);
  bwen_wr_u64(cfg.data(), 16ULL, flags);
  bwen_wr_u64(cfg.data(), 24ULL, K);
  bwen_wr_u64(cfg.data(), 32ULL, M);
  bwen_wr_u64(cfg.data(), 40ULL, budget_us);
  bwen_wr_u64(cfg.data(), 48ULL, 0ULL);
  if (use_comp) {
    std::memcpy(cfg.data() + L0_CARD_FAST_CFG_HDR + (size_t)p * 8ULL, comp_ids->data(), (size_t)p * 4ULL);
  }
  auto t0 = std::chrono::steady_clock::now();
  u64 ok = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(), work.data(), wb);
  f64 ms = std::chrono::duration<f64, std::milli>(std::chrono::steady_clock::now() - t0).count();
  RunRes res;
  res.ms = ms;
  res.optimal = (ok != 0ULL);
  res.lb = bwen_rd_f64(work.data(), 8ULL);
  res.ub = bwen_rd_f64(work.data(), 16ULL);
  res.gap = (iv_is_finite(res.ub) && iv_is_finite(res.lb))
                ? std::max(0.0, res.ub - res.lb) / std::max(1.0, std::fabs(res.ub)) : 1.0;
  u64 m_found = bwen_rd_u64(work.data(), 48ULL);
  const f64 *beta = (const f64 *)(work.data() + L0_CARD_FAST_OUT_HDR);
  const f64 *pool_P = beta + p;
  const u64 *pool_nnz = (const u64 *)(pool_P + M);
  const u32 *pool_supp = (const u32 *)(pool_nnz + M);
  const f64 *pool_vals = (const f64 *)(pool_supp + bwen_align8(M * K * 4ULL) / 4ULL);
  for (u64 m = 0; m < m_found; ++m) {
    CandSol cs;
    cs.obj = pool_P[m];
    u64 nz = pool_nnz[m];
    for (u64 t = 0; t < nz; ++t) {
      cs.supp.push_back((int)pool_supp[m * K + t]);
      cs.vals.push_back(pool_vals[m * K + t]);
    }
    res.pool.push_back(std::move(cs));
  }
  return res;
}

int main(int argc, char **argv) {
  std::string tasks_path, out_roc_path, out_tol_path, out_path_csv;
  int shard = 0, nshards = 1;
  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--tasks" && i + 1 < argc) tasks_path = argv[++i];
    else if (a == "--out-roc" && i + 1 < argc) out_roc_path = argv[++i];
    else if (a == "--out-tol" && i + 1 < argc) out_tol_path = argv[++i];
    else if (a == "--out-path" && i + 1 < argc) out_path_csv = argv[++i];
    else if (a == "--shard" && i + 1 < argc) shard = std::atoi(argv[++i]);
    else if (a == "--nshards" && i + 1 < argc) nshards = std::atoi(argv[++i]);
  }
  std::ifstream tf(tasks_path);
  std::vector<NoisyTask> tasks;
  std::string line;
  while (std::getline(tf, line)) {
    if (line.empty()) continue;
    std::stringstream ss(line); std::string f[16];
    for (int i = 0; i < 16; ++i) std::getline(ss, f[i], '\t');
    NoisyTask nt;
    nt.tier = f[0]; nt.ds = f[1]; nt.tag = f[2];
    nt.n = std::stoull(f[3]); nt.p = std::stoull(f[4]);
    nt.k_true = std::stoull(f[5]); nt.snr_db = std::stoull(f[6]);
    nt.eff_snr_db = std::stod(f[7]); nt.noise_model = f[8];
    nt.supp_true = parse_u32_csv(f[9]);
    nt.comp_true = parse_u32_csv(f[10]);
    nt.coeffs_true = parse_f64_csv(f[11]);
    nt.y_clean_norm = std::stod(f[12]);
    nt.x_path = f[13]; nt.y_path = f[14]; nt.comp_path = f[15];
    tasks.push_back(std::move(nt));
  }

  FILE *f_roc = std::fopen(out_roc_path.c_str(), "w");
  FILE *f_tol = out_tol_path.empty() ? nullptr : std::fopen(out_tol_path.c_str(), "w");
  FILE *f_path = out_path_csv.empty() ? nullptr : std::fopen(out_path_csv.c_str(), "w");
  const int m_cuts[7] = {1, 2, 3, 5, 10, 15, 20};
  const int b_vals[6] = {1, 5, 20, 100, 1000, 5000};
  const char *b_labs[6] = {"1ms", "5ms", "20ms", "100ms", "1000ms", "CERT-OPT"};

  if (shard == 0) {
    std::fprintf(f_roc, "tier,dataset_id,tag,n,p,sparsity_k,snr_db,eff_snr_db,noise_model,"
                        "solver,budget_label,budget_ms,time_ms,certified_opt,gap,m_returned");
    for (int m : m_cuts) {
      std::fprintf(f_roc, ",exact_hit_at_%d,acceptable_hit_at_%d,best_compound_f1_at_%d,best_spec_rel_err_at_%d", m, m, m, m);
    }
    std::fprintf(f_roc, "\n");
    if (f_tol) std::fprintf(f_tol, "tier,dataset_id,tag,sparsity_k,snr_db,noise_model,tol_rel,solver,time_ms,certified_opt,gap,exact_hit_at_1,acceptable_hit_at_20,best_compound_f1_at_20\n");
    if (f_path) std::fprintf(f_path, "tier,dataset_id,tag,sparsity_k,snr_db,noise_model,q,obj,lb,rel_gap,path_ms,compound_f1,exact_f1,certified_opt\n");
  }

  std::map<std::string, std::vector<f64>> x_cache;
  std::map<std::string, std::vector<u32>> comp_cache;
  std::vector<u8> work;

  for (size_t ti = 0; ti < tasks.size(); ++ti) {
    if ((int)(ti % nshards) != shard) continue;
    const NoisyTask &nt = tasks[ti];
    if (!x_cache.count(nt.ds)) {
      std::vector<f64> X((size_t)nt.n * nt.p);
      std::ifstream xf(nt.x_path, std::ios::binary);
      xf.read((char *)X.data(), (std::streamsize)(X.size() * 8ULL));
      x_cache[nt.ds] = std::move(X);
      std::vector<u32> cm(nt.p);
      std::ifstream cf(nt.comp_path, std::ios::binary);
      cf.read((char *)cm.data(), (std::streamsize)(nt.p * 4ULL));
      comp_cache[nt.ds] = std::move(cm);
    }
    const std::vector<f64> &X = x_cache[nt.ds];
    const std::vector<u32> &comp_id = comp_cache[nt.ds];
    std::vector<f64> y_obs(nt.n);
    { std::ifstream yf(nt.y_path, std::ios::binary); yf.read((char *)y_obs.data(), (std::streamsize)(nt.n * 8ULL)); }
    std::vector<f64> y_clean(nt.n, 0.0);
    for (size_t k = 0; k < nt.supp_true.size(); ++k) {
      const f64 *xk = X.data() + (size_t)nt.supp_true[k] * nt.n;
      for (u64 i = 0; i < nt.n; ++i) y_clean[i] += xk[i] * nt.coeffs_true[k];
    }
    std::vector<u8> pbuf = build_bwn1(nt.n, nt.p, X.data(), y_obs.data());

    Prob pr;
    pr.n = (int)nt.n; pr.p = (int)nt.p; pr.Xp = &X;
    pr.y = y_obs; pr.rho.assign(nt.p, 1e-4);
    pr.col_norm2.resize(nt.p); pr.XTy.resize(nt.p);
    pr.y2 = dot_f(y_obs.data(), y_obs.data(), pr.n);
    for (int j = 0; j < pr.p; ++j) {
      const f64 *xj = X.data() + (size_t)j * pr.n;
      pr.col_norm2[j] = dot_f(xj, xj, pr.n);
      pr.XTy[j] = dot_f(xj, y_obs.data(), pr.n);
    }

    std::set<u32> true_supp_set(nt.supp_true.begin(), nt.supp_true.end());
    std::set<u32> true_comp_set(nt.comp_true.begin(), nt.comp_true.end());
    f64 noise_rel = std::pow(10.0, -(f64)nt.snr_db / 20.0);
    f64 spec_thresh = std::max(0.15, 2.5 * noise_rel);

    auto emit_roc = [&](const char *solver, int b_idx, const RunRes &rr, int max_m_override = -1) {
      int m_ret = (max_m_override >= 0) ? max_m_override : (int)rr.pool.size();
      std::fprintf(f_roc, "%s,%s,%s,%llu,%llu,%llu,%llu,%.2f,%s,%s,%s,%d,%.3f,%d,%.3e,%d",
                   nt.tier.c_str(), nt.ds.c_str(), nt.tag.c_str(),
                   (unsigned long long)nt.n, (unsigned long long)nt.p,
                   (unsigned long long)nt.k_true, (unsigned long long)nt.snr_db,
                   nt.eff_snr_db, nt.noise_model.c_str(), solver, b_labs[b_idx], b_vals[b_idx],
                   rr.ms, rr.optimal ? 1 : 0, rr.gap, m_ret);
      std::vector<int> ex_hit(m_ret, 0), acc_hit(m_ret, 0);
      std::vector<f64> cf1(m_ret, 0.0), srel(m_ret, 1e9);
      for (int r = 0; r < m_ret; ++r) {
        const CandSol &cs = rr.pool[r];
        std::set<u32> ps, pc;
        for (int c : cs.supp) { ps.insert((u32)c); pc.insert(comp_id[c]); }
        ex_hit[r] = (ps == true_supp_set) ? 1 : 0;
        int ctp = 0; for (u32 c : pc) if (true_comp_set.count(c)) ctp++;
        f64 f1c = (!pc.empty() && !true_comp_set.empty()) ? (2.0 * ctp / (f64)(pc.size() + true_comp_set.size())) : 0.0;
        cf1[r] = f1c;
        std::vector<f64> yc(nt.n, 0.0);
        for (size_t t = 0; t < cs.supp.size(); ++t) {
          const f64 *xt = X.data() + (size_t)cs.supp[t] * nt.n;
          for (u64 i = 0; i < nt.n; ++i) yc[i] += xt[i] * cs.vals[t];
        }
        f64 e2 = 0.0;
        for (u64 i = 0; i < nt.n; ++i) { f64 d = yc[i] - y_clean[i]; e2 += d * d; }
        srel[r] = std::sqrt(e2) / std::max(nt.y_clean_norm, 1e-12);
        acc_hit[r] = (cs.supp.size() == nt.k_true && ctp == (int)nt.k_true && pc.size() == nt.k_true &&
                      srel[r] <= spec_thresh) ? 1 : 0;
      }
      for (int mc : m_cuts) {
        int eh = 0, ah = 0; f64 bcf1 = 0.0, bsrel = 999.0;
        int lim = std::min(mc, m_ret);
        for (int r = 0; r < lim; ++r) {
          if (ex_hit[r]) eh = 1;
          if (acc_hit[r]) ah = 1;
          if (cf1[r] > bcf1) bcf1 = cf1[r];
          if (srel[r] < bsrel) bsrel = srel[r];
        }
        std::fprintf(f_roc, ",%d,%d,%.4f,%.4f", eh, ah, bcf1, bsrel);
      }
      std::fprintf(f_roc, "\n");
    };

    /* 1, 2, 2b. Ours: pool (M=20 raw), pool_comp (M=20 comp-distinct), & M1 (M=1 raw vs El0ps/L0BnB) */
    for (int mode = 0; mode < 3; ++mode) {
      const char *sname = (mode == 0) ? "bwen_l0_card_pool" :
                          (mode == 1) ? "bwen_l0_card_pool_comp" : "bwen_l0_card_M1";
      const std::vector<u32> *cmap = (mode == 1) ? &comp_id : nullptr;
      u64 req_m = (mode == 2) ? 1ULL : 20ULL;
      RunRes full = run_ours_pool(pbuf, cmap, nt.n, nt.p, nt.k_true, req_m, 1e-4, 5000000ULL, work);
      for (int bi = 0; bi < 6; ++bi) {
        if (bi == 5 || full.ms <= (f64)b_vals[bi]) {
          emit_roc(sname, bi, full);
        } else {
          RunRes sub = run_ours_pool(pbuf, cmap, nt.n, nt.p, nt.k_true, req_m, 1e-4, (u64)b_vals[bi] * 1000ULL, work);
          emit_roc(sname, bi, sub);
        }
      }
    }

    /* 3. OMP_NNLS */
    RunRes romp = run_omp_nnls(pr, (int)nt.k_true);
    for (int bi = 0; bi < 6; ++bi) emit_roc("OMP_NNLS", bi, romp);

    /* 4. abess_beam */
    RunRes rab = run_abess_beam(pr, (int)nt.k_true, 20, 1.0);
    for (int bi = 0; bi < 6; ++bi) {
      if (rab.ms <= (f64)b_vals[bi] || bi == 5) emit_roc("abess_beam", bi, rab);
      else {
        RunRes rab_b = run_abess_beam(pr, (int)nt.k_true, 20, b_vals[bi] / 1000.0);
        emit_roc("abess_beam", bi, rab_b);
      }
    }

    /* 5 & 6. El0ps_card & L0BnB (M=1) */
    for (bool ws : {true, false}) {
      const char *sn = ws ? "El0ps_card" : "L0BnB";
      RunRes full = run_bnb_comp(pr, (int)nt.k_true, ws, 1e-4, 5.0);
      for (int bi = 0; bi < 6; ++bi) {
        if (bi == 5 || full.ms <= (f64)b_vals[bi]) emit_roc(sn, bi, full);
        else {
          RunRes sub = run_bnb_comp(pr, (int)nt.k_true, ws, 1e-4, b_vals[bi] / 1000.0);
          emit_roc(sn, bi, sub);
        }
      }
    }

    /* 7. SeqNoGood_BnB (M=20) — single 5s trajectory yields all 6 budgets! */
    RunRes rseq = run_seq_nogood(pr, (int)nt.k_true, 20, 1e-4, 5.0);
    for (int bi = 0; bi < 6; ++bi) {
      int m_lim = 0;
      for (size_t r = 0; r < rseq.arrival_ms.size(); ++r) {
        if (bi == 5 || rseq.arrival_ms[r] <= (f64)b_vals[bi]) m_lim++;
      }
      RunRes view = rseq;
      if (bi < 5 && rseq.ms > (f64)b_vals[bi]) {
        view.ms = std::min(rseq.ms, (f64)b_vals[bi]);
        view.optimal = false;
      }
      emit_roc("SeqNoGood_BnB", bi, view, m_lim);
    }

    /* Tolerance sensitivity on subset: snr in {10, 20, 30, 40}, k in {3, 5} */
    if (f_tol && (nt.k_true == 3 || nt.k_true == 5) &&
        (nt.snr_db == 10 || nt.snr_db == 20 || nt.snr_db == 30 || nt.snr_db == 40)) {
      for (f64 trel : {1e-3, 1e-4, 1e-6}) {
        RunRes r_ours = run_ours_pool(pbuf, &comp_id, nt.n, nt.p, nt.k_true, 20ULL, trel, 5000000ULL, work);
        RunRes r_el = run_bnb_comp(pr, (int)nt.k_true, true, trel, 5.0);
        for (int kind = 0; kind < 2; ++kind) {
          const char *sn = (kind == 0) ? "bwen_l0_card_pool_comp" : "El0ps_card";
          const RunRes &rr = (kind == 0) ? r_ours : r_el;
          int eh1 = 0, ah20 = 0; f64 bcf1 = 0.0;
          for (size_t r = 0; r < rr.pool.size(); ++r) {
            std::set<u32> ps, pc;
            for (int c : rr.pool[r].supp) { ps.insert((u32)c); pc.insert(comp_id[c]); }
            if (r == 0 && ps == true_supp_set) eh1 = 1;
            int ctp = 0; for (u32 c : pc) if (true_comp_set.count(c)) ctp++;
            f64 f1c = (!pc.empty() && !true_comp_set.empty()) ? (2.0 * ctp / (f64)(pc.size() + true_comp_set.size())) : 0.0;
            if (f1c > bcf1) bcf1 = f1c;
            std::vector<f64> yc(nt.n, 0.0);
            for (size_t t = 0; t < rr.pool[r].supp.size(); ++t) {
              const f64 *xt = X.data() + (size_t)rr.pool[r].supp[t] * nt.n;
              for (u64 i = 0; i < nt.n; ++i) yc[i] += xt[i] * rr.pool[r].vals[t];
            }
            f64 e2 = 0.0;
            for (u64 i = 0; i < nt.n; ++i) { f64 d = yc[i] - y_clean[i]; e2 += d * d; }
            if (rr.pool[r].supp.size() == nt.k_true && ctp == (int)nt.k_true &&
                pc.size() == nt.k_true && std::sqrt(e2) / std::max(nt.y_clean_norm, 1e-12) <= spec_thresh) ah20 = 1;
          }
          std::fprintf(f_tol, "%s,%s,%s,%llu,%llu,%s,%.0e,%s,%.3f,%d,%.3e,%d,%d,%.4f\n",
                       nt.tier.c_str(), nt.ds.c_str(), nt.tag.c_str(),
                       (unsigned long long)nt.k_true, (unsigned long long)nt.snr_db,
                       nt.noise_model.c_str(), trel, sn, rr.ms, rr.optimal ? 1 : 0, rr.gap, eh1, ah20, bcf1);
        }
      }
    }

    /* Cardinality-path elbow on representative bands (k=3, 5; snr in {10, 20, 30, 40}) */
    if (f_path && (nt.k_true == 3 || nt.k_true == 5) &&
        (nt.snr_db == 10 || nt.snr_db == 20 || nt.snr_db == 30 || nt.snr_db == 40) &&
        (nt.ds == "band01_radio_mm_thz" || nt.ds == "merged_mid_ir_675_3800cm" ||
         nt.ds == "scaled_vis_fpbase_photochemcad" || nt.ds == "scaled_mid_ir_openspecy_full")) {
      u64 q_max = std::min<u64>(10ULL, nt.p);
      u64 wb = bwen_l0_card_fast_path_work_bytes(nt.n, nt.p, q_max);
      if (work.size() < wb) work.resize(wb, 0);
      std::vector<u8> cfg(L0_CARD_FAST_CFG_HDR + (size_t)nt.p * 8ULL + (size_t)bwen_align8(nt.p * 4ULL), 0);
      bwen_wr_f64(cfg.data(), 0ULL, 1e-4);
      bwen_wr_u64(cfg.data(), 8ULL, 200000ULL);
      bwen_wr_u64(cfg.data(), 16ULL, L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL |
                                     L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG | L0_CARD_FAST_FLAG_COMP_DISTINCT);
      bwen_wr_u64(cfg.data(), 24ULL, q_max);
      bwen_wr_u64(cfg.data(), 32ULL, 1ULL);
      bwen_wr_u64(cfg.data(), 40ULL, 5000000ULL);
      std::memcpy(cfg.data() + L0_CARD_FAST_CFG_HDR + (size_t)nt.p * 8ULL, comp_id.data(), (size_t)nt.p * 4ULL);
      auto t0 = std::chrono::steady_clock::now();
      (void)bwen_l0_card_fast_path_bytes(pbuf.data(), pbuf.size(), cfg.data(), cfg.size(), work.data(), wb);
      f64 p_ms = std::chrono::duration<f64, std::milli>(std::chrono::steady_clock::now() - t0).count();
      u64 base = bwen_l0_card_fast_work_bytes(nt.n, nt.p, q_max, 1ULL);
      u64 stride = L0_CARD_FAST_PATH_REC + nt.p * 8ULL;
      for (u64 q = 1; q <= q_max; ++q) {
        const u8 *rec = work.data() + base + (q - 1ULL) * stride;
        u64 ok_q = bwen_rd_u64(rec, 0ULL);
        f64 lb = bwen_rd_f64(rec, 8ULL), obj = bwen_rd_f64(rec, 16ULL);
        const f64 *beta = (const f64 *)(rec + L0_CARD_FAST_PATH_REC);
        std::set<u32> ps, pc;
        for (u64 j = 0; j < nt.p; ++j) if (beta[j] > 1e-12) { ps.insert((u32)j); pc.insert(comp_id[j]); }
        int tp = 0; for (u32 c : ps) if (true_supp_set.count(c)) tp++;
        f64 f1_ex = (!ps.empty()) ? (2.0 * tp / (f64)(ps.size() + true_supp_set.size())) : 0.0;
        int ctp = 0; for (u32 c : pc) if (true_comp_set.count(c)) ctp++;
        f64 f1_cp = (!pc.empty()) ? (2.0 * ctp / (f64)(pc.size() + true_comp_set.size())) : 0.0;
        f64 rgap = (iv_is_finite(obj) && iv_is_finite(lb)) ? std::max(0.0, obj - lb) / std::max(1.0, std::fabs(obj)) : 1.0;
        std::fprintf(f_path, "%s,%s,%s,%llu,%llu,%s,%llu,%.6f,%.6f,%.3e,%.3f,%.4f,%.4f,%d\n",
                     nt.tier.c_str(), nt.ds.c_str(), nt.tag.c_str(),
                     (unsigned long long)nt.k_true, (unsigned long long)nt.snr_db,
                     nt.noise_model.c_str(), (unsigned long long)q, obj, lb, rgap, p_ms, f1_cp, f1_ex,
                     (ok_q != 0ULL) ? 1 : 0);
      }
    }
    std::fflush(f_roc);
    if (f_tol) std::fflush(f_tol);
    if (f_path) std::fflush(f_path);
  }
  std::fclose(f_roc);
  if (f_tol) std::fclose(f_tol);
  if (f_path) std::fclose(f_path);
  return 0;
}
