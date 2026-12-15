/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE
 * (see adapters/solvespace/LICENSE for per-file license boundaries).
 *
 * slvs2_solve_cert.cpp - Clean-room C++17 shared SolveSpace / Dune 3D
 * `Expr* -> SLVS2` flat-DAG serializer & live verified SysV x86-64 Krawczyk
 * posterior certification hook (`leanqbe_slvs2_check_krawczyk_iv64`).
 *
 * Thread-safe, zero external dependencies (beyond SolveSpace's own `Expr`/
 * `System` headers and LeanQbe's `slvs2_trig_abi.h`), `LC_NUMERIC`-agnostic.
 */
#define SLVS2_LINK_VERIFIED_OBJ 1

#include "solvespace.h"
#include "slvs2_solve_cert.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <mutex>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

static constexpr uint32_t kSlvs2MaxConsts = 65536u;
static constexpr uint32_t kSlvs2MaxGuards = 2048u;
static constexpr uint64_t kSlvs2HdrBytes  = 64ULL;
static constexpr uint64_t kSlvs2OutBytes  = 48ULL;
static constexpr uint32_t kNodeInvalid    = 0xFFFFFFFFu;
static constexpr uint32_t kNodeVisiting   = 0xFFFFFFFEu;

static inline uint64_t align8(uint64_t x) {
  return (x + 7ULL) & ~7ULL;
}

static inline uint64_t f64_to_bits(double v) {
  uint64_t bits = 0ULL;
  std::memcpy(&bits, &v, sizeof(bits));
  return bits;
}

/* Global thread-safe telemetry & runtime configuration */
std::mutex           g_stats_mu;
Slvs2SolveCertStats  g_stats = {};
Slvs2SolveCertResult g_last_result = {};
std::atomic<int>     g_strict_override{-1};
std::atomic<int>     g_enabled_override{-1};

void record_cert_stats(const Slvs2SolveCertResult &r) {
  std::lock_guard<std::mutex> lock(g_stats_mu);
  g_last_result = r;
  if (r.status == SLVS2_CERT_SKIPPED_EMPTY) {
    g_stats.skipped_empty++;
    g_stats.last_status = r.status;
    return;
  }
  g_stats.total_calls++;
  g_stats.total_us += r.elapsed_us;
  g_stats.avg_us = g_stats.total_us / static_cast<double>(g_stats.total_calls);
  g_stats.last_status = r.status;
  g_stats.last_dof = r.dof;
  g_stats.last_max_abs_res = r.max_abs_res;
  g_stats.last_kappa_inf = r.kappa_inf;
  g_stats.last_cert_radius = r.cert_radius;

  switch (r.status) {
    case SLVS1_OK_KRAWCZYK:
      g_stats.total_certified++;
      g_stats.ok_krawczyk++;
      if (r.used_trig != 0u) g_stats.ok_krawczyk_trig++;
      break;
    case SLVS1_OK_RESIDUAL:
      g_stats.total_certified++;
      g_stats.ok_residual++;
      break;
    case SLVS1_ERR_RESIDUAL:
      g_stats.rejected_residual++;
      break;
    case SLVS1_ERR_RANK:
      g_stats.rejected_rank++;
      break;
    case SLVS1_ERR_KRAWCZYK:
      g_stats.rejected_krawczyk++;
      break;
    case SLVS1_ERR_DOMAIN:
      g_stats.rejected_domain++;
      break;
    case SLVS1_ERR_BAD_WIRE:
    case SLVS1_ERR_SCRATCH:
      g_stats.rejected_bad_wire++;
      break;
    case SLVS2_CERT_UNSUPPORTED_OP:
      g_stats.unsupported_op++;
      break;
    case SLVS2_CERT_LIMIT_EXCEEDED:
      g_stats.limit_exceeded++;
      break;
    default:
      g_stats.rejected_bad_wire++;
      break;
  }
}

struct EffectiveCfg {
  double   eps_res;
  double   kappa_max;
  double   max_box_rad;
  double   free_param_rad;
  uint32_t max_krawczyk_eqs;
  bool     residual_only;
  bool     disable_subst_fallback;
};

EffectiveCfg resolve_cfg(const Slvs2SolveCertConfig *cfg) {
  EffectiveCfg e;
  e.eps_res = (cfg && cfg->eps_res > 0.0 && std::isfinite(cfg->eps_res))
      ? cfg->eps_res : 1e-7;
  e.kappa_max = (cfg && cfg->kappa_max > 0.0 && cfg->kappa_max < 1.0 && std::isfinite(cfg->kappa_max))
      ? cfg->kappa_max : 0.99;
  e.max_box_rad = (cfg && cfg->max_box_rad > 0.0 && std::isfinite(cfg->max_box_rad))
      ? cfg->max_box_rad : 1e-4;
  e.free_param_rad = (cfg && cfg->free_param_rad > 0.0 && std::isfinite(cfg->free_param_rad))
      ? cfg->free_param_rad : 0.0;
  e.max_krawczyk_eqs = (cfg && cfg->max_krawczyk_eqs > 0u)
      ? cfg->max_krawczyk_eqs : 256u;
  e.residual_only = (cfg && cfg->residual_only != 0u);
  e.disable_subst_fallback = (cfg && cfg->disable_subst_fallback != 0u);
  return e;
}

/* Structural DAG hash-consing key */
struct OpKey {
  uint32_t op;
  uint32_t a;
  uint32_t b;
  bool operator==(const OpKey &o) const {
    return op == o.op && a == o.a && b == o.b;
  }
};

struct OpKeyHash {
  size_t operator()(const OpKey &k) const {
    uint64_t h = (static_cast<uint64_t>(k.op) * 0x9E3779B97F4A7C15ULL) ^
                 (static_cast<uint64_t>(k.a)  * 0xBF58476D1CE4E5B9ULL) ^
                 (static_cast<uint64_t>(k.b)  * 0x94D049BB133111EBULL);
    h ^= (h >> 30);
    h *= 0xBF58476D1CE4E5B9ULL;
    h ^= (h >> 27);
    return static_cast<size_t>(h);
  }
};

struct Slvs2DagBuilder {
  std::vector<Slvs1Node> nodes;
  std::vector<double>    consts;
  std::unordered_map<uint64_t, uint32_t>            const_node_by_bits;
  std::vector<uint32_t>                             param_node_by_idx;
  std::unordered_map<OpKey, uint32_t, OpKeyHash>    op_node_by_key;
  std::unordered_map<const SolveSpace::Expr *, uint32_t> ptr_memo;
  bool used_trig = false;

  explicit Slvs2DagBuilder(uint32_t n_vars)
      : param_node_by_idx(n_vars, kNodeInvalid) {
    nodes.reserve(128);
    consts.reserve(32);
  }

  uint64_t add_const(double v, uint32_t &out_idx) {
    if (!std::isfinite(v)) return SLVS1_ERR_BAD_WIRE;
    const uint64_t bits = f64_to_bits(v);
    auto it = const_node_by_bits.find(bits);
    if (it != const_node_by_bits.end()) {
      out_idx = it->second;
      return 0ULL;
    }
    if (consts.size() >= kSlvs2MaxConsts || nodes.size() >= SLVS1_MAX_NODES) {
      return SLVS2_CERT_LIMIT_EXCEEDED;
    }
    const uint32_t ci = static_cast<uint32_t>(consts.size());
    consts.push_back(v);
    const uint32_t ni = static_cast<uint32_t>(nodes.size());
    nodes.push_back(Slvs1Node{ static_cast<uint32_t>(SLVS1_OP_CONST), ci, 0u, 0u });
    const_node_by_bits.emplace(bits, ni);
    out_idx = ni;
    return 0ULL;
  }

  uint64_t add_param(uint32_t v_idx, uint32_t &out_idx) {
    if (v_idx >= param_node_by_idx.size()) return SLVS1_ERR_BAD_WIRE;
    if (param_node_by_idx[v_idx] != kNodeInvalid) {
      out_idx = param_node_by_idx[v_idx];
      return 0ULL;
    }
    if (nodes.size() >= SLVS1_MAX_NODES) return SLVS2_CERT_LIMIT_EXCEEDED;
    const uint32_t ni = static_cast<uint32_t>(nodes.size());
    nodes.push_back(Slvs1Node{ static_cast<uint32_t>(SLVS1_OP_PARAM), v_idx, 0u, 0u });
    param_node_by_idx[v_idx] = ni;
    out_idx = ni;
    return 0ULL;
  }

  bool is_const_eq(uint32_t idx, double v) const {
    return idx < nodes.size() &&
           nodes[idx].op == static_cast<uint32_t>(SLVS1_OP_CONST) &&
           consts[nodes[idx].a] == v;
  }

  bool is_domain_safe_leaf(uint32_t idx) const {
    return idx < nodes.size() &&
           (nodes[idx].op == static_cast<uint32_t>(SLVS1_OP_CONST) ||
            nodes[idx].op == static_cast<uint32_t>(SLVS1_OP_PARAM));
  }

  uint64_t add_op(uint32_t op, uint32_t a, uint32_t b, uint32_t &out_idx) {
    /* Exact zero-rounding ring identities over {0, 1, -1}; 0*x folding is
     * restricted strictly to CONST/PARAM leaves so domain-checked subtrees
     * (DIV/SQRT/ASIN/ACOS) are NEVER disconnected from eq_roots. */
    if (op == static_cast<uint32_t>(SLVS1_OP_ADD)) {
      if (is_const_eq(a, 0.0)) { out_idx = b; return 0ULL; }
      if (is_const_eq(b, 0.0)) { out_idx = a; return 0ULL; }
    } else if (op == static_cast<uint32_t>(SLVS1_OP_SUB)) {
      if (is_const_eq(b, 0.0)) { out_idx = a; return 0ULL; }
      if (is_const_eq(a, 0.0)) {
        return add_op(static_cast<uint32_t>(SLVS1_OP_NEG), b, 0u, out_idx);
      }
      if (a == b && is_domain_safe_leaf(a)) {
        return add_const(0.0, out_idx);
      }
    } else if (op == static_cast<uint32_t>(SLVS1_OP_MUL)) {
      if (is_const_eq(a, 0.0) && is_domain_safe_leaf(b)) { out_idx = a; return 0ULL; }
      if (is_const_eq(b, 0.0) && is_domain_safe_leaf(a)) { out_idx = b; return 0ULL; }
      if (is_const_eq(a, 1.0)) { out_idx = b; return 0ULL; }
      if (is_const_eq(b, 1.0)) { out_idx = a; return 0ULL; }
      if (is_const_eq(a, -1.0)) {
        return add_op(static_cast<uint32_t>(SLVS1_OP_NEG), b, 0u, out_idx);
      }
      if (is_const_eq(b, -1.0)) {
        return add_op(static_cast<uint32_t>(SLVS1_OP_NEG), a, 0u, out_idx);
      }
    } else if (op == static_cast<uint32_t>(SLVS1_OP_DIV)) {
      if (is_const_eq(b, 1.0)) { out_idx = a; return 0ULL; }
      if (is_const_eq(b, -1.0)) {
        return add_op(static_cast<uint32_t>(SLVS1_OP_NEG), a, 0u, out_idx);
      }
    } else if (op == static_cast<uint32_t>(SLVS1_OP_NEG)) {
      if (is_const_eq(a, 0.0)) { out_idx = a; return 0ULL; }
      if (a < nodes.size() && nodes[a].op == static_cast<uint32_t>(SLVS1_OP_NEG)) {
        out_idx = nodes[a].a;
        return 0ULL;
      }
    } else if (op == static_cast<uint32_t>(SLVS1_OP_SQUARE)) {
      if (is_const_eq(a, 0.0) || is_const_eq(a, 1.0)) { out_idx = a; return 0ULL; }
      if (is_const_eq(a, -1.0)) { return add_const(1.0, out_idx); }
    }

    if (op == static_cast<uint32_t>(SLVS1_OP_ADD) ||
        op == static_cast<uint32_t>(SLVS1_OP_MUL)) {
      if (a > b) std::swap(a, b);
    }
    if (op >= static_cast<uint32_t>(SLVS2_OP_SIN) &&
        op <= static_cast<uint32_t>(SLVS2_OP_ACOS)) {
      used_trig = true;
    }
    const OpKey key{ op, a, b };
    auto it = op_node_by_key.find(key);
    if (it != op_node_by_key.end()) {
      out_idx = it->second;
      return 0ULL;
    }
    if (nodes.size() >= SLVS1_MAX_NODES) return SLVS2_CERT_LIMIT_EXCEEDED;
    const uint32_t ni = static_cast<uint32_t>(nodes.size());
    nodes.push_back(Slvs1Node{ op, a, b, 0u });
    op_node_by_key.emplace(key, ni);
    out_idx = ni;
    return 0ULL;
  }

  /* Iterative post-order Expr* -> SLVS2 DAG serialization (zero recursion). */
  uint64_t lower_expr(
      const SolveSpace::Expr *root,
      const std::unordered_map<uint32_t, uint32_t> &var_idx_map,
      const std::unordered_set<uint32_t> *forbidden_param_handles,
      SolveSpace::ParamList &solver_params,
      SolveSpace::ParamList &all_params,
      uint32_t &out_idx) {
    if (root == nullptr) return SLVS1_ERR_BAD_WIRE;

    struct Frame {
      const SolveSpace::Expr *e;
      bool expanded;
    };
    std::vector<Frame> stk;
    stk.reserve(64);
    stk.push_back(Frame{ root, false });

    while (!stk.empty()) {
      Frame fr = stk.back();
      stk.pop_back();
      const SolveSpace::Expr *e = fr.e;
      if (e == nullptr) return SLVS1_ERR_BAD_WIRE;

      auto mit = ptr_memo.find(e);
      if (mit != ptr_memo.end()) {
        if (mit->second == kNodeVisiting) {
          if (!fr.expanded) return SLVS1_ERR_BAD_WIRE; /* cycle in Expr graph */
        } else {
          continue; /* already lowered */
        }
      }

      const uint32_t raw_op = static_cast<uint32_t>(e->op);
      /* SolveSpace Expr::Op numeric values (identical in upstream & Dune 3D):
       *   0=PARAM, 1=PARAM_PTR, 20=CONSTANT,
       *   100=PLUS, 101=MINUS, 102=TIMES, 103=DIV,
       *   104=NEGATE, 105=SQRT, 106=SQUARE,
       *   107=SIN, 108=COS, 109=ASIN, 110=ACOS.
       * Any other value (e.g. VARIABLE=21, EXP, LN, unknown) => UNSUPPORTED_OP! */
      if (raw_op == 0u) { /* Expr::Op::PARAM */
        if (forbidden_param_handles != nullptr &&
            forbidden_param_handles->count(e->parh.v) != 0u) {
          return SLVS1_ERR_BAD_WIRE;
        }
        uint32_t ni = kNodeInvalid;
        uint64_t err = 0ULL;
        auto vit = var_idx_map.find(e->parh.v);
        if (vit != var_idx_map.end()) {
          err = add_param(vit->second, ni);
        } else {
          SolveSpace::Param *fp = solver_params.FindByIdNoOops(e->parh);
          if (fp == nullptr) fp = all_params.FindByIdNoOops(e->parh);
          if (fp == nullptr) return SLVS1_ERR_BAD_WIRE;
          err = add_const(fp->val, ni);
        }
        if (err != 0ULL) return err;
        ptr_memo[e] = ni;
        continue;
      }
      if (raw_op == 1u) { /* Expr::Op::PARAM_PTR */
        if (e->parp == nullptr) return SLVS1_ERR_BAD_WIRE;
        if (forbidden_param_handles != nullptr &&
            forbidden_param_handles->count(e->parp->h.v) != 0u) {
          return SLVS1_ERR_BAD_WIRE;
        }
        uint32_t ni = kNodeInvalid;
        uint64_t err = 0ULL;
        auto vit = var_idx_map.find(e->parp->h.v);
        if (vit != var_idx_map.end()) {
          err = add_param(vit->second, ni);
        } else {
          err = add_const(e->parp->val, ni);
        }
        if (err != 0ULL) return err;
        ptr_memo[e] = ni;
        continue;
      }
      if (raw_op == 20u) { /* Expr::Op::CONSTANT */
        uint32_t ni = kNodeInvalid;
        uint64_t err = add_const(e->v, ni);
        if (err != 0ULL) return err;
        ptr_memo[e] = ni;
        continue;
      }

      uint32_t slvs_op = 0u;
      int arity = 0;
      switch (raw_op) {
        case 100u: slvs_op = static_cast<uint32_t>(SLVS1_OP_ADD);    arity = 2; break;
        case 101u: slvs_op = static_cast<uint32_t>(SLVS1_OP_SUB);    arity = 2; break;
        case 102u: slvs_op = static_cast<uint32_t>(SLVS1_OP_MUL);    arity = 2; break;
        case 103u: slvs_op = static_cast<uint32_t>(SLVS1_OP_DIV);    arity = 2; break;
        case 104u: slvs_op = static_cast<uint32_t>(SLVS1_OP_NEG);    arity = 1; break;
        case 105u: slvs_op = static_cast<uint32_t>(SLVS1_OP_SQRT);   arity = 1; break;
        case 106u: slvs_op = static_cast<uint32_t>(SLVS1_OP_SQUARE); arity = 1; break;
        case 107u: slvs_op = static_cast<uint32_t>(SLVS2_OP_SIN);    arity = 1; break;
        case 108u: slvs_op = static_cast<uint32_t>(SLVS2_OP_COS);    arity = 1; break;
        case 109u: slvs_op = static_cast<uint32_t>(SLVS2_OP_ASIN);   arity = 1; break;
        case 110u: slvs_op = static_cast<uint32_t>(SLVS2_OP_ACOS);   arity = 1; break;
        default:
          return SLVS2_CERT_UNSUPPORTED_OP;
      }

      if (!fr.expanded) {
        if (e->a == nullptr || (arity == 2 && e->b == nullptr)) {
          return SLVS1_ERR_BAD_WIRE;
        }
        ptr_memo[e] = kNodeVisiting;
        stk.push_back(Frame{ e, true });
        if (arity == 2) {
          stk.push_back(Frame{ e->b, false });
        }
        stk.push_back(Frame{ e->a, false });
      } else {
        auto ita = ptr_memo.find(e->a);
        if (ita == ptr_memo.end() || ita->second >= nodes.size()) {
          return SLVS1_ERR_BAD_WIRE;
        }
        uint32_t b_idx = 0u;
        if (arity == 2) {
          auto itb = ptr_memo.find(e->b);
          if (itb == ptr_memo.end() || itb->second >= nodes.size()) {
            return SLVS1_ERR_BAD_WIRE;
          }
          b_idx = itb->second;
        }
        uint32_t ni = kNodeInvalid;
        uint64_t err = add_op(slvs_op, ita->second, b_idx, ni);
        if (err != 0ULL) return err;
        ptr_memo[e] = ni;
      }
    }

    auto fit = ptr_memo.find(root);
    if (fit == ptr_memo.end() || fit->second >= nodes.size()) {
      return SLVS1_ERR_BAD_WIRE;
    }
    out_idx = fit->second;
    return 0ULL;
  }
};

/* Numeric forward evaluation + reverse-mode AD on the flat SLVS2 DAG.
 * Returns true if all evaluations and derivatives are finite & in-domain. */
bool eval_dag_and_jacobian(
    const Slvs2DagBuilder &dag,
    const std::vector<uint32_t> &eq_roots,
    const std::vector<double> &x_star,
    std::vector<double> &f_val,
    std::vector<double> &J_out) {
  const size_t n_nodes = dag.nodes.size();
  const size_t m = eq_roots.size();
  const size_t n = x_star.size();

  std::vector<double> val(n_nodes, 0.0);
  bool domain_ok = true;
  for (size_t i = 0; i < n_nodes; i++) {
    const Slvs1Node &nd = dag.nodes[i];
    double v = 0.0;
    switch (nd.op) {
      case SLVS1_OP_CONST:  v = dag.consts[nd.a]; break;
      case SLVS1_OP_PARAM:  v = x_star[nd.a]; break;
      case SLVS1_OP_ADD:    v = val[nd.a] + val[nd.b]; break;
      case SLVS1_OP_SUB:    v = val[nd.a] - val[nd.b]; break;
      case SLVS1_OP_MUL:    v = val[nd.a] * val[nd.b]; break;
      case SLVS1_OP_DIV:
        if (val[nd.b] == 0.0) { domain_ok = false; v = 0.0; }
        else v = val[nd.a] / val[nd.b];
        break;
      case SLVS1_OP_NEG:    v = -val[nd.a]; break;
      case SLVS1_OP_SQRT:
        if (val[nd.a] <= 0.0) { domain_ok = false; v = 0.0; }
        else v = std::sqrt(val[nd.a]);
        break;
      case SLVS1_OP_SQUARE: v = val[nd.a] * val[nd.a]; break;
      case SLVS2_OP_SIN:    v = std::sin(val[nd.a]); break;
      case SLVS2_OP_COS:    v = std::cos(val[nd.a]); break;
      case SLVS2_OP_ASIN:
        if (std::fabs(val[nd.a]) >= 1.0) { domain_ok = false; v = 0.0; }
        else v = std::asin(val[nd.a]);
        break;
      case SLVS2_OP_ACOS:
        if (std::fabs(val[nd.a]) >= 1.0) { domain_ok = false; v = 0.0; }
        else v = std::acos(val[nd.a]);
        break;
      default:
        return false;
    }
    if (!std::isfinite(v)) domain_ok = false;
    val[i] = v;
  }

  f_val.assign(m, 0.0);
  for (size_t r = 0; r < m; r++) {
    f_val[r] = val[eq_roots[r]];
  }
  if (!domain_ok) return false;

  J_out.assign(m * n, 0.0);
  std::vector<double> adj(n_nodes, 0.0);
  for (size_t r = 0; r < m; r++) {
    const uint32_t root = eq_roots[r];
    std::fill(adj.begin(), adj.begin() + static_cast<ptrdiff_t>(root) + 1, 0.0);
    adj[root] = 1.0;
    for (int64_t i = static_cast<int64_t>(root); i >= 0; i--) {
      const double g = adj[static_cast<size_t>(i)];
      if (g == 0.0) continue;
      const Slvs1Node &nd = dag.nodes[static_cast<size_t>(i)];
      switch (nd.op) {
        case SLVS1_OP_CONST:
          break;
        case SLVS1_OP_PARAM:
          J_out[r * n + nd.a] += g;
          break;
        case SLVS1_OP_ADD:
          adj[nd.a] += g;
          adj[nd.b] += g;
          break;
        case SLVS1_OP_SUB:
          adj[nd.a] += g;
          adj[nd.b] -= g;
          break;
        case SLVS1_OP_MUL:
          adj[nd.a] += g * val[nd.b];
          adj[nd.b] += g * val[nd.a];
          break;
        case SLVS1_OP_DIV: {
          const double vb = val[nd.b];
          if (vb == 0.0) return false;
          adj[nd.a] += g / vb;
          adj[nd.b] -= g * val[nd.a] / (vb * vb);
          break;
        }
        case SLVS1_OP_NEG:
          adj[nd.a] -= g;
          break;
        case SLVS1_OP_SQRT: {
          const double vi = val[static_cast<size_t>(i)];
          if (vi <= 0.0 || val[nd.a] <= 0.0) return false;
          adj[nd.a] += g / (2.0 * vi);
          break;
        }
        case SLVS1_OP_SQUARE:
          adj[nd.a] += g * (2.0 * val[nd.a]);
          break;
        case SLVS2_OP_SIN:
          adj[nd.a] += g * std::cos(val[nd.a]);
          break;
        case SLVS2_OP_COS:
          adj[nd.a] -= g * std::sin(val[nd.a]);
          break;
        case SLVS2_OP_ASIN: {
          const double u = val[nd.a];
          const double one_m_u2 = 1.0 - u * u;
          if (one_m_u2 <= 0.0) return false;
          adj[nd.a] += g / std::sqrt(one_m_u2);
          break;
        }
        case SLVS2_OP_ACOS: {
          const double u = val[nd.a];
          const double one_m_u2 = 1.0 - u * u;
          if (one_m_u2 <= 0.0) return false;
          adj[nd.a] -= g / std::sqrt(one_m_u2);
          break;
        }
        default:
          return false;
      }
    }
    for (size_t c = 0; c < n; c++) {
      if (!std::isfinite(J_out[r * n + c])) return false;
    }
  }
  return true;
}

/* Row-equilibrated complete-pivoted column selection on J (m x n) restricted
 * to candidate columns `cand_cols` (where x_rad[col] == 0).
 * Always outputs `m` distinct column indices in `free_idx`; returns true iff
 * full row rank m was achieved numerically. */
bool select_active_columns(
    size_t m, size_t n,
    const std::vector<double> &J,
    const std::vector<uint32_t> &cand_cols,
    std::vector<uint32_t> &free_idx) {
  const size_t nc = cand_cols.size();
  free_idx.clear();
  if (m == 0 || nc < m) return false;

  std::vector<double> W(m * nc, 0.0);
  for (size_t r = 0; r < m; r++) {
    double rmax = 0.0;
    for (size_t c = 0; c < nc; c++) {
      const double v = J[r * n + cand_cols[c]];
      W[r * nc + c] = v;
      const double av = std::fabs(v);
      if (av > rmax) rmax = av;
    }
    if (rmax > 0.0) {
      const double inv = 1.0 / rmax;
      for (size_t c = 0; c < nc; c++) W[r * nc + c] *= inv;
    }
  }

  std::vector<uint32_t> col_perm(cand_cols);
  bool full_rank = true;

  for (size_t k = 0; k < m; k++) {
    size_t piv_r = k;
    size_t piv_c = k;
    double best = 0.0;
    for (size_t r = k; r < m; r++) {
      for (size_t c = k; c < nc; c++) {
        const double av = std::fabs(W[r * nc + c]);
        if (av > best) {
          best = av;
          piv_r = r;
          piv_c = c;
        }
      }
    }
    if (best < 1e-13 || !std::isfinite(best)) {
      full_rank = false;
      break;
    }
    if (piv_r != k) {
      for (size_t c = k; c < nc; c++) {
        std::swap(W[k * nc + c], W[piv_r * nc + c]);
      }
    }
    if (piv_c != k) {
      std::swap(col_perm[k], col_perm[piv_c]);
      for (size_t r = 0; r < m; r++) {
        std::swap(W[r * nc + k], W[r * nc + piv_c]);
      }
    }
    const double inv_p = 1.0 / W[k * nc + k];
    for (size_t r = k + 1; r < m; r++) {
      const double f = W[r * nc + k] * inv_p;
      if (f == 0.0) continue;
      W[r * nc + k] = 0.0;
      for (size_t c = k + 1; c < nc; c++) {
        W[r * nc + c] -= f * W[k * nc + c];
      }
    }
  }

  free_idx.assign(col_perm.begin(), col_perm.begin() + static_cast<ptrdiff_t>(m));
  return full_rank;
}

/* Row-equilibrated Gauss-Jordan inversion + 1 Newton-Schulz refinement step.
 * Computes R ≈ Jy^{-1} (m x m, row-major). Returns false if singular/non-finite. */
bool invert_active_jacobian(
    size_t m,
    const std::vector<double> &Jy,
    std::vector<double> &R) {
  R.assign(m * m, 0.0);
  if (m == 0) return false;

  std::vector<double> row_scale(m, 1.0);
  std::vector<double> aug(m * 2 * m, 0.0);
  for (size_t r = 0; r < m; r++) {
    double rmax = 0.0;
    for (size_t c = 0; c < m; c++) {
      const double av = std::fabs(Jy[r * m + c]);
      if (av > rmax) rmax = av;
    }
    if (rmax < 1e-15 || !std::isfinite(rmax)) return false;
    row_scale[r] = rmax;
    const double inv_s = 1.0 / rmax;
    for (size_t c = 0; c < m; c++) {
      aug[r * (2 * m) + c] = Jy[r * m + c] * inv_s;
    }
    aug[r * (2 * m) + m + r] = 1.0;
  }

  for (size_t col = 0; col < m; col++) {
    size_t piv = col;
    double best = std::fabs(aug[col * (2 * m) + col]);
    for (size_t r = col + 1; r < m; r++) {
      const double av = std::fabs(aug[r * (2 * m) + col]);
      if (av > best) {
        best = av;
        piv = r;
      }
    }
    if (best < 1e-14 || !std::isfinite(best)) return false;
    if (piv != col) {
      for (size_t j = 0; j < 2 * m; j++) {
        std::swap(aug[col * (2 * m) + j], aug[piv * (2 * m) + j]);
      }
    }
    const double inv_p = 1.0 / aug[col * (2 * m) + col];
    for (size_t j = 0; j < 2 * m; j++) {
      aug[col * (2 * m) + j] *= inv_p;
    }
    for (size_t r = 0; r < m; r++) {
      if (r == col) continue;
      const double f = aug[r * (2 * m) + col];
      if (f == 0.0) continue;
      for (size_t j = 0; j < 2 * m; j++) {
        aug[r * (2 * m) + j] -= f * aug[col * (2 * m) + j];
      }
    }
  }

  for (size_t r = 0; r < m; r++) {
    for (size_t c = 0; c < m; c++) {
      const double val = aug[r * (2 * m) + m + c] / row_scale[c];
      if (!std::isfinite(val)) return false;
      R[r * m + c] = val;
    }
  }

  /* One Newton-Schulz refinement step R2 = (I + E) * R where E = I - R * Jy */
  std::vector<double> E(m * m, 0.0);
  double err1 = 0.0;
  for (size_t i = 0; i < m; i++) {
    double row_sum = 0.0;
    for (size_t j = 0; j < m; j++) {
      double s = 0.0;
      for (size_t k = 0; k < m; k++) s += R[i * m + k] * Jy[k * m + j];
      const double eij = (i == j ? 1.0 : 0.0) - s;
      E[i * m + j] = eij;
      row_sum += std::fabs(eij);
    }
    if (row_sum > err1) err1 = row_sum;
  }

  if (std::isfinite(err1) && err1 > 1e-15 && err1 < 0.5) {
    std::vector<double> R2(m * m, 0.0);
    bool all_fin = true;
    for (size_t i = 0; i < m && all_fin; i++) {
      for (size_t j = 0; j < m; j++) {
        double corr = 0.0;
        for (size_t k = 0; k < m; k++) corr += E[i * m + k] * R[k * m + j];
        const double v = R[i * m + j] + corr;
        if (!std::isfinite(v)) { all_fin = false; break; }
        R2[i * m + j] = v;
      }
    }
    if (all_fin) {
      double err2 = 0.0;
      for (size_t i = 0; i < m; i++) {
        double row_sum = 0.0;
        for (size_t j = 0; j < m; j++) {
          double s = 0.0;
          for (size_t k = 0; k < m; k++) s += R2[i * m + k] * Jy[k * m + j];
          row_sum += std::fabs((i == j ? 1.0 : 0.0) - s);
        }
        if (row_sum > err2) err2 = row_sum;
      }
      if (std::isfinite(err2) && err2 < err1) {
        R.swap(R2);
      }
    }
  }
  return true;
}

/* Pack wire buffer and execute LIVE VERIFIED SysV x86-64 leanqbe_slvs2_check_krawczyk_iv64 */
Slvs2SolveCertResult execute_verified_slvs2_tape(
    const Slvs2DagBuilder &dag,
    const std::vector<uint32_t> &eq_roots,
    const std::vector<uint32_t> &free_idx,
    const std::vector<double> &x_star,
    std::vector<double> &box_rad,
    const std::vector<double> &R_mat,
    const std::vector<double> *x_rad,
    const std::vector<uint32_t> *guard_roots,
    const EffectiveCfg &ecfg,
    uint32_t flags,
    bool allow_radius_adapt,
    std::chrono::steady_clock::time_point t0) {
  Slvs2SolveCertResult res = {};
  const uint32_t n_vars   = static_cast<uint32_t>(x_star.size());
  const uint32_t m_eqs    = static_cast<uint32_t>(eq_roots.size());
  const uint32_t n_nodes  = static_cast<uint32_t>(dag.nodes.size());
  const uint32_t n_consts = static_cast<uint32_t>(dag.consts.size());
  const uint32_t n_guards = (guard_roots != nullptr)
      ? static_cast<uint32_t>(guard_roots->size()) : 0u;

  res.n_vars = n_vars;
  res.m_eqs = m_eqs;
  res.n_nodes = n_nodes;
  res.n_consts = n_consts;
  res.used_trig = dag.used_trig ? 1u : 0u;
  res.is_box_gdt = ((flags & SLVS1_FLAG_CHECK_BOX_GDT) != 0u) ? 1u : 0u;

  const uint64_t expected = leanqbe_slvs2_expected_bytes(
      flags, n_vars, m_eqs, n_nodes, n_consts, n_guards);
  if (expected == 0ULL) {
    res.status = SLVS1_ERR_BAD_WIRE;
    res.elapsed_us = std::chrono::duration<double, std::micro>(
        std::chrono::steady_clock::now() - t0).count();
    return res;
  }

  const uint64_t scr_bytes = leanqbe_slvs2_scratch_bytes(flags, n_vars, m_eqs, n_nodes);
  /* Reusable thread-local buffers avoid per-solve heap churn while staying 100% thread-safe */
  thread_local std::vector<uint8_t>  tls_in_buf;
  thread_local std::vector<uint64_t> tls_scr_words;
  const size_t scr_nwords = static_cast<size_t>((scr_bytes + 7ULL) / 8ULL);
  if (tls_in_buf.size() < static_cast<size_t>(expected)) {
    tls_in_buf.resize(static_cast<size_t>(expected));
  }
  std::memset(tls_in_buf.data(), 0, static_cast<size_t>(expected));
  if (tls_scr_words.size() < scr_nwords) {
    tls_scr_words.resize(scr_nwords);
  }
  uint8_t *in_buf = tls_in_buf.data();
  uint8_t *scr_ptr = reinterpret_cast<uint8_t *>(tls_scr_words.data());

  Slvs1Header hdr = {};
  hdr.magic       = static_cast<uint32_t>(SLVS2_MAGIC);
  hdr.version     = SLVS2_VERSION;
  hdr.flags       = flags;
  hdr.n_vars      = n_vars;
  hdr.m_eqs       = m_eqs;
  hdr.n_nodes     = n_nodes;
  hdr.n_consts    = n_consts;
  hdr.pad0        = n_guards;
  hdr.eps_res     = ecfg.eps_res;
  hdr.kappa_max   = ecfg.kappa_max;
  hdr.total_bytes = expected;
  hdr.reserved    = 0ULL;
  std::memcpy(in_buf, &hdr, sizeof(hdr));

  uint64_t off = kSlvs2HdrBytes;
  std::memcpy(in_buf + off, dag.nodes.data(), static_cast<size_t>(16ULL * n_nodes));
  off += 16ULL * n_nodes;
  if (n_consts > 0u) {
    std::memcpy(in_buf + off, dag.consts.data(), static_cast<size_t>(8ULL * n_consts));
  }
  off += 8ULL * n_consts;
  std::memcpy(in_buf + off, eq_roots.data(), static_cast<size_t>(4ULL * m_eqs));
  off += align8(4ULL * m_eqs);
  std::memcpy(in_buf + off, free_idx.data(), static_cast<size_t>(4ULL * m_eqs));
  off += align8(4ULL * m_eqs);
  std::memcpy(in_buf + off, x_star.data(), static_cast<size_t>(8ULL * n_vars));
  off += 8ULL * n_vars;
  const uint64_t off_brad = off;
  std::memcpy(in_buf + off, box_rad.data(), static_cast<size_t>(8ULL * m_eqs));
  off += 8ULL * m_eqs;
  if ((flags & SLVS1_FLAG_RESIDUAL_ONLY) == 0u) {
    std::memcpy(in_buf + off, R_mat.data(), static_cast<size_t>(8ULL * m_eqs * m_eqs));
    off += 8ULL * m_eqs * m_eqs;
  }
  if ((flags & SLVS1_FLAG_CHECK_BOX_GDT) != 0u) {
    if (x_rad != nullptr && x_rad->size() == n_vars) {
      std::memcpy(in_buf + off, x_rad->data(), static_cast<size_t>(8ULL * n_vars));
    }
    off += 8ULL * n_vars;
    if (n_guards > 0u && guard_roots != nullptr) {
      std::memcpy(in_buf + off, guard_roots->data(), static_cast<size_t>(4ULL * n_guards));
      off += align8(4ULL * n_guards);
    }
  }
  if (off != expected) {
    res.status = SLVS1_ERR_BAD_WIRE;
    res.elapsed_us = std::chrono::duration<double, std::micro>(
        std::chrono::steady_clock::now() - t0).count();
    return res;
  }

  Slvs1CertOut cert_out = {};
  uint64_t rc = leanqbe_slvs2_check_krawczyk_iv64(
      in_buf, expected,
      scr_ptr, scr_bytes,
      reinterpret_cast<uint8_t *>(&cert_out), kSlvs2OutBytes);

  /* Optional bounded Krawczyk radius adjustment when residual passed & matrix
   * is well-conditioned, strictly bounded by max_box_rad (every attempt is
   * independently re-verified by the x86-64 machine code!).
   * Skip retries when cert_out.cert_radius <= 0.0 (guard failed before row checks). */
  if (rc == SLVS1_ERR_KRAWCZYK && allow_radius_adapt &&
      (flags & SLVS1_FLAG_RESIDUAL_ONLY) == 0u &&
      cert_out.cert_radius > 0.0) {
    const double rad_cap = (res.is_box_gdt != 0u)
        ? std::max(ecfg.max_box_rad, 1.0)
        : ecfg.max_box_rad;
    if (cert_out.kappa_inf < 0.25 * ecfg.kappa_max) {
      for (int attempt = 0; attempt < 3 && rc == SLVS1_ERR_KRAWCZYK; attempt++) {
        bool changed = false;
        for (uint32_t i = 0; i < m_eqs; i++) {
          const double next_r = std::min(rad_cap, box_rad[i] * 4.0);
          if (next_r > box_rad[i]) {
            box_rad[i] = next_r;
            changed = true;
          }
        }
        if (!changed) break;
        std::memcpy(in_buf + off_brad, box_rad.data(), static_cast<size_t>(8ULL * m_eqs));
        rc = leanqbe_slvs2_check_krawczyk_iv64(
            in_buf, expected,
            scr_ptr, scr_bytes,
            reinterpret_cast<uint8_t *>(&cert_out), kSlvs2OutBytes);
      }
    } else if (cert_out.kappa_inf > ecfg.kappa_max) {
      for (int attempt = 0; attempt < 2 && rc == SLVS1_ERR_KRAWCZYK; attempt++) {
        bool changed = false;
        for (uint32_t i = 0; i < m_eqs; i++) {
          const double next_r = std::max(1e-12, box_rad[i] * 0.1);
          if (next_r < box_rad[i]) {
            box_rad[i] = next_r;
            changed = true;
          }
        }
        if (!changed) break;
        std::memcpy(in_buf + off_brad, box_rad.data(), static_cast<size_t>(8ULL * m_eqs));
        rc = leanqbe_slvs2_check_krawczyk_iv64(
            in_buf, expected,
            scr_ptr, scr_bytes,
            reinterpret_cast<uint8_t *>(&cert_out), kSlvs2OutBytes);
      }
    }
  }

  /* Release oversized thread-local buffers to keep idle RSS small */
  if (tls_in_buf.capacity() > (2u << 20)) {
    std::vector<uint8_t>().swap(tls_in_buf);
  }
  if (tls_scr_words.capacity() > (256u << 10)) {
    std::vector<uint64_t>().swap(tls_scr_words);
  }

  res.status      = rc;
  res.dof         = cert_out.dof;
  res.max_abs_res = cert_out.max_abs_res;
  res.kappa_inf   = cert_out.kappa_inf;
  res.cert_radius = cert_out.cert_radius;
  res.elapsed_us  = std::chrono::duration<double, std::micro>(
      std::chrono::steady_clock::now() - t0).count();
  return res;
}

} /* anonymous namespace */

extern "C" {

void slvs2_solve_cert_get_stats(Slvs2SolveCertStats *out) {
  if (out == nullptr) return;
  std::lock_guard<std::mutex> lock(g_stats_mu);
  *out = g_stats;
}

void slvs2_solve_cert_reset_stats(void) {
  std::lock_guard<std::mutex> lock(g_stats_mu);
  g_stats = {};
  g_last_result = {};
}

void slvs2_solve_cert_get_last_result(Slvs2SolveCertResult *out) {
  if (out == nullptr) return;
  std::lock_guard<std::mutex> lock(g_stats_mu);
  *out = g_last_result;
}

int slvs2_solve_cert_is_strict_mode(void) {
  const int ov = g_strict_override.load(std::memory_order_relaxed);
  if (ov >= 0) return ov != 0 ? 1 : 0;
  const char *env = std::getenv("LEANQBE_SLVS2_STRICT");
  return (env != nullptr && env[0] != '\0' && env[0] != '0') ? 1 : 0;
}

void slvs2_solve_cert_set_strict_mode(int mode) {
  g_strict_override.store(mode < 0 ? -1 : (mode != 0 ? 1 : 0), std::memory_order_relaxed);
}

int slvs2_solve_cert_is_enabled(void) {
  const int ov = g_enabled_override.load(std::memory_order_relaxed);
  if (ov >= 0) return ov != 0 ? 1 : 0;
  const char *env = std::getenv("LEANQBE_SLVS2_CERT");
  return (env == nullptr || env[0] != '0') ? 1 : 0;
}

void slvs2_solve_cert_set_enabled(int enabled) {
  g_enabled_override.store(enabled < 0 ? -1 : (enabled != 0 ? 1 : 0), std::memory_order_relaxed);
}

int slvs2_solve_cert_is_rejection(uint64_t status) {
  return (status == SLVS1_ERR_RESIDUAL ||
          status == SLVS1_ERR_RANK ||
          status == SLVS1_ERR_KRAWCZYK ||
          status == SLVS1_ERR_DOMAIN ||
          status == SLVS1_ERR_BAD_WIRE ||
          status == SLVS1_ERR_SCRATCH) ? 1 : 0;
}

const char *slvs2_solve_cert_status_name(uint64_t status) {
  switch (status) {
    case SLVS1_OK_KRAWCZYK:         return "SLVS1_OK_KRAWCZYK";
    case SLVS1_OK_RESIDUAL:         return "SLVS1_OK_RESIDUAL";
    case SLVS1_ERR_BAD_WIRE:        return "SLVS1_ERR_BAD_WIRE";
    case SLVS1_ERR_RESIDUAL:        return "SLVS1_ERR_RESIDUAL";
    case SLVS1_ERR_RANK:            return "SLVS1_ERR_RANK";
    case SLVS1_ERR_KRAWCZYK:        return "SLVS1_ERR_KRAWCZYK";
    case SLVS1_ERR_DOMAIN:          return "SLVS1_ERR_DOMAIN";
    case SLVS1_ERR_SCRATCH:         return "SLVS1_ERR_SCRATCH";
    case SLVS2_CERT_UNSUPPORTED_OP: return "SLVS2_CERT_UNSUPPORTED_OP";
    case SLVS2_CERT_SKIPPED_EMPTY:  return "SLVS2_CERT_SKIPPED_EMPTY";
    case SLVS2_CERT_LIMIT_EXCEEDED: return "SLVS2_CERT_LIMIT_EXCEEDED";
    default:                        return "SLVS2_CERT_UNKNOWN";
  }
}

} /* extern "C" */

namespace SolveSpace {

namespace {

Slvs2SolveCertResult slvs2_certify_expr_system_impl(
    const std::vector<const Expr *> &eqs,
    const std::vector<hParam> &unknown_params,
    ParamList &solver_params,
    ParamList &all_params,
    const Slvs2SolveCertConfig *cfg,
    bool record_stats,
    const std::vector<const Expr *> *box_guards,
    const std::unordered_map<uint32_t, double> *custom_free_rads,
    const std::unordered_set<uint32_t> *forbidden_param_handles) {
  const auto t0 = std::chrono::steady_clock::now();
  const EffectiveCfg ecfg = resolve_cfg(cfg);
  Slvs2SolveCertResult res = {};

  auto finish = [&](Slvs2SolveCertResult r) {
    if (r.elapsed_us <= 0.0) {
      r.elapsed_us = std::chrono::duration<double, std::micro>(
          std::chrono::steady_clock::now() - t0).count();
    }
    if (record_stats) record_cert_stats(r);
    return r;
  };

  if (eqs.empty()) {
    res.status = SLVS2_CERT_SKIPPED_EMPTY;
    return finish(res);
  }
  if (unknown_params.empty() || eqs.size() > unknown_params.size()) {
    /* Overdetermined / redundant system cannot have full row rank m <= n;
     * check BEFORE SLVS1_MAX_* limits so oversized over-constrained systems
     * fail closed with SLVS1_ERR_RANK under STRICT=1! */
    res.n_vars = static_cast<uint32_t>(unknown_params.size());
    res.m_eqs  = static_cast<uint32_t>(eqs.size());
    res.status = SLVS1_ERR_RANK;
    return finish(res);
  }
  if (unknown_params.size() > SLVS1_MAX_VARS || eqs.size() > SLVS1_MAX_EQS) {
    res.n_vars = static_cast<uint32_t>(unknown_params.size());
    res.m_eqs  = static_cast<uint32_t>(eqs.size());
    res.status = SLVS2_CERT_LIMIT_EXCEEDED;
    return finish(res);
  }

  const uint32_t n_vars = static_cast<uint32_t>(unknown_params.size());
  const uint32_t m_eqs  = static_cast<uint32_t>(eqs.size());

  std::unordered_map<uint32_t, uint32_t> var_idx_map;
  var_idx_map.reserve(n_vars * 2u + 1u);
  std::vector<double> x_star(n_vars, 0.0);

  for (uint32_t i = 0; i < n_vars; i++) {
    const hParam hp = unknown_params[i];
    if (var_idx_map.count(hp.v) != 0u) {
      res.status = SLVS1_ERR_BAD_WIRE;
      return finish(res);
    }
    Param *p = solver_params.FindByIdNoOops(hp);
    if (p == nullptr) p = all_params.FindByIdNoOops(hp);
    if (p == nullptr || !std::isfinite(p->val)) {
      res.status = SLVS1_ERR_BAD_WIRE;
      return finish(res);
    }
    var_idx_map.emplace(hp.v, i);
    x_star[i] = p->val;
  }

  /* Lower all equations (and optional #certifyBox guards) into one flat DAG */
  Slvs2DagBuilder dag(n_vars);
  std::vector<uint32_t> eq_roots(m_eqs, kNodeInvalid);
  for (uint32_t r = 0; r < m_eqs; r++) {
    uint32_t root_idx = kNodeInvalid;
    const uint64_t err = dag.lower_expr(
        eqs[r], var_idx_map, forbidden_param_handles, solver_params, all_params, root_idx);
    if (err != 0ULL) {
      res.n_vars = n_vars;
      res.m_eqs = m_eqs;
      res.status = err;
      return finish(res);
    }
    eq_roots[r] = root_idx;
  }

  bool use_box_gdt = (ecfg.free_param_rad > 0.0) ||
                     (box_guards != nullptr && !box_guards->empty()) ||
                     (custom_free_rads != nullptr && !custom_free_rads->empty());
  std::vector<uint32_t> guard_roots;
  if (box_guards != nullptr && !box_guards->empty()) {
    if (box_guards->size() > kSlvs2MaxGuards) {
      res.status = SLVS2_CERT_LIMIT_EXCEEDED;
      return finish(res);
    }
    guard_roots.resize(box_guards->size(), kNodeInvalid);
    for (size_t g = 0; g < box_guards->size(); g++) {
      uint32_t gr = kNodeInvalid;
      const uint64_t err = dag.lower_expr(
          (*box_guards)[g], var_idx_map, forbidden_param_handles, solver_params, all_params, gr);
      if (err != 0ULL) {
        res.status = err;
        return finish(res);
      }
      guard_roots[g] = gr;
    }
  }

  /* Determine residual-only vs full Krawczyk mode */
  const bool res_only = ecfg.residual_only || (m_eqs > ecfg.max_krawczyk_eqs);
  uint32_t flags = 0u;
  if (res_only) flags |= SLVS1_FLAG_RESIDUAL_ONLY;
  if (use_box_gdt) flags |= SLVS1_FLAG_CHECK_BOX_GDT;

  /* Prepare #certifyBox per-variable free radii (custom pins first; uniform applied
   * after active column selection so active variables stay at x_rad == 0.0).
   * Fail closed on unknown handles, negative radii, or NaN/Inf. */
  std::vector<double> x_rad(n_vars, 0.0);
  if (custom_free_rads != nullptr) {
    for (const auto &kv : *custom_free_rads) {
      auto vit = var_idx_map.find(kv.first);
      if (vit == var_idx_map.end() || !std::isfinite(kv.second) || kv.second < 0.0) {
        res.n_vars = n_vars;
        res.m_eqs  = m_eqs;
        res.status = SLVS1_ERR_BAD_WIRE;
        return finish(res);
      }
      x_rad[vit->second] = kv.second;
    }
  }

  std::vector<uint32_t> cand_cols;
  cand_cols.reserve(n_vars);
  for (uint32_t v = 0; v < n_vars; v++) {
    if (x_rad[v] == 0.0) cand_cols.push_back(v);
  }
  if (cand_cols.size() < m_eqs) {
    res.n_vars = n_vars;
    res.m_eqs = m_eqs;
    res.status = SLVS1_ERR_BAD_WIRE;
    return finish(res);
  }

  std::vector<uint32_t> free_idx(m_eqs, 0u);
  std::vector<double> R_mat;
  std::vector<double> box_rad(m_eqs, res_only ? 0.0 : 1e-6);
  bool allow_adapt = false;

  if (res_only) {
    for (uint32_t i = 0; i < m_eqs; i++) free_idx[i] = cand_cols[i];
    if (use_box_gdt && ecfg.free_param_rad > 0.0) {
      std::vector<uint8_t> is_active(n_vars, 0u);
      for (uint32_t v : free_idx) is_active[v] = 1u;
      for (uint32_t v = 0; v < n_vars; v++) {
        if (!is_active[v] && x_rad[v] == 0.0) x_rad[v] = ecfg.free_param_rad;
      }
    }
  } else {
    std::vector<double> f_val;
    std::vector<double> J;
    const bool eval_ok = eval_dag_and_jacobian(dag, eq_roots, x_star, f_val, J);

    bool rank_ok = false;
    bool inv_ok = false;
    if (eval_ok) {
      rank_ok = select_active_columns(m_eqs, n_vars, J, cand_cols, free_idx);
      if (rank_ok) {
        std::vector<double> Jy(static_cast<size_t>(m_eqs) * m_eqs, 0.0);
        for (uint32_t r = 0; r < m_eqs; r++) {
          for (uint32_t c = 0; c < m_eqs; c++) {
            Jy[static_cast<size_t>(r) * m_eqs + c] =
                J[static_cast<size_t>(r) * n_vars + free_idx[c]];
          }
        }
        inv_ok = invert_active_jacobian(m_eqs, Jy, R_mat);
      }
    } else {
      for (uint32_t i = 0; i < m_eqs; i++) free_idx[i] = cand_cols[i];
    }

    /* Apply uniform #certifyBox radius to non-active (free) parameters if requested */
    if (use_box_gdt && ecfg.free_param_rad > 0.0) {
      std::vector<uint8_t> is_active(n_vars, 0u);
      for (uint32_t v : free_idx) is_active[v] = 1u;
      for (uint32_t v = 0; v < n_vars; v++) {
        if (!is_active[v] && x_rad[v] == 0.0) x_rad[v] = ecfg.free_param_rad;
      }
    }

    if (!eval_ok || !rank_ok || !inv_ok) {
      /* Pass finite identity R so the verified x86-64 machine code itself runs
       * and certifies the exact fail-closed error (SLVS1_ERR_DOMAIN or SLVS1_ERR_RANK). */
      R_mat.assign(static_cast<size_t>(m_eqs) * m_eqs, 0.0);
      for (uint32_t i = 0; i < m_eqs; i++) {
        R_mat[static_cast<size_t>(i) * m_eqs + i] = 1.0;
        box_rad[i] = std::min(ecfg.max_box_rad, 1e-6);
      }
      allow_adapt = false;
    } else {
      /* Compute adaptive tight Krawczyk box radii around y* */
      std::vector<double> f_eff(m_eqs, 0.0);
      for (uint32_t k = 0; k < m_eqs; k++) {
        double fk = std::fabs(f_val[k]);
        if (use_box_gdt) {
          for (uint32_t v = 0; v < n_vars; v++) {
            if (x_rad[v] > 0.0) {
              fk += std::fabs(J[static_cast<size_t>(k) * n_vars + v]) * x_rad[v];
            }
          }
        }
        f_eff[k] = fk;
      }
      const double rad_cap = use_box_gdt
          ? std::max(ecfg.max_box_rad, 1.0)
          : ecfg.max_box_rad;
      const double base_floor = use_box_gdt ? 1e-6 : 1e-9;
      const double safety = use_box_gdt ? 4.0 : 16.0;
      for (uint32_t i = 0; i < m_eqs; i++) {
        double wi = 0.0;
        if (use_box_gdt) {
          for (uint32_t k = 0; k < m_eqs; k++) {
            wi += std::fabs(R_mat[static_cast<size_t>(i) * m_eqs + k]) * f_eff[k];
          }
        } else {
          double signed_w = 0.0;
          for (uint32_t k = 0; k < m_eqs; k++) {
            signed_w += R_mat[static_cast<size_t>(i) * m_eqs + k] * f_val[k];
          }
          wi = std::fabs(signed_w);
        }
        const double scale_y = std::max(1.0, std::fabs(x_star[free_idx[i]]));
        double ri = std::max(safety * wi, base_floor * scale_y);
        if (!std::isfinite(ri) || ri <= 0.0) ri = 1e-6;
        if (ri > rad_cap) ri = rad_cap;
        box_rad[i] = ri;
      }
      allow_adapt = true;
    }
  }

  Slvs2SolveCertResult verified_res = execute_verified_slvs2_tape(
      dag, eq_roots, free_idx, x_star, box_rad, R_mat,
      use_box_gdt ? &x_rad : nullptr,
      guard_roots.empty() ? nullptr : &guard_roots,
      ecfg, flags, allow_adapt, t0);
  return finish(verified_res);
}

} /* anonymous namespace */

Slvs2SolveCertResult slvs2_certify_expr_system(
    const std::vector<const Expr *> &eqs,
    const std::vector<hParam> &unknown_params,
    ParamList &solver_params,
    ParamList &all_params,
    const Slvs2SolveCertConfig *cfg,
    bool record_stats,
    const std::vector<const Expr *> *box_guards,
    const std::unordered_map<uint32_t, double> *custom_free_rads) {
  return slvs2_certify_expr_system_impl(
      eqs, unknown_params, solver_params, all_params,
      cfg, record_stats, box_guards, custom_free_rads, nullptr);
}

Slvs2SolveCertResult slvs2_certify_system_solve(
    System &sys,
    ParamList &all_params,
    const Slvs2SolveCertConfig *cfg,
    bool record_stats) {
  const auto t0 = std::chrono::steady_clock::now();
  const EffectiveCfg ecfg = resolve_cfg(cfg);
  Slvs2SolveCertResult res = {};

  auto finish = [&](Slvs2SolveCertResult r) {
    if (r.elapsed_us <= 0.0) {
      r.elapsed_us = std::chrono::duration<double, std::micro>(
          std::chrono::steady_clock::now() - t0).count();
    }
    if (record_stats) record_cert_stats(r);
    return r;
  };

  if (sys.eq.n == 0) {
    res.status = SLVS2_CERT_SKIPPED_EMPTY;
    return finish(res);
  }

  /* Index all solver parameters and guard against duplicate handles */
  const uint32_t n_total_params = static_cast<uint32_t>(sys.param.n);
  std::unordered_map<uint32_t, const Param *> sys_param_by_h;
  sys_param_by_h.reserve(static_cast<size_t>(n_total_params) * 2u + 1u);
  for (int i = 0; i < sys.param.n; i++) {
    const Param *p = &sys.param[i];
    if (!sys_param_by_h.emplace(p->h.v, p).second) {
      res.n_vars = n_total_params;
      res.m_eqs  = static_cast<uint32_t>(sys.eq.n);
      res.status = SLVS1_ERR_BAD_WIRE;
      return finish(res);
    }
  }

  /* Validate ALL VAR_SUBSTITUTED parameters strictly:
   *  - non-null target belonging to sys.param (no dangling cyclic targets)
   *  - target itself is NOT VAR_SUBSTITUTED (acyclic leaf target)
   *  - exact solved value equality `p.val == p.substd->val` (zero sub-eps loophole) */
  uint32_t n_var_subst = 0u;
  std::unordered_set<uint32_t> subst_param_handles;
  for (int i = 0; i < sys.param.n; i++) {
    const Param &p = sys.param[i];
    if (p.tag != System::VAR_SUBSTITUTED) continue;
    n_var_subst++;
    subst_param_handles.insert(p.h.v);
    if (p.substd == nullptr) {
      /* Cyclic substitution leaves surviving target tagged VAR_SUBSTITUTED with null substd */
      res.n_vars = n_total_params;
      res.m_eqs  = static_cast<uint32_t>(sys.eq.n);
      res.status = SLVS1_ERR_RANK;
      return finish(res);
    }
    auto tit = sys_param_by_h.find(p.substd->h.v);
    if (tit == sys_param_by_h.end() || tit->second != p.substd || p.substd->h.v == p.h.v) {
      res.n_vars = n_total_params;
      res.m_eqs  = static_cast<uint32_t>(sys.eq.n);
      res.status = SLVS1_ERR_BAD_WIRE;
      return finish(res);
    }
    if (tit->second->tag == System::VAR_SUBSTITUTED) {
      res.n_vars = n_total_params;
      res.m_eqs  = static_cast<uint32_t>(sys.eq.n);
      res.status = SLVS1_ERR_RANK;
      return finish(res);
    }
    if (!std::isfinite(p.val) || !std::isfinite(p.substd->val) || p.val != p.substd->val) {
      const double diff = (std::isfinite(p.val) && std::isfinite(p.substd->val))
          ? std::fabs(p.val - p.substd->val)
          : std::numeric_limits<double>::infinity();
      res.n_vars = n_total_params;
      res.m_eqs  = static_cast<uint32_t>(sys.eq.n);
      res.max_abs_res = diff;
      res.status = SLVS1_ERR_RESIDUAL;
      return finish(res);
    }
  }

  /* Collect non-substituted equations and count EQ_SUBSTITUTED equations */
  uint32_t n_eq_subst = 0u;
  std::vector<const Expr *> eqs;
  eqs.reserve(static_cast<size_t>(sys.eq.n));
  for (int i = 0; i < sys.eq.n; i++) {
    const Equation &e = sys.eq[i];
    if (e.tag == System::EQ_SUBSTITUTED) {
      n_eq_subst++;
      continue;
    }
    if (e.e == nullptr) {
      res.status = SLVS1_ERR_BAD_WIRE;
      return finish(res);
    }
    eqs.push_back(e.e);
  }

  /* Exact substitution bijection check: trivial (p-p=0) or cyclic (p1-p2, p2-p3, p1-p3)
   * substituted equations produce n_eq_subst > n_var_subst => rank-deficient! */
  if (n_eq_subst != n_var_subst) {
    res.n_vars = n_total_params;
    res.m_eqs  = static_cast<uint32_t>(sys.eq.n);
    res.status = (n_eq_subst > n_var_subst) ? SLVS1_ERR_RANK : SLVS1_ERR_BAD_WIRE;
    return finish(res);
  }

  std::vector<hParam> unknowns;
  unknowns.reserve(static_cast<size_t>(sys.param.n));
  for (int i = 0; i < sys.param.n; i++) {
    const Param &p = sys.param[i];
    if (p.tag == System::VAR_SUBSTITUTED) continue;
    unknowns.push_back(p.h);
  }

  if (!eqs.empty()) {
    return slvs2_certify_expr_system_impl(
        eqs, unknowns, sys.param, all_params, cfg, record_stats, nullptr, nullptr,
        subst_param_handles.empty() ? nullptr : &subst_param_handles);
  }

  /* Pure-substitution system (all equations in sys.eq were a - b = 0):
   * certify p_i - p_i.substd = 0 live via verified x86-64 SLVS2! */
  if (ecfg.disable_subst_fallback || n_var_subst == 0u) {
    res.status = SLVS2_CERT_SKIPPED_EMPTY;
    return finish(res);
  }

  const uint32_t n_vars = n_total_params;
  if (n_var_subst > n_vars) {
    res.n_vars = n_vars;
    res.m_eqs  = n_var_subst;
    res.status = SLVS1_ERR_RANK;
    return finish(res);
  }
  if (n_vars > SLVS1_MAX_VARS || n_var_subst > SLVS1_MAX_EQS) {
    res.n_vars = n_vars;
    res.m_eqs  = n_var_subst;
    res.status = SLVS2_CERT_LIMIT_EXCEEDED;
    return finish(res);
  }

  std::unordered_map<uint32_t, uint32_t> pmap;
  pmap.reserve(n_vars * 2u + 1u);
  std::vector<double> x_star(n_vars, 0.0);
  for (uint32_t i = 0; i < n_vars; i++) {
    const Param &p = sys.param[static_cast<int>(i)];
    if (!std::isfinite(p.val) || !pmap.emplace(p.h.v, i).second) {
      res.status = SLVS1_ERR_BAD_WIRE;
      return finish(res);
    }
    x_star[i] = p.val;
  }

  Slvs2DagBuilder dag(n_vars);
  std::vector<uint32_t> eq_roots;
  std::vector<uint32_t> free_idx;
  eq_roots.reserve(n_var_subst);
  free_idx.reserve(n_var_subst);

  for (uint32_t i = 0; i < n_vars; i++) {
    const Param &p = sys.param[static_cast<int>(i)];
    if (p.tag != System::VAR_SUBSTITUTED) continue;
    auto tit = pmap.find(p.substd->h.v);
    if (tit == pmap.end() || tit->second == i) {
      res.status = SLVS1_ERR_BAD_WIRE;
      return finish(res);
    }
    uint32_t na = kNodeInvalid, nb = kNodeInvalid, nsub = kNodeInvalid;
    uint64_t err = dag.add_param(i, na);
    if (err == 0ULL) err = dag.add_param(tit->second, nb);
    if (err == 0ULL) err = dag.add_op(static_cast<uint32_t>(SLVS1_OP_SUB), na, nb, nsub);
    if (err != 0ULL) {
      res.status = err;
      return finish(res);
    }
    eq_roots.push_back(nsub);
    free_idx.push_back(i);
  }

  const uint32_t m_eqs = static_cast<uint32_t>(eq_roots.size());
  const bool res_only = ecfg.residual_only || (m_eqs > ecfg.max_krawczyk_eqs);
  const uint32_t flags = res_only ? SLVS1_FLAG_RESIDUAL_ONLY : 0u;
  std::vector<double> box_rad(m_eqs, res_only ? 0.0 : 1e-6);
  std::vector<double> R_mat;
  if (!res_only) {
    /* Each active variable p_i appears ONLY with coeff +1 in its own row i,
     * and targets are non-substituted (free), so J_y = I_m and R = I_m! */
    R_mat.assign(static_cast<size_t>(m_eqs) * m_eqs, 0.0);
    for (uint32_t i = 0; i < m_eqs; i++) {
      R_mat[static_cast<size_t>(i) * m_eqs + i] = 1.0;
    }
  }

  Slvs2SolveCertResult verified_res = execute_verified_slvs2_tape(
      dag, eq_roots, free_idx, x_star, box_rad, R_mat,
      nullptr, nullptr, ecfg, flags, /*allow_radius_adapt=*/false, t0);
  return finish(verified_res);
}

} /* namespace SolveSpace */
