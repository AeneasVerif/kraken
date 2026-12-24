#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_PAR_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_PAR_H

/*
 * bwen_l0_card_par.h - Multi-Core Stage-1 Parallel BnB Solver (C++17 + POSIX pthreads).
 * Includes bwen_l0_card_par_verify.h for NUMA X replication and 2-phase Stage-2 forest
 * verification over verified bwen_l0_card_check_bytes / pluggable check_fn callbacks.
 */

#include "bwen_l0_card_par_verify.h"

namespace bwen_par_detail {

/* ============================================================================
 * PART 2: Concurrent Stage-1 Multi-Core Parallel BnB Solver Internals
 * ============================================================================ */

struct FrontierTask {
  uint64_t shard_id = 0ULL;
  double lb = -1e300;
  double mu_hint = 0.0;
  uint64_t must_mask = 0ULL;
  uint64_t k1 = 0ULL;
  uint16_t depth = 0u;
  uint32_t next_bvar = 0xFFFFFFFFu;
  std::vector<uint8_t> assign;

  bool has_witness = false;
  bool has_mc = false;
  uint8_t mc_T = 0u;
  double witness_mu = 0.0;
  std::vector<uint64_t> mc_w_ints;
  std::vector<double> witness_thetas;
};

struct FrontierTaskCmp {
  bool operator()(const FrontierTask &a, const FrontierTask &b) const { return a.lb > b.lb; }
};

struct ShardEmitPiece {
  uint64_t shard_id = 0ULL;
  uint64_t init_mm = 0ULL;
  uint64_t body_events = 0ULL;
  uint64_t max_depth = 1ULL;
  bool has_defers = false;
  std::vector<uint8_t> init_assign;
  std::vector<u64> body_words;
};

struct GlobalTopMPool {
  uint64_t p = 0ULL;
  uint64_t k_cap = 0ULL;
  uint64_t pool_m = 1ULL;
  std::mutex mu;
  std::vector<BwenParPoolEntry> entries;
  double best_P_hi = iv_pinf();
  double cutoff_P_hi = iv_pinf();

  std::atomic<uint64_t> g_cutoff_bits{0ULL};
  std::atomic<uint64_t> g_pool_full{0ULL};
  std::atomic<uint64_t> g_pool_ver{0ULL};
  std::atomic<uint64_t> mutex_acqs{0ULL};
  std::atomic<uint64_t> cutoff_updates{0ULL};

  void init_from_root(const L0CardState *rst) {
    p = rst->prob->p;
    k_cap = rst->k_cap;
    pool_m = rst->pool_m;
    entries.clear();
    for (u64 m = 0ULL; m < rst->pool_len; ++m) {
      BwenParPoolEntry e;
      e.P_hi = rst->pool_P_hi[m];
      u64 nnz = rst->pool_nnz[m];
      e.supp.assign(rst->pool_supp + m * k_cap, rst->pool_supp + m * k_cap + nnz);
      e.vals.assign(rst->pool_vals + m * k_cap, rst->pool_vals + m * k_cap + nnz);
      entries.push_back(std::move(e));
    }
    best_P_hi = entries.empty() ? iv_pinf() : entries[0].P_hi;
    cutoff_P_hi = (entries.size() == pool_m) ? entries.back().P_hi : iv_pinf();
    g_cutoff_bits.store(f64_to_u64(cutoff_P_hi), std::memory_order_relaxed);
    g_pool_full.store((entries.size() == pool_m) ? 1ULL : 0ULL, std::memory_order_relaxed);
    g_pool_ver.store(1ULL, std::memory_order_relaxed);
  }

  double load_cutoff_relaxed() const {
    return u64_to_f64(g_cutoff_bits.load(std::memory_order_relaxed));
  }

  void cas_decrease_cutoff(double new_cut) {
    uint64_t nb = f64_to_u64(new_cut);
    uint64_t old = g_cutoff_bits.load(std::memory_order_relaxed);
    while (new_cut < u64_to_f64(old)) {
      if (g_cutoff_bits.compare_exchange_weak(old, nb, std::memory_order_release,
                                              std::memory_order_relaxed)) {
        cutoff_updates.fetch_add(1ULL, std::memory_order_relaxed);
        break;
      }
    }
  }

  void copy_to_state_locked(L0CardState *st) const {
    st->pool_len = static_cast<u64>(entries.size());
    for (size_t m = 0; m < entries.size(); ++m) {
      st->pool_P_hi[m] = entries[m].P_hi;
      u64 nnz = static_cast<u64>(entries[m].supp.size());
      st->pool_nnz[m] = nnz;
      for (u64 t = 0ULL; t < nnz; ++t) {
        st->pool_supp[m * k_cap + t] = entries[m].supp[t];
        st->pool_vals[m * k_cap + t] = entries[m].vals[t];
      }
    }
    st->best_P_hi = best_P_hi;
    st->cutoff_P_hi = cutoff_P_hi;
  }

  void sync_state_if_stale(L0CardState *st, uint64_t &local_ver) {
    if (g_pool_full.load(std::memory_order_acquire) != 0ULL) {
      double gc = load_cutoff_relaxed();
      if (gc < st->cutoff_P_hi) st->cutoff_P_hi = gc;
    }
    uint64_t gv = g_pool_ver.load(std::memory_order_acquire);
    if (gv != local_ver) {
      std::lock_guard<std::mutex> lk(mu);
      copy_to_state_locked(st);
      local_ver = g_pool_ver.load(std::memory_order_relaxed);
    }
  }

  void offer_entry_locked(const u32 *supp, const f64 *vals, u64 nnz, f64 p_hi, bool &changed) {
    size_t match_idx = entries.size();
    for (size_t m = 0; m < entries.size(); ++m) {
      if (entries[m].supp.size() == nnz) {
        bool same = true;
        for (u64 t = 0ULL; t < nnz; ++t) {
          if (entries[m].supp[t] != supp[t]) {
            same = false;
            break;
          }
        }
        if (same) {
          match_idx = m;
          break;
        }
      }
    }
    if (match_idx < entries.size()) {
      if (p_hi >= entries[match_idx].P_hi) return;
      entries.erase(entries.begin() + static_cast<std::ptrdiff_t>(match_idx));
    } else if (entries.size() == pool_m && p_hi >= entries.back().P_hi) {
      return;
    }
    BwenParPoolEntry ne;
    ne.P_hi = p_hi;
    ne.supp.assign(supp, supp + nnz);
    ne.vals.assign(vals, vals + nnz);
    auto it = std::upper_bound(entries.begin(), entries.end(), p_hi,
                               [](double val, const BwenParPoolEntry &e) { return val < e.P_hi; });
    entries.insert(it, std::move(ne));
    if (entries.size() > pool_m) entries.pop_back();
    changed = true;
  }

  void push_worker_pool_delta(L0CardState *st, uint64_t &local_ver, u64 prev_len,
                              const f64 *prev_pHi) {
    bool dirty = (st->pool_len != prev_len);
    if (!dirty) {
      for (u64 m = 0ULL; m < st->pool_len; ++m) {
        if (st->pool_P_hi[m] != prev_pHi[m]) {
          dirty = true;
          break;
        }
      }
    }
    if (!dirty) return;
    /* Lock-free fast reject when pool is full and nothing beats global cutoff */
    if (g_pool_full.load(std::memory_order_acquire) != 0ULL) {
      double gc = load_cutoff_relaxed();
      bool any_cand = false;
      for (u64 m = 0ULL; m < st->pool_len; ++m) {
        if (st->pool_P_hi[m] < gc) {
          any_cand = true;
          break;
        }
      }
      if (!any_cand) {
        if (gc < st->cutoff_P_hi) st->cutoff_P_hi = gc;
        return;
      }
    }
    std::lock_guard<std::mutex> lk(mu);
    mutex_acqs.fetch_add(1ULL, std::memory_order_relaxed);
    bool changed = false;
    for (u64 m = 0ULL; m < st->pool_len; ++m) {
      offer_entry_locked(st->pool_supp + m * k_cap, st->pool_vals + m * k_cap, st->pool_nnz[m],
                         st->pool_P_hi[m], changed);
    }
    if (changed) {
      best_P_hi = entries[0].P_hi;
      if (entries.size() == pool_m) {
        cutoff_P_hi = entries.back().P_hi;
        cas_decrease_cutoff(cutoff_P_hi);
        g_pool_full.store(1ULL, std::memory_order_release);
      }
      g_pool_ver.fetch_add(1ULL, std::memory_order_release);
    }
    copy_to_state_locked(st);
    local_ver = g_pool_ver.load(std::memory_order_relaxed);
  }
};

struct SharedBnbContext {
  GlobalTopMPool gpool;
  std::mutex q_mu;
  std::condition_variable q_cv;
  std::priority_queue<FrontierTask, std::vector<FrontierTask>, FrontierTaskCmp> pq;
  uint64_t in_flight = 0ULL;
  std::atomic<uint64_t> idle_workers{0ULL};
  std::atomic<uint64_t> queue_size{0ULL};
  std::atomic<uint64_t> next_shard_id{1ULL};
  std::atomic<uint64_t> total_nodes{0ULL};
  std::atomic<uint64_t> resplit_events{0ULL};
  std::atomic<uint64_t> resplit_shards{0ULL};
  std::atomic<bool> stop_flag{false};
  std::atomic<bool> hit_limit{false};
  std::atomic<bool> fatal_err{false};

  std::mutex out_mu;
  std::unordered_map<uint64_t, ShardEmitPiece> shard_pieces;
  double min_leaf_D_lo = iv_pinf();
  double min_prune_D_lo = iv_pinf();
  double min_unfinished_lb = iv_pinf();

  void push_task_locked(FrontierTask &&ft) {
    pq.push(std::move(ft));
    queue_size.store(static_cast<uint64_t>(pq.size()), std::memory_order_relaxed);
  }
};

struct DeferNodeInfo {
  uint64_t shard_id = 0ULL;
  uint64_t mm = 0ULL;
  std::vector<uint8_t> assign;
};

static inline FrontierTask make_frontier_task(L0CardState *st, u32 nid, uint64_t shard_id,
                                              std::unordered_map<u32, DeferNodeInfo> &defer_map) {
  const u64 n = st->prob->n;
  const u64 p = st->prob->p;
  u64 k1 = 0ULL;
  l0c_reconstruct_assign(st, nid, &k1);
  FrontierTask ft;
  ft.shard_id = shard_id;
  ft.lb = st->tree_nodes[nid].D_lo;
  ft.mu_hint = st->tree_nodes[nid].mu_hint;
  ft.must_mask = st->cur_must_mask;
  ft.k1 = k1;
  ft.depth = st->tree_nodes[nid].depth;
  ft.next_bvar = st->tree_nodes[nid].next_bvar;
  ft.assign.assign(st->cur_assign, st->cur_assign + p);

  if (st->emit_enabled != 0ULL) {
    L0CardEmitMeta &em = st->emit_meta[nid];
    if (em.mc_T > 0u && em.theta_slot != 0xFFFFFFFFu && em.mc_w_off != 0xFFFFFFFFu) {
      ft.has_witness = true;
      ft.has_mc = true;
      ft.mc_T = em.mc_T;
      ft.witness_mu = em.mc_mu;
      ft.mc_w_ints.assign(st->emit_mc_weights + em.mc_w_off,
                          st->emit_mc_weights + em.mc_w_off + em.mc_T);
      ft.witness_thetas.resize(static_cast<size_t>(em.mc_T) * static_cast<size_t>(n));
      for (u64 t = 0ULL; t < (u64)em.mc_T; ++t) {
        const f64 *th = st->emit_thetas + ((u64)em.theta_slot + t) * (n + 1ULL);
        std::memcpy(ft.witness_thetas.data() + t * n, th + 1ULL, static_cast<size_t>(n * 8ULL));
      }
    } else if (em.theta_slot != 0xFFFFFFFFu) {
      ft.has_witness = true;
      ft.has_mc = false;
      const f64 *th = st->emit_thetas + (u64)em.theta_slot * (n + 1ULL);
      ft.witness_mu = th[0];
      ft.witness_thetas.assign(th + 1ULL, th + 1ULL + n);
    }
    em.kind = L0_PAR_NODE_KIND_DEFERRED;
    em.b_aux0 = static_cast<u32>(shard_id);
    DeferNodeInfo info;
    info.shard_id = shard_id;
    info.mm = ft.must_mask;
    info.assign = ft.assign;
    defer_map[nid] = std::move(info);
  }
  return ft;
}

static inline bool expand_one_node(L0CardState *st, u32 nid, f64 pop_lb, bool comp_d,
                                   bool use_sos1, uint64_t &nodes_added_out, bool &hit_limit_out) {
  const u64 p = st->prob->p;
  const u64 k_cap = st->k_cap;
  const u64 ps = st->p_surv;
  nodes_added_out = 0ULL;

  u64 k1 = 0ULL;
  l0c_reconstruct_assign(st, nid, &k1);
  u64 par_mm = st->cur_must_mask;
  f64 par_mu = st->tree_nodes[nid].mu_hint;
  f64 par_lb = st->tree_nodes[nid].D_lo;
  u16 par_depth = st->tree_nodes[nid].depth;
  u64 bvar = (u64)st->tree_nodes[nid].next_bvar;

  if (bvar >= p || (st->cur_assign[bvar] != L0_CARD_FAST_UNDEC &&
                    st->cur_assign[bvar] < L0_CARD_FAST_MP_BASE)) {
    bvar = p;
    for (u64 si = 0ULL; si < ps; ++si) {
      u64 j = (u64)st->surv[si];
      if (st->cur_assign[j] >= L0_CARD_FAST_MP_BASE) {
        bvar = j;
        break;
      }
      if (bvar >= p && st->cur_assign[j] == L0_CARD_FAST_UNDEC) bvar = j;
    }
  }
  if (bvar >= p) {
    if (!iv_is_finite(pop_lb)) {
      st->min_leaf_D_lo = iv_ninf();
      hit_limit_out = true;
      st->timed_out = 1ULL;
      return false;
    }
    if (pop_lb < st->min_leaf_D_lo) st->min_leaf_D_lo = pop_lb;
    if (pop_lb < st->min_prune_D_lo) st->min_prune_D_lo = pop_lb;
    f64 tol_b = l0c_tol_eff(st, st->cutoff_P_hi);
    f64 gap_b = f64_sub_hi(st->cutoff_P_hi, pop_lb);
    if (!iv_is_finite(gap_b) || gap_b > tol_b) {
      hit_limit_out = true;
      st->timed_out = 1ULL;
      return false;
    }
    return true;
  }

  u64 bmode = 0ULL, sos_g = 0ULL, sl_lo = 0ULL, sl_mid = 0ULL, sl_hi = 0ULL;
  u32 sing_var = (u32)bvar;
  if (st->cur_assign[bvar] >= L0_CARD_FAST_MP_BASE) {
    sos_g = (u64)(st->cur_assign[bvar] - L0_CARD_FAST_MP_BASE);
    u32 cid = st->sos_comp_id[bvar];
    u64 c_lo = (u64)st->sos_off[cid];
    u64 c_hi = (u64)st->sos_off[cid + 1u];
    u8 tag = (u8)(L0_CARD_FAST_MP_BASE + sos_g);
    u64 mcnt = 0ULL, first_k = c_hi, last_k = c_lo;
    for (u64 k = c_lo; k < c_hi; ++k) {
      if (st->cur_assign[st->sos_cols[k]] == tag) {
        if (mcnt == 0ULL) {
          first_k = k;
          sing_var = st->sos_cols[k];
        }
        last_k = k + 1ULL;
        mcnt += 1ULL;
      }
    }
    if (mcnt <= 1ULL) {
      bmode = 3ULL;
    } else {
      bmode = 2ULL;
      sl_lo = first_k;
      sl_hi = last_k;
      u64 half = mcnt >> 1ULL, seen = 0ULL;
      sl_mid = first_k + 1ULL;
      for (u64 k = first_k; k < last_k; ++k) {
        if (st->cur_assign[st->sos_cols[k]] == tag) {
          seen += 1ULL;
          if (seen == half) {
            sl_mid = k + 1ULL;
            break;
          }
        }
      }
    }
  } else if (use_sos1) {
    u32 cid = st->sos_comp_id[bvar];
    u64 c_lo = (u64)st->sos_off[cid];
    u64 c_hi = (u64)st->sos_off[cid + 1u];
    if (c_hi >= c_lo + 2ULL) {
      u64 ucnt = 0ULL;
      bool has_f1 = false;
      for (u64 k = c_lo; k < c_hi; ++k) {
        u8 s = st->cur_assign[st->sos_cols[k]];
        if (s == L0_CARD_FAST_UNDEC) ucnt += 1ULL;
        else if (s == L0_CARD_FAST_FIXED1) has_f1 = true;
      }
      u64 ng = l0c_alloc_mp_group(par_mm);
      if (ucnt >= 2ULL && !has_f1 && ng < 64ULL) {
        bmode = 1ULL;
        sos_g = ng;
        sl_lo = c_lo;
        sl_hi = c_hi;
      }
    }
  }

  if (st->emit_enabled != 0ULL) {
    L0CardEmitMeta *pem = &st->emit_meta[nid];
    if (bmode == 0ULL) {
      pem->kind = L0_NODE_KIND_BRANCH_BIN;
      pem->b_aux0 = (u32)bvar;
    } else if (bmode == 1ULL) {
      pem->kind = L0_NODE_KIND_BRANCH_SOS1;
      pem->mp_g = (u8)sos_g;
      pem->b_aux0 = (u32)sl_lo;
      pem->b_aux1 = (u32)(sl_hi - sl_lo);
    } else if (bmode == 2ULL) {
      pem->kind = L0_NODE_KIND_SPLIT_SOS1;
      pem->mp_g = (u8)sos_g;
      pem->b_aux0 = (u32)sl_lo;
      pem->b_aux1 = (u32)(sl_mid - sl_lo);
    } else {
      pem->kind = L0_NODE_KIND_SING_SOS1;
      pem->mp_g = (u8)sos_g;
      pem->b_aux0 = sing_var;
    }
  }

  const u64 n_sides = (bmode == 3ULL) ? 1ULL : 2ULL;
  for (u64 side = 0ULL; side < n_sides; ++side) {
    u64 k1_tmp = 0ULL;
    if (side > 0ULL) l0c_reconstruct_assign(st, nid, &k1_tmp);
    u64 pre_fix_start = st->fix_len, pre_fix_cnt = 0ULL;
    bool fix_ok = true;
    u64 child_mm = par_mm, ck1 = k1;
    u32 child_bvar = 0xFFFFFFFFu;
    u8 child_bval = 0u;

    if (bmode == 0ULL) {
      child_bvar = (u32)bvar;
      child_bval = (side == 0ULL) ? L0_CARD_FAST_FIXED1 : L0_CARD_FAST_FIXED0;
      ck1 = k1 + ((child_bval == L0_CARD_FAST_FIXED1) ? 1ULL : 0ULL);
      st->cur_assign[bvar] = child_bval;
      if (child_bval == L0_CARD_FAST_FIXED1 && comp_d) {
        u32 cid = st->sos_comp_id[bvar];
        u64 c_lo = (u64)st->sos_off[cid], c_hi = (u64)st->sos_off[cid + 1u];
        if (c_hi > c_lo + 1ULL) {
          if (st->fix_len >= st->fix_cap) {
            fix_ok = false;
          } else {
            u32 pk = ((u32)c_lo << 16u) | (u32)(c_hi - c_lo);
            st->fix_ops[st->fix_len].var = pk;
            st->fix_ops[st->fix_len].val = L0_CARD_OP_SLICE_FIX0;
            l0c_apply_fix_op(st, &st->fix_ops[st->fix_len], st->cur_assign, &child_mm);
            st->fix_len += 1ULL;
            pre_fix_cnt = 1ULL;
          }
        }
      }
    } else if (bmode == 1ULL) {
      u32 pk = ((u32)sl_lo << 16u) | (u32)(sl_hi - sl_lo);
      if (st->fix_len >= st->fix_cap) {
        fix_ok = false;
      } else {
        st->fix_ops[st->fix_len].var = pk;
        st->fix_ops[st->fix_len].val =
            (side == 0ULL) ? (L0_CARD_OP_SLICE_MP_BASE + (u32)sos_g) : L0_CARD_OP_SLICE_FIX0;
        l0c_apply_fix_op(st, &st->fix_ops[st->fix_len], st->cur_assign, &child_mm);
        st->fix_len += 1ULL;
        pre_fix_cnt = 1ULL;
      }
    } else if (bmode == 2ULL) {
      u64 slo = (side == 0ULL) ? sl_mid : sl_lo;
      u64 slen = (side == 0ULL) ? (sl_hi - sl_mid) : (sl_mid - sl_lo);
      u32 oval = (side == 0ULL) ? (comp_d ? L0_CARD_OP_SLICE_FIX0 : L0_CARD_OP_SLICE_UNDEC)
                                : L0_CARD_OP_SLICE_FIX0;
      if (st->fix_len >= st->fix_cap) {
        fix_ok = false;
      } else {
        st->fix_ops[st->fix_len].var = ((u32)slo << 16u) | (u32)slen;
        st->fix_ops[st->fix_len].val = oval;
        l0c_apply_fix_op(st, &st->fix_ops[st->fix_len], st->cur_assign, &child_mm);
        st->fix_len += 1ULL;
        pre_fix_cnt = 1ULL;
      }
    } else {
      child_bvar = sing_var;
      child_bval = L0_CARD_FAST_FIXED1;
      ck1 = k1 + 1ULL;
      st->cur_assign[sing_var] = L0_CARD_FAST_FIXED1;
      child_mm = par_mm & ~(1ULL << sos_g);
    }

    if (!fix_ok) {
      st->fix_len = pre_fix_start;
      hit_limit_out = true;
      st->timed_out = 1ULL;
      return false;
    }

    st->cur_must_mask = child_mm;
    st->ev_depth = (u64)par_depth + 1ULL;
    u32 rec_cid = 0xFFFFFFFFu;
    if (ck1 > k_cap) {
      st->fix_len = pre_fix_start;
      if (st->emit_enabled != 0ULL) {
        rec_cid = l0c_emit_record_leaf(st, nid, L0_NODE_KIND_INFEAS, 0u, 0u, 0.0);
      }
    } else {
      st->nodes_explored += 1ULL;
      nodes_added_out += 1ULL;
      for (u64 si = 0ULL; si < ps; ++si) st->beta_cand[st->surv[si]] = 0.0;
      st->ev_scr_head = 0xFFFFFFFFu;
      st->ev_scr_tail = 0xFFFFFFFFu;
      st->ev_mc_T = 0ULL;
      st->allow_mid_simprune = (((st->flags & L0_CARD_FAST_FLAG_EL0PS2) != 0ULL) &&
                                !(st->pool_m > 1ULL && p > 2048ULL))
                                   ? 1ULL
                                   : 0ULL;
      l0c_eval_node(st, st->cur_assign, ck1, par_mu, 5ULL, true);
      ck1 = st->ev_k1_out;
      child_mm = st->cur_must_mask;
      f64 screen_d_lo = st->cert.D_lo, screen_mu = st->cert_mu;
      u32 best_th_slot = 0xFFFFFFFFu;
      if (st->emit_enabled != 0ULL && st->ev_pruned == 0ULL) {
        best_th_slot = l0c_emit_save_theta(st, st->cert_mu, st->theta_buf);
      }
      u64 r_rem = (k_cap > ck1) ? (k_cap - ck1) : 0ULL;
      f64 c_mu = par_mu;
      if (st->timed_out == 0ULL && st->ev_pruned == 0ULL && r_rem > 0ULL &&
          (st->ev_z_sum > 1.45 * (f64)r_rem || st->ev_z_sum < 0.55 * (f64)r_rem)) {
        f64 mu2 = (st->ev_z_sum > 1.45 * (f64)r_rem)
                      ? ((par_mu > 0.0) ? (par_mu * 2.5) : 1e-4)
                      : (par_mu * 0.4);
        f64 prev_d_lo = st->ev_D_lo, prev_mu = st->ev_mu_used;
        u64 prev_bv = st->ev_bvar;
        l0c_eval_node(st, st->cur_assign, ck1, mu2, 5ULL, true);
        ck1 = st->ev_k1_out;
        child_mm = st->cur_must_mask;
        screen_d_lo = st->cert.D_lo;
        screen_mu = st->cert_mu;
        if (st->timed_out == 0ULL && st->ev_pruned == 0ULL) {
          u32 th2_slot = 0xFFFFFFFFu;
          if (st->emit_enabled != 0ULL) {
            th2_slot = l0c_emit_save_theta(st, st->cert_mu, st->theta_buf);
          }
          if (iv_is_finite(prev_d_lo) && (!iv_is_finite(st->ev_D_lo) || prev_d_lo > st->ev_D_lo)) {
            st->ev_D_lo = prev_d_lo;
            st->ev_bvar = prev_bv;
            st->ev_mu_used = prev_mu;
          } else {
            c_mu = mu2;
            best_th_slot = th2_slot;
          }
        }
      }
      st->allow_mid_simprune = 0ULL;
      if (bmode == 0ULL && iv_is_finite(st->ev_D_lo) && iv_is_finite(par_lb)) {
        f64 lift = st->ev_D_lo - par_lb;
        if (lift < 0.0) lift = 0.0;
        if (side == 0ULL) {
          st->pc_sum1[bvar] += lift;
          st->pc_cnt1[bvar] += 1u;
        } else {
          st->pc_sum0[bvar] += lift;
          st->pc_cnt0[bvar] += 1u;
        }
      }
      if (st->timed_out != 0ULL) {
        hit_limit_out = true;
      } else if (st->ev_pruned != 0ULL) {
        if (st->emit_enabled != 0ULL) {
          u8 lkind = (st->ev_pruned == 3ULL) ? L0_NODE_KIND_MC_PRUNED : L0_NODE_KIND_PRUNED;
          u8 cop = 0u;
          u32 pidx = 0u;
          if (!iv_is_finite(st->ev_D_lo) && st->ev_D_lo > 0.0) {
            lkind = L0_NODE_KIND_INFEAS;
          } else {
            if (lkind != L0_NODE_KIND_MC_PRUNED && ck1 == k_cap && child_mm == 0ULL) cop = 1u;
            if (st->ev_pruned == 2ULL) {
              lkind = L0_NODE_KIND_CLOSED_LEAF;
              pidx = (st->ev_pool_hit < st->pool_len) ? (u32)st->ev_pool_hit : 0u;
            }
          }
          u32 sv_head = st->ev_scr_head, sv_tail = st->ev_scr_tail;
          rec_cid = l0c_emit_record_leaf(st, nid, lkind, cop, pidx, st->cert_mu);
          if (rec_cid != 0xFFFFFFFFu) {
            st->tree_nodes[rec_cid].bvar = child_bvar;
            st->tree_nodes[rec_cid].bval = child_bval;
            st->tree_nodes[rec_cid].fix_off = (u32)pre_fix_start;
            st->tree_nodes[rec_cid].fix_len = (u16)(st->fix_len - pre_fix_start);
            st->emit_meta[rec_cid].scr_head = sv_head;
            st->emit_meta[rec_cid].scr_tail = sv_tail;
          }
        } else {
          st->fix_len = pre_fix_start;
        }
      } else {
        f64 clb = iv_is_finite(st->ev_D_lo) ? st->ev_D_lo : iv_ninf();
        bool inherited_par = false;
        if (iv_is_finite(par_lb) && par_lb > clb) {
          clb = par_lb;
          inherited_par = true;
          if (st->emit_enabled != 0ULL && st->emit_meta[nid].theta_slot != 0xFFFFFFFFu) {
            best_th_slot = st->emit_meta[nid].theta_slot;
          }
        }
        if ((st->flags & L0_CARD_FAST_FLAG_SCREEN) != 0ULL && st->pool_len == st->pool_m &&
            iv_is_finite(screen_d_lo)) {
          f64 gap_hi = f64_sub_hi(st->cutoff_P_hi, screen_d_lo);
          if (iv_is_finite(gap_hi) && gap_hi >= 0.0) {
            (void)l0c_screen_node(st, st->cur_assign, gap_hi, screen_mu);
            child_mm = st->cur_must_mask;
          }
        }
        u64 eff_ck1 = 0ULL, n_und = 0ULL, mp_act = 0ULL;
        bool empty_mp =
            l0c_count_assign_stats(st, st->cur_assign, child_mm, &eff_ck1, &n_und, &mp_act);
        bool exact_k = (st->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
        if ((st->flags & L0_CARD_FAST_FLAG_EL0PS4) != 0ULL && !empty_mp &&
            eff_ck1 + mp_act <= k_cap && !(exact_k && (eff_ck1 + n_und < k_cap)) &&
            !((eff_ck1 == k_cap || n_und == 0ULL) && child_mm == 0ULL) &&
            (par_depth == 0u ||
             (par_depth <= 1u && st->nodes_explored <= 32ULL && st->prob->n * ps <= 8000000ULL))) {
          u64 mc_nf = l0c_run_kelley_multicut(st, st->cur_assign, eff_ck1, 8ULL, true);
          child_mm = st->cur_must_mask;
          if (iv_is_finite(st->ev_D_lo) && st->ev_D_lo > clb) {
            clb = st->ev_D_lo;
            inherited_par = false;
          }
          if (mc_nf > 0ULL && st->ev_pruned == 0ULL) {
            empty_mp =
                l0c_count_assign_stats(st, st->cur_assign, child_mm, &eff_ck1, &n_und, &mp_act);
          }
        }
        u64 tot_fix = st->fix_len - pre_fix_start;
        u64 scr_fix_cnt = (tot_fix > pre_fix_cnt) ? (tot_fix - pre_fix_cnt) : 0ULL;
        bool child_done = false;
        if (st->ev_pruned == 3ULL) {
          child_done = true;
          if (st->emit_enabled != 0ULL) {
            u32 sv_head = st->ev_scr_head, sv_tail = st->ev_scr_tail;
            rec_cid = l0c_emit_record_leaf(st, nid, L0_NODE_KIND_MC_PRUNED, 0u, 0u, st->ev_mc_mu);
            if (rec_cid != 0xFFFFFFFFu) {
              st->tree_nodes[rec_cid].bvar = child_bvar;
              st->tree_nodes[rec_cid].bval = child_bval;
              st->tree_nodes[rec_cid].fix_off = (u32)pre_fix_start;
              st->tree_nodes[rec_cid].fix_len = (u16)tot_fix;
              st->emit_meta[rec_cid].scr_head = sv_head;
              st->emit_meta[rec_cid].scr_tail = sv_tail;
            }
          }
        } else if (scr_fix_cnt > 0ULL) {
          if (empty_mp || eff_ck1 + mp_act > k_cap || (exact_k && (eff_ck1 + n_und < k_cap))) {
            if (st->cutoff_P_hi < st->min_leaf_D_lo) st->min_leaf_D_lo = st->cutoff_P_hi;
            child_done = true;
            if (st->emit_enabled != 0ULL) {
              u32 sv_head = st->ev_scr_head, sv_tail = st->ev_scr_tail;
              rec_cid = l0c_emit_record_leaf(st, nid, L0_NODE_KIND_INFEAS, 0u, 0u, 0.0);
              if (rec_cid != 0xFFFFFFFFu) {
                st->tree_nodes[rec_cid].bvar = child_bvar;
                st->tree_nodes[rec_cid].bval = child_bval;
                st->tree_nodes[rec_cid].fix_off = (u32)pre_fix_start;
                st->tree_nodes[rec_cid].fix_len = (u16)tot_fix;
                st->emit_meta[rec_cid].scr_head = sv_head;
                st->emit_meta[rec_cid].scr_tail = sv_tail;
              }
            }
          } else if ((eff_ck1 == k_cap || n_und == 0ULL) && child_mm == 0ULL) {
            u32 sv_head = st->ev_scr_head, sv_tail = st->ev_scr_tail;
            l0c_eval_node(st, st->cur_assign, eff_ck1, c_mu, 1ULL, false);
            if (st->ev_pruned == 0ULL || st->timed_out != 0ULL) {
              hit_limit_out = true;
              st->timed_out = 1ULL;
            } else if (st->emit_enabled != 0ULL) {
              u8 lkind =
                  (st->ev_pruned == 2ULL) ? L0_NODE_KIND_CLOSED_LEAF : L0_NODE_KIND_PRUNED;
              u32 pidx = (st->ev_pool_hit < st->pool_len) ? (u32)st->ev_pool_hit : 0u;
              u8 cop = (eff_ck1 == k_cap) ? 1u : 0u;
              rec_cid = l0c_emit_record_leaf(st, nid, lkind, cop, pidx, st->cert_mu);
              if (rec_cid != 0xFFFFFFFFu) {
                st->tree_nodes[rec_cid].bvar = child_bvar;
                st->tree_nodes[rec_cid].bval = child_bval;
                st->tree_nodes[rec_cid].fix_off = (u32)pre_fix_start;
                st->tree_nodes[rec_cid].fix_len = (u16)tot_fix;
                st->emit_meta[rec_cid].scr_head = sv_head;
                st->emit_meta[rec_cid].scr_tail = sv_tail;
              }
            }
            child_done = true;
          }
        }
        bool pushed = false;
        if (!child_done && !hit_limit_out && st->timed_out == 0ULL) {
          if (st->tree_len < st->tree_cap && l0c_heap_push(st, clb, (u32)st->tree_len)) {
            u32 cid = (u32)st->tree_len;
            L0CardTreeNode *cn = &st->tree_nodes[cid];
            cn->D_lo = clb;
            cn->mu_hint = st->ev_mu_used;
            cn->must_mask = child_mm;
            cn->parent = nid;
            cn->bvar = child_bvar;
            cn->next_bvar = (u32)st->ev_bvar;
            cn->fix_off = (u32)pre_fix_start;
            cn->fix_len = (u16)tot_fix;
            cn->mp_lo = 0u;
            cn->mp_len = 0u;
            cn->depth = (u16)(par_depth + 1u);
            cn->bval = child_bval;
            cn->k1 = (u8)eff_ck1;
            cn->bkind = 0u;
            cn->mp_g = 0u;
            cn->pad0 = 0u;
            st->tree_len += 1ULL;
            l0c_emit_init_meta(st, cid);
            if (st->emit_enabled != 0ULL) {
              if (inherited_par) {
                st->emit_meta[cid].theta_slot = st->emit_meta[nid].theta_slot;
                st->emit_meta[cid].mc_w_off = st->emit_meta[nid].mc_w_off;
                st->emit_meta[cid].mc_T = st->emit_meta[nid].mc_T;
                st->emit_meta[cid].mc_mu = st->emit_meta[nid].mc_mu;
              } else if (st->ev_mc_T > 0ULL && st->ev_mc_th_slot != 0xFFFFFFFFu) {
                st->emit_meta[cid].theta_slot = st->ev_mc_th_slot;
                st->emit_meta[cid].mc_w_off = st->ev_mc_w_off;
                st->emit_meta[cid].mc_T = (u8)st->ev_mc_T;
                st->emit_meta[cid].mc_mu = st->ev_mc_mu;
              } else {
                st->emit_meta[cid].theta_slot = best_th_slot;
              }
              st->emit_meta[cid].scr_head = st->ev_scr_head;
              st->emit_meta[cid].scr_tail = st->ev_scr_tail;
            }
            rec_cid = cid;
            pushed = true;
          } else {
            hit_limit_out = true;
            st->timed_out = 1ULL;
          }
        }
        if (!pushed && !(child_done && st->emit_enabled != 0ULL && tot_fix > 0ULL)) {
          st->fix_len = pre_fix_start;
        }
      }
    }
    if (st->emit_enabled != 0ULL) {
      if (side == 0ULL) st->emit_meta[nid].child0 = rec_cid;
      else st->emit_meta[nid].child1 = rec_cid;
    }
    if (hit_limit_out || st->timed_out != 0ULL) {
      hit_limit_out = true;
      return false;
    }
  }
  return true;
}

static inline bool emit_scr_chain_vec(const L0CardState *st, u32 scr_head, std::vector<u64> &w,
                                      u64 &n_events) {
  const u64 n = st->prob->n;
  u32 cur = scr_head;
  while (cur != 0xFFFFFFFFu) {
    if ((u64)cur >= st->emit_scr_len) return false;
    const L0CardEmitScr *sr = &st->emit_scrs[cur];
    u64 nf = (u64)sr->fix_len;
    if (nf == 0ULL) {
      cur = sr->next;
      continue;
    }
    if (sr->scr_kind == L0_EMIT_SCR_SINGLE) {
      if (sr->theta_slot == 0xFFFFFFFFu) return false;
      const f64 *th = st->emit_thetas + (u64)sr->theta_slot * (n + 1ULL);
      w.push_back(L0C1_OP_SCREEN);
      w.push_back(c0_f64_to_bits(sr->mu));
      w.push_back(nf);
      for (u64 fi = 0ULL; fi < nf; ++fi) {
        w.push_back(l0c_encode_scr_op_word(&st->fix_ops[(u64)sr->fix_off + fi]));
      }
      for (u64 i = 0ULL; i < n; ++i) w.push_back(c0_f64_to_bits(th[1ULL + i]));
      n_events += 1ULL;
    } else if (sr->scr_kind == L0_EMIT_SCR_RESCREEN) {
      w.push_back(L0C1_OP_RESCREEN_MU);
      w.push_back(c0_f64_to_bits(sr->mu));
      w.push_back(nf);
      for (u64 fi = 0ULL; fi < nf; ++fi) {
        w.push_back(l0c_encode_scr_op_word(&st->fix_ops[(u64)sr->fix_off + fi]));
      }
      n_events += 1ULL;
    } else if (sr->scr_kind == L0_EMIT_SCR_MULTICUT) {
      u64 T = (u64)sr->mc_T;
      if (T == 0ULL || T > L0_CARD_FAST_MAX_CUTS || sr->theta_slot == 0xFFFFFFFFu ||
          sr->mc_w_off == 0xFFFFFFFFu) {
        return false;
      }
      w.push_back(L0C1_OP_MULTICUT_SCREEN);
      w.push_back(c0_f64_to_bits(sr->mu));
      w.push_back(T);
      w.push_back(nf);
      for (u64 t = 0ULL; t < T; ++t) w.push_back(st->emit_mc_weights[(u64)sr->mc_w_off + t]);
      for (u64 fi = 0ULL; fi < nf; ++fi) {
        w.push_back(l0c_encode_scr_op_word(&st->fix_ops[(u64)sr->fix_off + fi]));
      }
      for (u64 t = 0ULL; t < T; ++t) {
        const f64 *th = st->emit_thetas + ((u64)sr->theta_slot + t) * (n + 1ULL);
        for (u64 i = 0ULL; i < n; ++i) w.push_back(c0_f64_to_bits(th[1ULL + i]));
      }
      n_events += 1ULL;
    } else {
      return false;
    }
    cur = sr->next;
  }
  return true;
}

static inline void emit_pool_vec(const std::vector<BwenParPoolEntry> &pool, std::vector<u64> &w,
                                 u64 &n_events) {
  for (const auto &pe : pool) {
    u64 k = static_cast<u64>(pe.supp.size());
    w.push_back(L0C1_OP_SPARSE_BETA);
    w.push_back(k);
    for (u64 r = 0ULL; r < k; ++r) {
      w.push_back((u64)pe.supp[r]);
      w.push_back(c0_f64_to_bits(pe.vals[r]));
    }
    n_events += 1ULL;
  }
}

static inline void emit_obbt_pool_snap_vec(const L0CardState *rst, std::vector<u64> &w,
                                           u64 &n_events) {
  u64 k_cap = rst->k_cap;
  for (u64 m = 0ULL; m < rst->obbt_pool_len; ++m) {
    u64 k = rst->obbt_pool_nnz[m];
    w.push_back(L0C1_OP_SPARSE_BETA);
    w.push_back(k);
    for (u64 r = 0ULL; r < k; ++r) {
      w.push_back((u64)rst->obbt_pool_supp[m * k_cap + r]);
      w.push_back(c0_f64_to_bits(rst->obbt_pool_vals[m * k_cap + r]));
    }
    n_events += 1ULL;
  }
}

static inline bool emit_dfs_body_vec(L0CardState *st,
                                     const std::unordered_map<u32, DeferNodeInfo> &defer_map,
                                     std::vector<u64> &w, u64 &n_events, u64 &max_depth_out,
                                     bool &has_defers_out) {
  const u64 n = st->prob->n;
  const u64 p = st->prob->p;
  const u64 stride = l0c1_align8(p);
  const u64 n_aw = stride >> 3ULL;
  if (st->tree_len == 0ULL) return false;
  std::vector<u32> dfs;
  dfs.reserve(256);
  dfs.push_back(0u);
  u64 max_depth = 1ULL;
  has_defers_out = false;

  while (!dfs.empty()) {
    if (dfs.size() > max_depth) max_depth = static_cast<u64>(dfs.size());
    u32 nid = dfs.back();
    dfs.pop_back();
    if ((u64)nid >= st->tree_len) return false;
    const L0CardEmitMeta *em = &st->emit_meta[nid];

    if (em->scr_head != 0xFFFFFFFFu) {
      if (!emit_scr_chain_vec(st, em->scr_head, w, n_events)) return false;
    }
    if (em->collapse_op == 1u) {
      w.push_back(L0C1_OP_COLLAPSE0);
      n_events += 1ULL;
    } else if (em->collapse_op == 2u) {
      w.push_back(L0C1_OP_COLLAPSE1);
      n_events += 1ULL;
    }

    if (em->kind == L0_PAR_NODE_KIND_DEFERRED) {
      auto dit = defer_map.find(nid);
      if (dit == defer_map.end() || dit->second.shard_id == 0ULL ||
          dit->second.assign.size() != static_cast<size_t>(p)) {
        return false;
      }
      w.push_back(L0C1_OP_FRONTIER_DEFER);
      w.push_back(dit->second.shard_id);
      w.push_back(dit->second.mm);
      size_t base_w = w.size();
      w.resize(base_w + static_cast<size_t>(n_aw), 0ULL);
      std::memcpy(reinterpret_cast<uint8_t *>(w.data() + base_w), dit->second.assign.data(),
                  static_cast<size_t>(p));
      n_events += 1ULL;
      has_defers_out = true;
    } else if (em->kind == L0_NODE_KIND_INFEAS) {
      w.push_back(L0C1_OP_INFEAS);
      n_events += 1ULL;
    } else if (em->kind == L0_NODE_KIND_CLOSED_LEAF) {
      if (em->theta_slot == 0xFFFFFFFFu) return false;
      const f64 *th = st->emit_thetas + (u64)em->theta_slot * (n + 1ULL);
      w.push_back(L0C1_OP_CLOSE_LEAF);
      w.push_back(0ULL);
      for (u64 i = 0ULL; i < n; ++i) w.push_back(c0_f64_to_bits(th[1ULL + i]));
      n_events += 1ULL;
    } else if (em->kind == L0_NODE_KIND_MC_PRUNED ||
               (em->kind == L0_NODE_KIND_OPEN && em->mc_T > 0u)) {
      u64 T = (u64)em->mc_T;
      if (T == 0ULL || T > L0_CARD_FAST_MAX_CUTS || em->theta_slot == 0xFFFFFFFFu ||
          em->mc_w_off == 0xFFFFFFFFu) {
        return false;
      }
      w.push_back(L0C1_OP_MULTICUT_PRUNE);
      w.push_back(c0_f64_to_bits(em->mc_mu));
      w.push_back(T);
      for (u64 t = 0ULL; t < T; ++t) w.push_back(st->emit_mc_weights[(u64)em->mc_w_off + t]);
      for (u64 t = 0ULL; t < T; ++t) {
        const f64 *th = st->emit_thetas + ((u64)em->theta_slot + t) * (n + 1ULL);
        for (u64 i = 0ULL; i < n; ++i) w.push_back(c0_f64_to_bits(th[1ULL + i]));
      }
      n_events += 1ULL;
    } else if (em->kind == L0_NODE_KIND_OPEN || em->kind == L0_NODE_KIND_PRUNED) {
      if (em->theta_slot == 0xFFFFFFFFu) return false;
      const f64 *th = st->emit_thetas + (u64)em->theta_slot * (n + 1ULL);
      w.push_back(L0C1_OP_DUAL_PRUNE);
      w.push_back(c0_f64_to_bits(th[0]));
      for (u64 i = 0ULL; i < n; ++i) w.push_back(c0_f64_to_bits(th[1ULL + i]));
      n_events += 1ULL;
    } else if (em->kind == L0_NODE_KIND_BRANCH_BIN) {
      w.push_back(L0C1_OP_BRANCH);
      w.push_back((u64)em->b_aux0);
      n_events += 1ULL;
      dfs.push_back(em->child1);
      dfs.push_back(em->child0);
      if (dfs.size() > max_depth) max_depth = static_cast<u64>(dfs.size());
    } else if (em->kind == L0_NODE_KIND_BRANCH_SOS1 || em->kind == L0_NODE_KIND_SPLIT_SOS1) {
      u64 k1_tmp = 0ULL;
      l0c_reconstruct_assign(st, nid, &k1_tmp);
      u64 sl_lo = (u64)em->b_aux0;
      u64 sl_hi = sl_lo + (u64)em->b_aux1;
      u8 match_st = (em->kind == L0_NODE_KIND_BRANCH_SOS1) ? (u8)L0_CARD_FAST_UNDEC
                                                           : (u8)(L0_CARD_FAST_MP_BASE + em->mp_g);
      u64 cnt = 0ULL;
      for (u64 k = sl_lo; k < sl_hi; ++k) {
        if (st->cur_assign[st->sos_cols[k]] == match_st) cnt += 1ULL;
      }
      if (cnt == 0ULL) return false;
      w.push_back((em->kind == L0_NODE_KIND_BRANCH_SOS1) ? L0C1_OP_SOS1_BRANCH
                                                         : L0C1_OP_SOS1_SPLIT);
      w.push_back((u64)em->mp_g);
      w.push_back(cnt);
      for (u64 k = sl_lo; k < sl_hi; ++k) {
        u32 cj = st->sos_cols[k];
        if (st->cur_assign[cj] == match_st) w.push_back((u64)cj);
      }
      n_events += 1ULL;
      dfs.push_back(em->child1);
      dfs.push_back(em->child0);
      if (dfs.size() > max_depth) max_depth = static_cast<u64>(dfs.size());
    } else if (em->kind == L0_NODE_KIND_SING_SOS1) {
      w.push_back(L0C1_OP_SOS1_SINGLETON);
      w.push_back((u64)em->mp_g);
      w.push_back((u64)em->b_aux0);
      n_events += 1ULL;
      dfs.push_back(em->child0);
    } else {
      return false;
    }
  }
  if (max_depth > p + 2ULL) max_depth = p + 2ULL;
  max_depth_out = max_depth;
  return true;
}

static inline bool finalize_root_cert(L0CardState *rst, f64 tol_abs,
                                      const std::vector<BwenParPoolEntry> &final_pool,
                                      bool use_obbt,
                                      const std::unordered_map<u32, DeferNodeInfo> &defer_map,
                                      std::vector<uint8_t> &out_bytes) {
  const u64 p = rst->prob->p;
  const bool exact_k = (rst->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  const bool comp_d = ((rst->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                      (rst->comp_id != nullptr) && (rst->n_comps > 0ULL);
  const bool min_eff =
      ((rst->flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL) && (rst->delta_min > 0.0);
  if (final_pool.empty()) return false;

  std::vector<u64> w;
  w.reserve(static_cast<size_t>(256 + 2 * p));
  w.resize(8, 0ULL);
  for (u64 j = 0ULL; j < p; ++j) w.push_back(c0_f64_to_bits(rst->lam0[j]));
  if (comp_d) {
    for (u64 j = 0ULL; j < p; ++j) w.push_back((u64)rst->comp_id[j]);
  }
  u64 n_events = 0ULL;
  if (use_obbt) {
    emit_obbt_pool_snap_vec(rst, w, n_events);
    for (u64 oi = 0ULL; oi < rst->obbt_emit_cnt; ++oi) {
      u64 omode = rst->obbt_emit_mode[oi];
      w.push_back(L0C1_OP_OBBT_TIGHTEN);
      w.push_back(omode);
      w.push_back(c0_f64_to_bits(rst->obbt_emit_mu[oi]));
      if (omode == L0C1_OBBT_DUAL_KKT) {
        u32 tsl = rst->obbt_emit_th_slot[oi];
        if (tsl == 0xFFFFFFFFu || (u64)tsl >= rst->emit_theta_len ||
            rst->obbt_emit_kkt_off == nullptr || rst->obbt_emit_kkt_len == nullptr ||
            rst->emit_kkt_col == nullptr || rst->emit_kkt_tau == nullptr) {
          return false;
        }
        u64 koff = (u64)rst->obbt_emit_kkt_off[oi];
        u64 nk = (u64)rst->obbt_emit_kkt_len[oi];
        if (koff + nk > rst->emit_kkt_len) {
          return false;
        }
        w.push_back(nk);
        const f64 *th = rst->emit_thetas + (u64)tsl * (rst->prob->n + 1ULL);
        for (u64 i = 0ULL; i < rst->prob->n; ++i) w.push_back(c0_f64_to_bits(th[1ULL + i]));
        for (u64 k = 0ULL; k < nk; ++k) {
          w.push_back((u64)rst->emit_kkt_col[koff + k]);
          w.push_back(c0_f64_to_bits(rst->emit_kkt_tau[koff + k]));
        }
      } else if (omode == L0C1_OBBT_DUAL_XJ) {
        u32 tsl = rst->obbt_emit_th_slot[oi];
        if (tsl == 0xFFFFFFFFu || (u64)tsl >= rst->emit_theta_len) {
          return false;
        }
        const f64 *th = rst->emit_thetas + (u64)tsl * (rst->prob->n + 1ULL);
        for (u64 i = 0ULL; i < rst->prob->n; ++i) w.push_back(c0_f64_to_bits(th[1ULL + i]));
      }
      n_events += 1ULL;
    }
  }
  emit_pool_vec(final_pool, w, n_events);
  if (rst->root_scr_head != 0xFFFFFFFFu) {
    if (!emit_scr_chain_vec(rst, rst->root_scr_head, w, n_events)) return false;
  }
  u64 max_depth = 1ULL;
  bool has_defers = false;
  if (!emit_dfs_body_vec(rst, defer_map, w, n_events, max_depth, has_defers)) return false;

  u64 hdr_flags = (exact_k ? L0C1_FLAG_EXACT_K : 0ULL) |
                  (comp_d ? L0C1_FLAG_COMP_DISTINCT : 0ULL) |
                  (min_eff ? L0C1_FLAG_MIN_EFFECT : 0ULL) | (use_obbt ? L0C1_FLAG_OBBT : 0ULL) |
                  (has_defers ? L0C1_FLAG_SHARD_DEFER : 0ULL) | (rst->pool_m << 8ULL) |
                  (max_depth << 16ULL);
  w[0] = L0C1_MAGIC;
  w[1] = L0C1_VERSION;
  w[2] = c0_f64_to_bits(tol_abs);
  w[3] = hdr_flags;
  w[4] = rst->k_cap;
  w[5] = c0_f64_to_bits(min_eff ? rst->delta_min : 0.0);
  w[6] = comp_d ? rst->n_comps : 0ULL;
  w[7] = n_events;

  out_bytes.resize(w.size() * 8ULL);
  std::memcpy(out_bytes.data(), w.data(), out_bytes.size());
  return true;
}

static inline bool finalize_shard_cert(const L0CardState *rst, f64 tol_abs,
                                       const std::vector<u64> &prefix_words, u64 prefix_events,
                                       bool use_obbt, const ShardEmitPiece &piece,
                                       std::vector<uint8_t> &out_bytes) {
  const u64 p = rst->prob->p;
  const u64 stride = l0c1_align8(p);
  const u64 n_aw = stride >> 3ULL;
  const bool exact_k = (rst->flags & L0_CARD_FAST_FLAG_EXACT_K) != 0ULL;
  const bool comp_d = ((rst->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) &&
                      (rst->comp_id != nullptr) && (rst->n_comps > 0ULL);
  const bool min_eff =
      ((rst->flags & L0_CARD_FAST_FLAG_MIN_EFFECT) != 0ULL) && (rst->delta_min > 0.0);
  if (piece.init_assign.size() != static_cast<size_t>(p)) return false;

  std::vector<u64> w;
  w.reserve(8 + static_cast<size_t>(p + (comp_d ? p : 0ULL) + 1ULL + n_aw) + prefix_words.size() +
            piece.body_words.size());
  w.resize(8, 0ULL);
  for (u64 j = 0ULL; j < p; ++j) w.push_back(c0_f64_to_bits(rst->lam0[j]));
  if (comp_d) {
    for (u64 j = 0ULL; j < p; ++j) w.push_back((u64)rst->comp_id[j]);
  }
  w.push_back(piece.init_mm);
  size_t ab_w = w.size();
  w.resize(ab_w + static_cast<size_t>(n_aw), 0ULL);
  std::memcpy(reinterpret_cast<uint8_t *>(w.data() + ab_w), piece.init_assign.data(),
              static_cast<size_t>(p));
  w.insert(w.end(), prefix_words.begin(), prefix_words.end());
  w.insert(w.end(), piece.body_words.begin(), piece.body_words.end());

  u64 hdr_flags = (exact_k ? L0C1_FLAG_EXACT_K : 0ULL) |
                  (comp_d ? L0C1_FLAG_COMP_DISTINCT : 0ULL) |
                  (min_eff ? L0C1_FLAG_MIN_EFFECT : 0ULL) | (use_obbt ? L0C1_FLAG_OBBT : 0ULL) |
                  (piece.has_defers ? L0C1_FLAG_SHARD_DEFER : 0ULL) | L0C1_FLAG_SHARD_INIT |
                  (rst->pool_m << 8ULL) | (piece.max_depth << 16ULL);
  w[0] = L0C1_MAGIC;
  w[1] = L0C1_VERSION;
  w[2] = c0_f64_to_bits(tol_abs);
  w[3] = hdr_flags;
  w[4] = rst->k_cap;
  w[5] = c0_f64_to_bits(min_eff ? rst->delta_min : 0.0);
  w[6] = comp_d ? rst->n_comps : 0ULL;
  w[7] = prefix_events + piece.body_events;

  out_bytes.resize(w.size() * 8ULL);
  std::memcpy(out_bytes.data(), w.data(), out_bytes.size());
  return true;
}

struct WorkerScratch {
  BwenProb prob{};
  L0CardState st{};
  std::vector<f64> pool_P_hi, pool_vals, beta_best, lru_G_mat;
  std::vector<u64> pool_nnz, slot_stamp, mc_w_int, emit_mc_weights;
  std::vector<u32> pool_supp, slot_col, pc_cnt0, pc_cnt1, persp_cands;
  std::vector<i32> col_to_slot;
  std::vector<f64> work_2n, r_buf, r_prev, theta_buf;
  std::vector<f64> beta_cand, beta_tmp, beta_unc, xtr, g_scores, cl_g;
  std::vector<f64> dot_lo, dot_hi, tau_pos, tau_neg, slope_pos, slope_neg, pc_sum0, pc_sum1;
  std::vector<u8> root_assign, cur_assign, in_ws, in_act, vis_flag;
  std::vector<u32> ws_idx, qp_act, qp_in, sb_cands, mp_cnt, tmp4_idx;
  std::vector<u32> cand_supp, cand_supp2, pool_supp_tmp, best_supp, beam_supp, next_beam_supp;
  std::vector<f64> ws_bw, ws_grad, qp_rhs, qp_sol, qp_cur, sb_scores, sb_grad0, tmp4;
  std::vector<f64> G_ws, chol_L, top_heap, mp_max, cand_vals, cand_vals2, pool_vals_tmp, beam_obj;
  std::vector<L0CardTreeNode> tree_nodes;
  std::vector<f64> heap_lb;
  std::vector<u32> heap_nid;
  std::vector<L0CardFixOp> fix_ops;
  std::vector<f64> mc_thetas, mc_c_hi, mc_bar_c, mc_fit_lo, mc_w, mc_best_w, mc_grad_w;
  std::vector<u32> mc_cands, mc_cl_best, mc_oa_supp, mc_oa_len;
  std::vector<L0CardEmitMeta> emit_meta;
  std::vector<f64> emit_thetas;
  std::vector<L0CardEmitScr> emit_scrs;

  void init(const L0CardState *rst, const double *worker_X, uint32_t W, bool emit_on) {
    const u64 n = rst->prob->n, p = rst->prob->p, k_cap = rst->k_cap, pool_m = rst->pool_m;
    const u64 ps = bwen_align8(p);
    prob = *rst->prob;
    if (worker_X != nullptr) prob.X = worker_X;
    st = *rst;
    st.prob = &prob;
    st.prob_mut = &prob;

    beta_best.assign(p, 0.0);
    pool_P_hi.assign(pool_m, iv_pinf());
    pool_nnz.assign(pool_m, 0ULL);
    pool_supp.assign(pool_m * k_cap, 0u);
    pool_vals.assign(pool_m * k_cap, 0.0);
    st.beta_best = beta_best.data();
    st.pool_P_hi = pool_P_hi.data();
    st.pool_nnz = pool_nnz.data();
    st.pool_supp = pool_supp.data();
    st.pool_vals = pool_vals.data();

    if (rst->full_gram == 0ULL && rst->res_mode == 0ULL) {
      u64 cap = (W > 8u) ? 128ULL : L0_CARD_FAST_CACHE_COLS;
      st.cache_cap = cap;
      st.cache_used = 0ULL;
      st.cache_clock = 0ULL;
      lru_G_mat.assign(cap * p, 0.0);
      slot_col.assign(cap, 0xFFFFFFFFu);
      slot_stamp.assign(cap, 0ULL);
      col_to_slot.assign(p, -1);
      st.G_mat = lru_G_mat.data();
      st.G_err = nullptr;
      st.slot_col = slot_col.data();
      st.slot_stamp = slot_stamp.data();
      st.col_to_slot = col_to_slot.data();
    }

    work_2n.assign(2ULL * n, 0.0);
    r_buf.assign(n, 0.0);
    r_prev.assign(n, 0.0);
    theta_buf.assign(n, 0.0);
    beta_cand.assign(p, 0.0);
    beta_tmp.assign(p, 0.0);
    beta_unc.assign(p, 0.0);
    xtr.assign(p, 0.0);
    g_scores.assign(p, 0.0);
    cl_g.assign(p, 0.0);
    dot_lo.assign(p, 0.0);
    dot_hi.assign(p, 0.0);
    tau_pos.assign(p, 0.0);
    tau_neg.assign(p, 0.0);
    slope_pos.assign(p, 0.0);
    slope_neg.assign(p, 0.0);
    pc_sum0.assign(rst->pc_sum0, rst->pc_sum0 + p);
    pc_sum1.assign(rst->pc_sum1, rst->pc_sum1 + p);
    pc_cnt0.assign(rst->pc_cnt0, rst->pc_cnt0 + p);
    pc_cnt1.assign(rst->pc_cnt1, rst->pc_cnt1 + p);
    persp_cands.assign(2ULL * p, 0u);
    root_assign.assign(ps, L0_CARD_FAST_UNDEC);
    cur_assign.assign(ps, L0_CARD_FAST_UNDEC);
    in_ws.assign(ps, 0u);
    in_act.assign(ps, 0u);
    vis_flag.assign(ps, 0u);

    st.work_2n = work_2n.data(); st.r_buf = r_buf.data(); st.r_prev = r_prev.data();
    st.theta_buf = theta_buf.data(); st.beta_cand = beta_cand.data();
    st.beta_tmp = beta_tmp.data(); st.beta_unc = beta_unc.data(); st.xtr = xtr.data();
    st.g_scores = g_scores.data(); st.cl_g = cl_g.data(); st.dot_lo = dot_lo.data();
    st.dot_hi = dot_hi.data(); st.tau_pos = tau_pos.data(); st.tau_neg = tau_neg.data();
    st.slope_pos = slope_pos.data(); st.slope_neg = slope_neg.data();
    st.pc_sum0 = pc_sum0.data(); st.pc_sum1 = pc_sum1.data();
    st.pc_cnt0 = pc_cnt0.data(); st.pc_cnt1 = pc_cnt1.data();
    st.persp_cands = persp_cands.data(); st.root_assign = root_assign.data();
    st.cur_assign = cur_assign.data(); st.in_ws = in_ws.data();
    st.in_act = in_act.data(); st.vis_flag = vis_flag.data();

    ws_idx.assign(L0_CARD_FAST_MAX_WS, 0u); ws_bw.assign(L0_CARD_FAST_MAX_WS, 0.0);
    ws_grad.assign(L0_CARD_FAST_MAX_WS, 0.0); qp_rhs.assign(L0_CARD_FAST_MAX_WS, 0.0);
    qp_sol.assign(L0_CARD_FAST_MAX_WS, 0.0); qp_cur.assign(L0_CARD_FAST_MAX_WS, 0.0);
    qp_act.assign(L0_CARD_FAST_MAX_WS, 0u); qp_in.assign(L0_CARD_FAST_MAX_WS, 0u);
    sb_cands.assign(L0_CARD_FAST_MAX_WS, 0u); sb_scores.assign(L0_CARD_FAST_MAX_WS, 0.0);
    sb_grad0.assign(L0_CARD_FAST_MAX_WS, 0.0); tmp4.assign(4ULL * L0_CARD_FAST_MAX_WS, 0.0);
    G_ws.assign(L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS, 0.0);
    chol_L.assign(L0_CARD_FAST_MAX_WS * L0_CARD_FAST_MAX_WS, 0.0);
    top_heap.assign(L0_CARD_FAST_MAX_K + 4ULL, 0.0); mp_max.assign(64ULL, 0.0);
    mp_cnt.assign(64ULL, 0u); tmp4_idx.assign(8ULL, 0u);
    cand_supp.assign(L0_CARD_FAST_MAX_K + 2ULL, 0u);
    cand_vals.assign(L0_CARD_FAST_MAX_K + 2ULL, 0.0);
    cand_supp2.assign(L0_CARD_FAST_MAX_K + 2ULL, 0u);
    cand_vals2.assign(L0_CARD_FAST_MAX_K + 2ULL, 0.0);
    pool_supp_tmp.assign(L0_CARD_FAST_MAX_K + 2ULL, 0u);
    pool_vals_tmp.assign(L0_CARD_FAST_MAX_K + 2ULL, 0.0);
    best_supp.assign(L0_CARD_FAST_MAX_K + 2ULL, 0u);
    beam_supp.assign(4ULL * (L0_CARD_FAST_MAX_K + 2ULL), 0u);
    next_beam_supp.assign(4ULL * (L0_CARD_FAST_MAX_K + 2ULL), 0u);
    beam_obj.assign(8ULL * (L0_CARD_FAST_MAX_K + 2ULL), 0.0);

    st.ws_idx = ws_idx.data(); st.ws_bw = ws_bw.data(); st.ws_grad = ws_grad.data();
    st.qp_rhs = qp_rhs.data(); st.qp_sol = qp_sol.data(); st.qp_cur = qp_cur.data();
    st.qp_act = qp_act.data(); st.qp_in = qp_in.data(); st.sb_cands = sb_cands.data();
    st.sb_scores = sb_scores.data(); st.sb_grad0 = sb_grad0.data(); st.tmp4 = tmp4.data();
    st.G_ws = G_ws.data(); st.chol_L = chol_L.data(); st.top_heap = top_heap.data();
    st.mp_max = mp_max.data(); st.mp_cnt = mp_cnt.data(); st.tmp4_idx = tmp4_idx.data();
    st.cand_supp = cand_supp.data(); st.cand_vals = cand_vals.data();
    st.cand_supp2 = cand_supp2.data(); st.cand_vals2 = cand_vals2.data();
    st.pool_supp_tmp = pool_supp_tmp.data(); st.pool_vals_tmp = pool_vals_tmp.data();
    st.best_supp = best_supp.data(); st.beam_supp = beam_supp.data();
    st.next_beam_supp = next_beam_supp.data(); st.beam_obj = beam_obj.data();

    const u64 w_tree_cap = 4096ULL;
    const u64 w_fix_cap = std::max<u64>(65536ULL, 8ULL * p);
    tree_nodes.resize(w_tree_cap); heap_lb.resize(w_tree_cap);
    heap_nid.resize(w_tree_cap); fix_ops.resize(w_fix_cap);
    st.tree_cap = w_tree_cap; st.tree_nodes = tree_nodes.data();
    st.heap_lb = heap_lb.data(); st.heap_nid = heap_nid.data();
    st.fix_cap = w_fix_cap; st.fix_ops = fix_ops.data();

    mc_thetas.assign(L0_CARD_FAST_MAX_CUTS * n, 0.0);
    mc_c_hi.assign(L0_CARD_FAST_MAX_CUTS * p, 0.0);
    mc_bar_c.assign(p, 0.0); mc_fit_lo.assign(L0_CARD_FAST_MAX_CUTS, 0.0);
    mc_w.assign(L0_CARD_FAST_MAX_CUTS, 0.0); mc_best_w.assign(L0_CARD_FAST_MAX_CUTS, 0.0);
    mc_grad_w.assign(L0_CARD_FAST_MAX_CUTS, 0.0); mc_w_int.assign(L0_CARD_FAST_MAX_CUTS, 0ULL);
    mc_cands.assign(p, 0u); mc_cl_best.assign(p, 0u);
    mc_oa_supp.assign(L0_CARD_FAST_MAX_CUTS * (L0_CARD_FAST_MAX_K + 2ULL), 0u);
    mc_oa_len.assign(L0_CARD_FAST_MAX_CUTS, 0u);
    st.mc_thetas = mc_thetas.data(); st.mc_c_hi = mc_c_hi.data(); st.mc_bar_c = mc_bar_c.data();
    st.mc_fit_lo = mc_fit_lo.data(); st.mc_w = mc_w.data(); st.mc_best_w = mc_best_w.data();
    st.mc_grad_w = mc_grad_w.data(); st.mc_w_int = mc_w_int.data();
    st.mc_cands = mc_cands.data(); st.mc_cl_best = mc_cl_best.data();
    st.mc_oa_supp = mc_oa_supp.data(); st.mc_oa_len = mc_oa_len.data();

    if (emit_on) {
      const u64 th_cap = std::min<u64>(
          4096ULL, std::max<u64>(128ULL, (4ULL * 1024ULL * 1024ULL) / ((n + 1ULL) * 8ULL)));
      const u64 scr_cap = 2048ULL, mcw_cap = 2048ULL;
      emit_meta.resize(w_tree_cap); emit_thetas.resize(th_cap * (n + 1ULL));
      emit_scrs.resize(scr_cap); emit_mc_weights.resize(mcw_cap);
      st.emit_enabled = 1ULL; st.emit_meta = emit_meta.data();
      st.emit_thetas = emit_thetas.data(); st.emit_theta_cap = th_cap;
      st.emit_scrs = emit_scrs.data(); st.emit_scr_cap = scr_cap;
      st.emit_mc_weights = emit_mc_weights.data(); st.emit_mc_w_cap = mcw_cap;
    } else {
      st.emit_enabled = 0ULL;
    }
    st.emit_dfs_stack = nullptr; st.emit_dfs_cap = 0ULL;
    st.l0c1_out_ptr = nullptr; st.l0c1_out_cap = 0ULL;
    st.r_prev_valid = 0ULL; st.dot_cache_valid = 0ULL;
  }
};

} /* namespace bwen_par_detail */

/* ============================================================================
 * Main Multi-Core Stage-1 Parallel BnB Solver Entrypoint
 * ============================================================================ */
static inline uint64_t bwen_l0_card_par_solve(const uint8_t *prob_buf, uint64_t plen,
                                              const uint8_t *cfg_buf, uint64_t clen,
                                              const BwenParL0Config &par_cfg,
                                              BwenParL0Result &out,
                                              const BwenParXReplicas *prebuilt_replicas = nullptr) {
  auto t_all0 = std::chrono::steady_clock::now();
  out = BwenParL0Result{};
  out.err_code = BWEN_ERR_BAD_PROB;

  if (prob_buf == nullptr || cfg_buf == nullptr || plen < BWEN_WIRE_HDR_BYTES ||
      clen < L0_CARD_FAST_CFG_HDR || (((uint64_t)prob_buf | plen) & 7ULL) != 0ULL ||
      (((uint64_t)cfg_buf | clen) & 7ULL) != 0ULL) {
    return 0ULL;
  }

  const u64 n = bwen_rd_u64(prob_buf, 16ULL);
  const u64 p = bwen_rd_u64(prob_buf, 24ULL);
  const u64 k_cap = bwen_rd_u64(cfg_buf, 24ULL);
  const u64 pool_m = bwen_rd_u64(cfg_buf, 32ULL);
  const u64 base_wb = bwen_l0_card_fast_work_bytes(n, p, k_cap, pool_m);
  if (base_wb == 0ULL) return 0ULL;

  const uint32_t W =
      std::min<uint32_t>(std::max<uint32_t>(1u, par_cfg.num_workers), L0_PAR_MAX_WORKERS);
  const bool emit_on = par_cfg.enable_emit;
  u64 S_target = par_cfg.frontier_target;
  if (S_target == 0ULL) {
    S_target = (W == 1u && !par_cfg.force_frontier_1t)
                   ? 0ULL
                   : std::min<u64>(std::max<u64>(8ULL * (u64)W, 32ULL), 512ULL);
  }
  const bool may_shard = (S_target > 0ULL);

  const u64 root_emit_extra =
      emit_on ? (may_shard ? (64ULL * 1024ULL * 1024ULL) : (128ULL * 1024ULL * 1024ULL)) : 0ULL;
  std::vector<uint8_t> root_work(static_cast<size_t>(base_wb + root_emit_extra + 64ULL), 0u);
  L0CardState *rst = l0c_prepare_call(prob_buf, plen, cfg_buf, clen, root_work.data(), pool_m);
  if (rst == nullptr) {
    out.err_code = bwen_rd_u64(root_work.data(), 32ULL);
    return 0ULL;
  }
  if (par_cfg.enable_rins) rst->flags |= L0_CARD_FAST_FLAG_RINS;
  else rst->flags &= ~L0_CARD_FAST_FLAG_RINS;
  /* When sharding may happen, defer OBBT to primal-sphere mode (mode 1) so every SHARD_INIT
   * shard replays the exact same verified OP_OBBT_TIGHTEN(PRIMAL_XJ, 0) as T_root! */
  if (par_cfg.enable_obbt && !may_shard) rst->flags |= L0_CARD_FAST_FLAG_OBBT;
  else rst->flags &= ~(L0_CARD_FAST_FLAG_OBBT | L0_CARD_FAST_FLAG_KKT_OBBT);
  if (emit_on) {
    rst->flags |= L0_CARD_FAST_FLAG_EMIT_L0C1;
    l0c_attach_emit_arena(rst, root_work.data() + base_wb, root_emit_extra);
  } else {
    rst->flags &= ~L0_CARD_FAST_FLAG_EMIT_L0C1;
    rst->emit_enabled = 0ULL;
  }

  BwenParXReplicas local_replicas;
  const BwenParXReplicas *x_reps = prebuilt_replicas;
  if (par_cfg.numa_replicate_X && x_reps == nullptr && W > 1u) {
    if (local_replicas.init(rst->prob->X, n, p)) x_reps = &local_replicas;
  }

  /* ---- PHASE 0 (1T): Root Prep ---- */
  auto t_rp0 = std::chrono::steady_clock::now();
  const bool comp_d =
      ((rst->flags & L0_CARD_FAST_FLAG_COMP_DISTINCT) != 0ULL) && (rst->comp_id != nullptr);
  const bool use_sos1 =
      ((rst->flags & L0_CARD_FAST_FLAG_NO_SOS1) == 0ULL) && (rst->has_sos_multi != 0ULL);
  rst->nodes_explored = 1ULL;
  rst->timed_out = 0ULL;
  rst->cert.certified = 0ULL;
  rst->tree_len = 0ULL;
  rst->heap_len = 0ULL;
  rst->fix_len = 0ULL;
  rst->max_gap_hi = iv_pinf();
  rst->emit_theta_len = 0ULL;
  rst->emit_scr_len = 0ULL;
  rst->emit_mc_w_len = 0ULL;
  rst->emit_kkt_len = 0ULL;

  f64 root_mu = l0c_init_root(rst);

  /* Optional primal-sphere #4 Nonneg OBBT in sharded mode (compatible with SHARD_INIT!) */
  if (may_shard && par_cfg.enable_obbt && rst->ev_pruned == 0ULL && rst->timed_out == 0ULL &&
      rst->root_scr_head == 0xFFFFFFFFu) {
    rst->flags |= L0_CARD_FAST_FLAG_OBBT;
    l0c_obbt_init(rst);
    (void)l0c_obbt_round(rst, false, nullptr, iv_ninf(), 0.0);
  }

  const bool use_obbt = (rst->obbt_emit_cnt > 0ULL);
  out.rins_improvements = rst->rins_improvements;
  out.obbt_tightened_cnt = rst->obbt_tightened_cnt;
  out.root_D_lo = rst->root_D_lo_stat;
  out.root_psurv = rst->root_psurv_stat;
  out.root_prep_ms = bwen_par_detail::now_ms_since(t_rp0);

  auto finalize_pool_out = [&](const std::vector<BwenParPoolEntry> &entries) {
    out.pool = entries;
    out.pool_len = static_cast<u64>(entries.size());
    out.beta_best.assign(p, 0.0);
    if (!entries.empty()) {
      for (size_t i = 0; i < entries[0].supp.size(); ++i) {
        out.beta_best[entries[0].supp[i]] = entries[0].vals[i];
      }
      out.best_P_hi = entries[0].P_hi;
      out.cutoff_P_hi = (entries.size() == pool_m) ? entries.back().P_hi : entries[0].P_hi;
    }
  };

  /* Case A: Solved directly at root (S = 0) */
  if (rst->ev_pruned != 0ULL) {
    f64 ref_p = (rst->pool_len == rst->pool_m) ? rst->cutoff_P_hi : rst->best_P_hi;
    f64 tol_r = l0c_tol_eff(rst, ref_p);
    f64 gap_hi = f64_sub_hi(ref_p, rst->min_D_lo);
    bwen_par_detail::GlobalTopMPool tmp_gp;
    tmp_gp.init_from_root(rst);
    finalize_pool_out(tmp_gp.entries);
    out.total_nodes = rst->nodes_explored;
    out.root_nodes = rst->nodes_explored;
    out.min_D_lo = rst->min_D_lo;
    if (rst->timed_out == 0ULL && rst->pool_len > 0ULL && iv_is_finite(ref_p) &&
        iv_is_finite(rst->best_P_hi) && iv_is_finite(rst->min_D_lo) &&
        rst->min_D_lo <= rst->best_P_hi && rst->min_D_lo <= rst->cutoff_P_hi &&
        iv_is_finite(gap_hi) && gap_hi <= tol_r) {
      f64 bg = f64_sub_hi(rst->best_P_hi, rst->min_D_lo);
      out.max_gap_hi = (iv_is_finite(bg) && bg > 0.0) ? bg : 0.0;
      out.certified = 1ULL;
      out.err_code = BWEN_OK;
      if (emit_on) {
        u8 rk = (rst->ev_pruned == 3ULL)
                    ? L0_NODE_KIND_MC_PRUNED
                    : ((rst->ev_pruned == 2ULL) ? L0_NODE_KIND_CLOSED_LEAF : L0_NODE_KIND_PRUNED);
        u8 rcop = (rk != L0_NODE_KIND_MC_PRUNED && rst->ev_k1_out == k_cap &&
                   rst->root_must_mask == 0ULL)
                      ? 1u
                      : 0u;
        u32 pidx = (rst->ev_pool_hit < rst->pool_len) ? (u32)rst->ev_pool_hit : 0u;
        (void)l0c_emit_record_leaf(rst, 0xFFFFFFFFu, rk, rcop, pidx, rst->cert_mu);
        std::unordered_map<u32, bwen_par_detail::DeferNodeInfo> empty_def;
        if (!bwen_par_detail::finalize_root_cert(rst, tol_r, tmp_gp.entries, use_obbt, empty_def,
                                                 out.forest.root_cert)) {
          out.certified = 0ULL;
          out.err_code = BWEN_ERR_BAD_BUF;
        } else {
          out.forest.claimed_cutoff_P_hi = ref_p;
          out.forest.has_claimed_cutoff = true;
        }
      }
      out.total_solve_ms = bwen_par_detail::now_ms_since(t_all0);
      return out.certified;
    }
    out.max_gap_hi = iv_is_finite(gap_hi) ? std::max(0.0, gap_hi) : iv_pinf();
    out.err_code = BWEN_ERR_GAP_ABOVE_TOL;
    out.total_solve_ms = bwen_par_detail::now_ms_since(t_all0);
    return 0ULL;
  }

  if (rst->ev_bvar >= p) {
    out.err_code = BWEN_ERR_GAP_ABOVE_TOL;
    out.total_solve_ms = bwen_par_detail::now_ms_since(t_all0);
    return 0ULL;
  }

  L0CardTreeNode *rn = &rst->tree_nodes[0];
  rn->D_lo = iv_is_finite(rst->ev_D_lo) ? rst->ev_D_lo : iv_ninf();
  rn->mu_hint = root_mu; rn->must_mask = rst->root_must_mask; rn->parent = 0xFFFFFFFFu;
  rn->bvar = 0xFFFFFFFFu; rn->next_bvar = (u32)rst->ev_bvar;
  rn->fix_off = 0u; rn->fix_len = 0u; rn->mp_lo = 0u; rn->mp_len = 0u;
  rn->depth = 0u; rn->bval = 0u; rn->k1 = (u8)rst->ev_k1_out;
  rn->bkind = 0u; rn->mp_g = 0u; rn->pad0 = 0u;
  rst->tree_len = 1ULL;
  l0c_emit_init_meta(rst, 0u);
  if (rst->emit_enabled != 0ULL) {
    if (rst->ev_mc_T > 0ULL && rst->ev_mc_th_slot != 0xFFFFFFFFu) {
      rst->emit_meta[0].theta_slot = rst->ev_mc_th_slot;
      rst->emit_meta[0].mc_w_off = rst->ev_mc_w_off;
      rst->emit_meta[0].mc_T = (u8)rst->ev_mc_T;
      rst->emit_meta[0].mc_mu = rst->ev_mc_mu;
    } else {
      rst->emit_meta[0].theta_slot = l0c_emit_save_theta(rst, rst->cert_mu, rst->theta_buf);
    }
  }
  (void)l0c_heap_push(rst, rn->D_lo, 0u);
  f64 root_global_lb = rn->D_lo;
  for (u64 j = 0ULL; j < p; ++j) {
    rst->cur_assign[j] = rst->root_assign[j];
    rst->beta_cand[j] = 0.0;
  }

  /* ---- PHASE 1 (1T): Amdahl-Safe Best-First Frontier Split ---- */
  auto t_fs0 = std::chrono::steady_clock::now();
  const u64 root_max_expand =
      (S_target > 0ULL) ? std::max<u64>(6ULL * S_target, 512ULL) : rst->max_nodes;
  const double root_split_time_cap_ms =
      (S_target > 0ULL)
          ? ((rst->max_time_us > 0ULL)
                 ? std::max(15.0, std::min(60.0, 0.04 * static_cast<double>(rst->max_time_us) *
                                                     1e-3))
                 : 60.0)
          : 1e18;

  bool root_hit_limit = false;
  while (rst->heap_len > 0ULL) {
    if (S_target > 0ULL) {
      if (rst->heap_len >= S_target || rst->nodes_explored >= root_max_expand) break;
      if (rst->heap_len >= 4ULL &&
          bwen_par_detail::now_ms_since(t_fs0) >= root_split_time_cap_ms) {
        break;
      }
    }
    if (rst->nodes_explored >= rst->max_nodes || l0c_time_exceeded(rst) != 0ULL) {
      rst->timed_out = 1ULL;
      root_hit_limit = true;
      break;
    }
    f64 pop_lb = iv_ninf();
    u32 nid = l0c_heap_pop(rst, &pop_lb);
    if (pop_lb > root_global_lb) root_global_lb = pop_lb;
    if (rst->pool_len == rst->pool_m) {
      f64 tol_eff = l0c_tol_eff(rst, rst->cutoff_P_hi);
      f64 rem_gap = f64_sub_hi(rst->cutoff_P_hi, root_global_lb);
      if (iv_is_finite(rem_gap) && rem_gap <= tol_eff) {
        if (iv_is_finite(root_global_lb) && root_global_lb < rst->min_leaf_D_lo) {
          rst->min_leaf_D_lo = root_global_lb;
        }
        if (iv_is_finite(root_global_lb) && root_global_lb < rst->min_prune_D_lo) {
          rst->min_prune_D_lo = root_global_lb;
        }
        rst->heap_len = 0ULL;
        break;
      }
      f64 pop_gap = f64_sub_hi(rst->cutoff_P_hi, pop_lb);
      if (iv_is_finite(pop_gap) && pop_gap <= tol_eff) {
        if (pop_lb < rst->min_leaf_D_lo) rst->min_leaf_D_lo = pop_lb;
        if (pop_lb < rst->min_prune_D_lo) rst->min_prune_D_lo = pop_lb;
        continue;
      }
    }
    uint64_t added = 0ULL;
    if (!bwen_par_detail::expand_one_node(rst, nid, pop_lb, comp_d, use_sos1, added,
                                          root_hit_limit)) {
      break;
    }
  }
  out.frontier_split_ms = bwen_par_detail::now_ms_since(t_fs0);
  out.root_nodes = rst->nodes_explored;

  /* Case B: Solved completely in Phase 1 (or 1T unsplit mode / timeout before split) */
  if (rst->heap_len == 0ULL || root_hit_limit || rst->timed_out != 0ULL) {
    bwen_par_detail::GlobalTopMPool tmp_gp;
    tmp_gp.init_from_root(rst);
    finalize_pool_out(tmp_gp.entries);
    out.total_nodes = rst->nodes_explored;
    if (!root_hit_limit && rst->timed_out == 0ULL && rst->heap_len == 0ULL &&
        rst->pool_len > 0ULL && iv_is_finite(rst->best_P_hi) &&
        iv_is_finite(rst->min_leaf_D_lo) && rst->min_leaf_D_lo <= rst->best_P_hi &&
        rst->min_leaf_D_lo <= rst->cutoff_P_hi) {
      bool prune_ok = true;
      f64 tol_cert = l0c_tol_eff(rst, rst->best_P_hi);
      if (rst->pool_len == rst->pool_m && iv_is_finite(rst->min_prune_D_lo)) {
        f64 tol_c = l0c_tol_eff(rst, rst->cutoff_P_hi);
        if (tol_c > tol_cert) tol_cert = tol_c;
        f64 gap_c = f64_sub_hi(rst->cutoff_P_hi, rst->min_prune_D_lo);
        prune_ok = iv_is_finite(rst->cutoff_P_hi) && iv_is_finite(gap_c) && (gap_c <= tol_c);
      } else if (rst->pool_len < rst->pool_m && iv_is_finite(rst->min_prune_D_lo)) {
        prune_ok = false;
      }
      f64 tol_fin = l0c_tol_eff(rst, rst->best_P_hi);
      f64 gap_hi = f64_sub_hi(rst->best_P_hi, rst->min_leaf_D_lo);
      if (prune_ok && iv_is_finite(gap_hi) && gap_hi <= tol_fin) {
        out.min_D_lo = rst->min_leaf_D_lo;
        out.max_gap_hi = (gap_hi > 0.0) ? gap_hi : 0.0;
        out.certified = 1ULL;
        out.err_code = BWEN_OK;
        if (emit_on) {
          auto t_cf0 = std::chrono::steady_clock::now();
          std::unordered_map<u32, bwen_par_detail::DeferNodeInfo> empty_def;
          if (!bwen_par_detail::finalize_root_cert(rst, tol_cert, tmp_gp.entries, use_obbt,
                                                   empty_def, out.forest.root_cert)) {
            out.certified = 0ULL;
            out.err_code = BWEN_ERR_BAD_BUF;
          } else {
            out.forest.claimed_cutoff_P_hi =
                (rst->pool_len == rst->pool_m) ? rst->cutoff_P_hi : rst->best_P_hi;
            out.forest.has_claimed_cutoff = true;
          }
          out.cert_finalize_ms = bwen_par_detail::now_ms_since(t_cf0);
        }
        out.total_solve_ms = bwen_par_detail::now_ms_since(t_all0);
        return out.certified;
      }
    }
    f64 cur_lb = root_global_lb;
    if (iv_is_finite(rst->min_leaf_D_lo) &&
        (!iv_is_finite(cur_lb) || rst->min_leaf_D_lo < cur_lb)) {
      cur_lb = rst->min_leaf_D_lo;
    }
    out.min_D_lo = (iv_is_finite(cur_lb) && cur_lb > rst->min_D_lo) ? cur_lb : rst->min_D_lo;
    f64 gh = f64_sub_hi(rst->best_P_hi, out.min_D_lo);
    out.max_gap_hi = iv_is_finite(gh) ? std::max(0.0, gh) : iv_pinf();
    out.certified = 0ULL;
    out.err_code = BWEN_ERR_GAP_ABOVE_TOL;
    out.total_solve_ms = bwen_par_detail::now_ms_since(t_all0);
    return 0ULL;
  }

  /* ---- PHASE 2 (W threads): Dynamic Best-First Work-Stealing + Straggler Re-Split ---- */
  auto t_par0 = std::chrono::steady_clock::now();
  bwen_par_detail::SharedBnbContext ctx;
  ctx.gpool.init_from_root(rst);
  ctx.total_nodes.store(rst->nodes_explored, std::memory_order_relaxed);
  ctx.min_leaf_D_lo = rst->min_leaf_D_lo;
  ctx.min_prune_D_lo = rst->min_prune_D_lo;

  std::unordered_map<u32, bwen_par_detail::DeferNodeInfo> root_defer_map;
  const u64 S_init = rst->heap_len;
  out.initial_shards = S_init;
  for (u64 hi = 0ULL; hi < S_init; ++hi) {
    u32 nid = rst->heap_nid[hi];
    uint64_t sid = ctx.next_shard_id.fetch_add(1ULL, std::memory_order_relaxed);
    ctx.push_task_locked(bwen_par_detail::make_frontier_task(rst, nid, sid, root_defer_map));
  }
  rst->heap_len = 0ULL;

  const uint64_t node_split_thr = std::max<uint64_t>(2ULL, par_cfg.node_split_thr);
  const uint64_t max_nodes_lim = rst->max_nodes;
  const auto topo = (x_reps != nullptr) ? x_reps->topo : bwen_par_detail::NumaTopology::detect();
  std::vector<double> worker_ms(W, 0.0);

  auto worker_fn = [&](uint32_t tid) {
    if (par_cfg.pin_threads && W > 1u) bwen_par_detail::pin_thread_cpu(topo.worker_cpu(tid, W));
    auto wt0 = std::chrono::steady_clock::now();

    const double *wX = nullptr;
    if (x_reps != nullptr && x_reps->num_nodes > 0u) {
      uint32_t nd = topo.worker_node(tid, W) % x_reps->num_nodes;
      wX = x_reps->node_X[nd];
    }

    bwen_par_detail::WorkerScratch ws;
    ws.init(rst, wX, W, emit_on);
    L0CardState *wst = &ws.st;
    uint64_t local_pool_ver = 0ULL;
    ctx.gpool.sync_state_if_stale(wst, local_pool_ver);
    std::vector<f64> prev_pHi(pool_m, iv_pinf());

    while (true) {
      bwen_par_detail::FrontierTask task;
      {
        std::unique_lock<std::mutex> lk(ctx.q_mu);
        ctx.idle_workers.fetch_add(1ULL, std::memory_order_relaxed);
        ctx.q_cv.wait(lk, [&]() {
          return ctx.stop_flag.load(std::memory_order_acquire) || !ctx.pq.empty() ||
                 ctx.in_flight == 0ULL;
        });
        ctx.idle_workers.fetch_sub(1ULL, std::memory_order_relaxed);
        if (ctx.stop_flag.load(std::memory_order_acquire) ||
            (ctx.pq.empty() && ctx.in_flight == 0ULL)) {
          break;
        }
        task = std::move(const_cast<bwen_par_detail::FrontierTask &>(ctx.pq.top()));
        ctx.pq.pop();
        ctx.queue_size.store(static_cast<uint64_t>(ctx.pq.size()), std::memory_order_relaxed);
        ctx.in_flight += 1ULL;
      }

      std::memcpy(wst->root_assign, task.assign.data(), static_cast<size_t>(p));
      std::memcpy(wst->cur_assign, task.assign.data(), static_cast<size_t>(p));
      wst->root_must_mask = task.must_mask;
      wst->cur_must_mask = task.must_mask;
      wst->tree_len = 1ULL; wst->heap_len = 0ULL; wst->fix_len = 0ULL;
      wst->emit_theta_len = 0ULL; wst->emit_scr_len = 0ULL; wst->emit_mc_w_len = 0ULL;
      wst->root_scr_head = 0xFFFFFFFFu; wst->root_scr_tail = 0xFFFFFFFFu;
      wst->ev_scr_head = 0xFFFFFFFFu; wst->ev_scr_tail = 0xFFFFFFFFu;
      wst->timed_out = 0ULL;
      wst->min_leaf_D_lo = iv_pinf(); wst->min_prune_D_lo = iv_pinf();
      wst->nodes_explored = 0ULL;

      L0CardTreeNode *sn = &wst->tree_nodes[0];
      sn->D_lo = task.lb; sn->mu_hint = task.mu_hint; sn->must_mask = task.must_mask;
      sn->parent = 0xFFFFFFFFu; sn->bvar = 0xFFFFFFFFu; sn->next_bvar = task.next_bvar;
      sn->fix_off = 0u; sn->fix_len = 0u; sn->mp_lo = 0u; sn->mp_len = 0u;
      sn->depth = task.depth; sn->bval = 0u; sn->k1 = (u8)task.k1;
      sn->bkind = 0u; sn->mp_g = 0u; sn->pad0 = 0u;
      l0c_emit_init_meta(wst, 0u);

      if (emit_on && task.has_witness) {
        if (task.has_mc && task.mc_T > 0u) {
          u64 T = (u64)task.mc_T;
          u32 w_off = (u32)wst->emit_mc_w_len;
          for (u64 t = 0ULL; t < T; ++t) {
            wst->emit_mc_weights[wst->emit_mc_w_len++] = task.mc_w_ints[t];
          }
          u32 th_base = (u32)wst->emit_theta_len;
          for (u64 t = 0ULL; t < T; ++t) {
            (void)l0c_emit_save_theta(wst, task.witness_mu, task.witness_thetas.data() + t * n);
          }
          wst->emit_meta[0].theta_slot = th_base;
          wst->emit_meta[0].mc_w_off = w_off;
          wst->emit_meta[0].mc_T = task.mc_T;
          wst->emit_meta[0].mc_mu = task.witness_mu;
        } else {
          wst->emit_meta[0].theta_slot =
              l0c_emit_save_theta(wst, task.witness_mu, task.witness_thetas.data());
        }
      }

      (void)l0c_heap_push(wst, sn->D_lo, 0u);
      f64 shard_lb = sn->D_lo;
      uint64_t shard_nodes_since_split = 0ULL, pending_node_batch = 0ULL;
      bool shard_hit_limit = false;
      std::unordered_map<u32, bwen_par_detail::DeferNodeInfo> shard_defer_map;
      ctx.gpool.sync_state_if_stale(wst, local_pool_ver);

      while (wst->heap_len > 0ULL) {
        if (ctx.stop_flag.load(std::memory_order_relaxed) || l0c_time_exceeded(wst) != 0ULL) {
          shard_hit_limit = true;
          ctx.hit_limit.store(true, std::memory_order_release);
          ctx.stop_flag.store(true, std::memory_order_release);
          break;
        }
        ctx.gpool.sync_state_if_stale(wst, local_pool_ver);

        bool cap_pressure =
            (wst->tree_len + 16ULL >= wst->tree_cap) ||
            (wst->fix_len + 2ULL * p + 512ULL >= wst->fix_cap) ||
            (emit_on && (wst->emit_theta_len + 64ULL >= wst->emit_theta_cap ||
                         wst->emit_scr_len + 64ULL >= wst->emit_scr_cap ||
                         wst->emit_mc_w_len + 64ULL >= wst->emit_mc_w_cap));
        bool rampup_split =
            (W > 1u) && (wst->heap_len >= 2ULL) &&
            (ctx.idle_workers.load(std::memory_order_relaxed) > 0ULL) &&
            (ctx.next_shard_id.load(std::memory_order_relaxed) <=
             std::max<u64>(8ULL * (u64)W, 64ULL));
        bool straggler_split =
            (W > 1u || par_cfg.force_frontier_1t) && (wst->heap_len >= 2ULL) &&
            (shard_nodes_since_split >= node_split_thr) &&
            (ctx.idle_workers.load(std::memory_order_relaxed) > 0ULL ||
             ctx.queue_size.load(std::memory_order_relaxed) < (u64)W || node_split_thr <= 32ULL);

        if (cap_pressure || rampup_split || straggler_split) {
          std::vector<bwen_par_detail::FrontierTask> donated;
          if (cap_pressure) {
            donated.reserve(static_cast<size_t>(wst->heap_len));
            for (u64 hi = 0ULL; hi < wst->heap_len; ++hi) {
              u32 dnid = wst->heap_nid[hi];
              uint64_t csid = ctx.next_shard_id.fetch_add(1ULL, std::memory_order_relaxed);
              donated.push_back(
                  bwen_par_detail::make_frontier_task(wst, dnid, csid, shard_defer_map));
            }
            wst->heap_len = 0ULL;
          } else {
            u64 n_don = std::min<u64>(std::max<u64>(1ULL, wst->heap_len / 2ULL),
                                      std::max<u64>(4ULL, 4ULL * (u64)W));
            if (n_don >= wst->heap_len) n_don = wst->heap_len - 1ULL;
            donated.reserve(static_cast<size_t>(n_don));
            for (u64 d = 0ULL; d < n_don; ++d) {
              f64 dlb = iv_ninf();
              u32 dnid = l0c_heap_pop(wst, &dlb);
              uint64_t csid = ctx.next_shard_id.fetch_add(1ULL, std::memory_order_relaxed);
              donated.push_back(
                  bwen_par_detail::make_frontier_task(wst, dnid, csid, shard_defer_map));
            }
            shard_nodes_since_split = 0ULL;
          }
          if (!donated.empty()) {
            ctx.resplit_events.fetch_add(1ULL, std::memory_order_relaxed);
            ctx.resplit_shards.fetch_add(static_cast<uint64_t>(donated.size()),
                                         std::memory_order_relaxed);
            std::lock_guard<std::mutex> lk(ctx.q_mu);
            for (auto &ft : donated) ctx.push_task_locked(std::move(ft));
            ctx.q_cv.notify_all();
          }
          if (wst->heap_len == 0ULL) break;
        }

        f64 pop_lb = iv_ninf();
        u32 nid = l0c_heap_pop(wst, &pop_lb);
        if (pop_lb > shard_lb) shard_lb = pop_lb;

        if (wst->pool_len == wst->pool_m) {
          f64 tol_eff = l0c_tol_eff(wst, wst->cutoff_P_hi);
          f64 rem_gap = f64_sub_hi(wst->cutoff_P_hi, shard_lb);
          if (iv_is_finite(rem_gap) && rem_gap <= tol_eff) {
            if (iv_is_finite(shard_lb) && shard_lb < wst->min_leaf_D_lo) {
              wst->min_leaf_D_lo = shard_lb;
            }
            if (iv_is_finite(shard_lb) && shard_lb < wst->min_prune_D_lo) {
              wst->min_prune_D_lo = shard_lb;
            }
            wst->heap_len = 0ULL;
            break;
          }
          f64 pop_gap = f64_sub_hi(wst->cutoff_P_hi, pop_lb);
          if (iv_is_finite(pop_gap) && pop_gap <= tol_eff) {
            if (pop_lb < wst->min_leaf_D_lo) wst->min_leaf_D_lo = pop_lb;
            if (pop_lb < wst->min_prune_D_lo) wst->min_prune_D_lo = pop_lb;
            continue;
          }
        }

        const u64 prev_plen = wst->pool_len;
        for (u64 m = 0ULL; m < prev_plen; ++m) prev_pHi[m] = wst->pool_P_hi[m];
        uint64_t added = 0ULL;
        if (!bwen_par_detail::expand_one_node(wst, nid, pop_lb, comp_d, use_sos1, added,
                                              shard_hit_limit)) {
          ctx.hit_limit.store(true, std::memory_order_release);
          ctx.stop_flag.store(true, std::memory_order_release);
          break;
        }
        ctx.gpool.push_worker_pool_delta(wst, local_pool_ver, prev_plen, prev_pHi.data());

        shard_nodes_since_split += added;
        pending_node_batch += added;
        if (pending_node_batch >= 16ULL) {
          uint64_t tot =
              ctx.total_nodes.fetch_add(pending_node_batch, std::memory_order_relaxed) +
              pending_node_batch;
          pending_node_batch = 0ULL;
          if (tot >= max_nodes_lim) {
            shard_hit_limit = true;
            ctx.hit_limit.store(true, std::memory_order_release);
            ctx.stop_flag.store(true, std::memory_order_release);
            break;
          }
        }
      }

      if (pending_node_batch > 0ULL) {
        ctx.total_nodes.fetch_add(pending_node_batch, std::memory_order_relaxed);
      }

      bwen_par_detail::ShardEmitPiece piece;
      bool emit_ok = true;
      if (!shard_hit_limit && !ctx.stop_flag.load(std::memory_order_relaxed) && emit_on) {
        piece.shard_id = task.shard_id;
        piece.init_mm = task.must_mask;
        piece.init_assign = task.assign;
        emit_ok = bwen_par_detail::emit_dfs_body_vec(wst, shard_defer_map, piece.body_words,
                                                     piece.body_events, piece.max_depth,
                                                     piece.has_defers);
      }

      {
        std::lock_guard<std::mutex> olk(ctx.out_mu);
        if (!emit_ok) {
          ctx.fatal_err.store(true, std::memory_order_release);
          ctx.stop_flag.store(true, std::memory_order_release);
        } else if (!shard_hit_limit && !ctx.stop_flag.load(std::memory_order_relaxed)) {
          if (wst->min_leaf_D_lo < ctx.min_leaf_D_lo) ctx.min_leaf_D_lo = wst->min_leaf_D_lo;
          if (wst->min_prune_D_lo < ctx.min_prune_D_lo) ctx.min_prune_D_lo = wst->min_prune_D_lo;
          if (emit_on) ctx.shard_pieces[task.shard_id] = std::move(piece);
        } else {
          if (iv_is_finite(shard_lb) && shard_lb < ctx.min_unfinished_lb) {
            ctx.min_unfinished_lb = shard_lb;
          }
          if (iv_is_finite(wst->min_leaf_D_lo) && wst->min_leaf_D_lo < ctx.min_leaf_D_lo) {
            ctx.min_leaf_D_lo = wst->min_leaf_D_lo;
          }
        }
      }

      {
        std::lock_guard<std::mutex> lk(ctx.q_mu);
        ctx.in_flight -= 1ULL;
        if (ctx.stop_flag.load(std::memory_order_acquire) ||
            (ctx.pq.empty() && ctx.in_flight == 0ULL)) {
          ctx.q_cv.notify_all();
        }
      }
    }
    worker_ms[tid] = bwen_par_detail::now_ms_since(wt0);
  };

  if (W == 1u) {
    worker_fn(0u);
  } else {
    std::vector<std::thread> ths;
    ths.reserve(W);
    for (uint32_t t = 0u; t < W; ++t) ths.emplace_back(worker_fn, t);
    for (auto &th : ths) th.join();
  }
  out.parallel_solve_ms = bwen_par_detail::now_ms_since(t_par0);

  double sum_wms = 0.0, max_wms = 0.0;
  for (double wm : worker_ms) {
    sum_wms += wm;
    if (wm > max_wms) max_wms = wm;
  }
  out.max_worker_ms = max_wms;
  out.mean_worker_ms = sum_wms / static_cast<double>(W);
  out.load_imbalance = (out.mean_worker_ms > 1e-9) ? (out.max_worker_ms / out.mean_worker_ms) : 1.0;

  out.total_nodes = ctx.total_nodes.load(std::memory_order_relaxed);
  out.resplit_events = ctx.resplit_events.load(std::memory_order_relaxed);
  out.resplit_shards_created = ctx.resplit_shards.load(std::memory_order_relaxed);
  out.pool_mutex_acqs = ctx.gpool.mutex_acqs.load(std::memory_order_relaxed);
  out.atomic_cutoff_updates = ctx.gpool.cutoff_updates.load(std::memory_order_relaxed);
  const uint64_t total_S = ctx.next_shard_id.load(std::memory_order_relaxed) - 1ULL;
  out.total_shards = total_S;
  finalize_pool_out(ctx.gpool.entries);

  /* ---- PHASE 3: Global Optimality Check & Verbatim Forest Finalization ---- */
  const bool hit_lim = ctx.hit_limit.load(std::memory_order_acquire);
  const bool fat_err = ctx.fatal_err.load(std::memory_order_acquire);
  const f64 fin_best_P = ctx.gpool.best_P_hi;
  const f64 fin_cut_P = ctx.gpool.cutoff_P_hi;
  const u64 fin_plen = static_cast<u64>(ctx.gpool.entries.size());

  if (!hit_lim && !fat_err && ctx.pq.empty() && fin_plen > 0ULL && iv_is_finite(fin_best_P) &&
      iv_is_finite(ctx.min_leaf_D_lo) && ctx.min_leaf_D_lo <= fin_best_P &&
      ctx.min_leaf_D_lo <= fin_cut_P) {
    bool prune_ok = true;
    f64 tol_cert = l0c_tol_eff(rst, fin_best_P);
    if (fin_plen == pool_m && iv_is_finite(ctx.min_prune_D_lo)) {
      f64 tol_c = l0c_tol_eff(rst, fin_cut_P);
      if (tol_c > tol_cert) tol_cert = tol_c;
      f64 gap_c = f64_sub_hi(fin_cut_P, ctx.min_prune_D_lo);
      prune_ok = iv_is_finite(fin_cut_P) && iv_is_finite(gap_c) && (gap_c <= tol_c);
    } else if (fin_plen < pool_m && iv_is_finite(ctx.min_prune_D_lo)) {
      prune_ok = false;
    }
    f64 tol_fin = l0c_tol_eff(rst, fin_best_P);
    f64 gap_hi = f64_sub_hi(fin_best_P, ctx.min_leaf_D_lo);
    if (prune_ok && iv_is_finite(gap_hi) && gap_hi <= tol_fin) {
      out.min_D_lo = ctx.min_leaf_D_lo;
      out.max_gap_hi = (gap_hi > 0.0) ? gap_hi : 0.0;
      out.certified = 1ULL;
      out.err_code = BWEN_OK;
      if (emit_on) {
        auto t_cf0 = std::chrono::steady_clock::now();
        bool root_ok = bwen_par_detail::finalize_root_cert(
            rst, tol_cert, ctx.gpool.entries, use_obbt, root_defer_map, out.forest.root_cert);
        /* Build shared shard prefix (obbt_pool + primal OBBT + P_final) once */
        std::vector<u64> prefix_words;
        u64 prefix_events = 0ULL;
        if (use_obbt) {
          bwen_par_detail::emit_obbt_pool_snap_vec(rst, prefix_words, prefix_events);
          for (u64 oi = 0ULL; oi < rst->obbt_emit_cnt; ++oi) {
            prefix_words.push_back(L0C1_OP_OBBT_TIGHTEN);
            prefix_words.push_back(L0C1_OBBT_PRIMAL_XJ);
            prefix_words.push_back(0ULL);
            prefix_events += 1ULL;
          }
        }
        bwen_par_detail::emit_pool_vec(ctx.gpool.entries, prefix_words, prefix_events);

        if (!root_ok || ctx.shard_pieces.size() != total_S) {
          out.certified = 0ULL;
          out.err_code = BWEN_ERR_BAD_BUF;
        } else {
          out.forest.shard_certs.resize(static_cast<size_t>(total_S));
          for (uint64_t s = 1ULL; s <= total_S; ++s) {
            auto it = ctx.shard_pieces.find(s);
            if (it == ctx.shard_pieces.end() ||
                !bwen_par_detail::finalize_shard_cert(
                    rst, tol_cert, prefix_words, prefix_events, use_obbt, it->second,
                    out.forest.shard_certs[static_cast<size_t>(s - 1ULL)])) {
              out.certified = 0ULL;
              out.err_code = BWEN_ERR_BAD_BUF;
              break;
            }
          }
          out.forest.claimed_cutoff_P_hi = (fin_plen == pool_m) ? fin_cut_P : fin_best_P;
          out.forest.has_claimed_cutoff = true;
        }
        out.cert_finalize_ms = bwen_par_detail::now_ms_since(t_cf0);
      }
      out.total_solve_ms = bwen_par_detail::now_ms_since(t_all0);
      return out.certified;
    }
  }

  f64 cur_lb = ctx.min_unfinished_lb;
  while (!ctx.pq.empty()) {
    f64 qlb = ctx.pq.top().lb;
    if (iv_is_finite(qlb) && (!iv_is_finite(cur_lb) || qlb < cur_lb)) cur_lb = qlb;
    ctx.pq.pop();
  }
  if (iv_is_finite(ctx.min_leaf_D_lo) && (!iv_is_finite(cur_lb) || ctx.min_leaf_D_lo < cur_lb)) {
    cur_lb = ctx.min_leaf_D_lo;
  }
  if (!iv_is_finite(cur_lb) || cur_lb < rst->min_D_lo) cur_lb = rst->min_D_lo;
  out.min_D_lo = cur_lb;
  f64 gh = f64_sub_hi(fin_best_P, out.min_D_lo);
  out.max_gap_hi = iv_is_finite(gh) ? std::max(0.0, gh) : iv_pinf();
  out.certified = 0ULL;
  out.err_code = fat_err ? BWEN_ERR_BAD_BUF : BWEN_ERR_GAP_ABOVE_TOL;
  out.total_solve_ms = bwen_par_detail::now_ms_since(t_all0);
  return 0ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_PAR_H */
